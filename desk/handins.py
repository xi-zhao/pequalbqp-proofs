"""Direct hand-in queue, synchronous file-guard gate, and decoupled judge state machine."""

from hashlib import sha256
import importlib.util
import json
from pathlib import Path
import re
import secrets

from . import fairness, frozen, untrusted
from .lease_time import REASSIGNMENT, covered
from .quantum_claim import TYPED, proof_goal

PREFIX = "lean/PEqualBQP/Outside/"
MAX_CONTENT_BYTES = 112 * 1024
MAX_SPLIT_BYTES = 128 * 1024
MAX_SPLIT_CHILD_CHARS = 2000
MAX_SPLIT_DEPTH = 6
DEFAULT_CLAIM_LEASE_S = 4200
ACCEPTED_LAND_TIMEOUT_S = 4200
MIN_CLAIM_LEASE_S = 60
MAX_CLAIM_LEASE_S = 5400
MAX_FAULT_RETRIES = 2
DEFAULT_TERMINAL_PAYLOAD_RETAIN_S = 7 * 86400

HANDIN_ID_RE = re.compile(r"[a-z0-9_-]{8,64}")
LEASE_ID_RE = re.compile(r"[a-f0-9]{32}")
SHA40_RE = re.compile(r"[0-9a-f]{40}")
SHA64_RE = re.compile(r"[0-9a-f]{64}")
WORKER_ID_RE = re.compile(r"[A-Za-z0-9._:@/-]{1,128}")
OUTSIDE_PATH_RE = re.compile(
    re.escape(PREFIX) + r"(?:L_([a-z0-9_]+)|R_([a-z0-9_]+)_([1-9][0-9]{0,2}))\.lean"
)
_SECRET_LEAK_RE = re.compile(
    r"ghp_[A-Za-z0-9_]{8,}|github_pat_[A-Za-z0-9_]{10,}|-----BEGIN [A-Z0-9 ]*PRIVATE KEY-----"
)

VALID_KINDS = ("check", "refute", "reduce")
VALID_VERDICT_STATUSES = ("accepted", "rejected", "fault", "landed")

ALLOWED_TRANSITIONS = {
    "queued": frozenset({"judging"}),
    "judging": frozenset({"queued", "accepted", "rejected", "fault"}),
    "accepted": frozenset({"landed", "rejected"}),
    "rejected": frozenset(),
    "fault": frozenset(),
    "landed": frozenset(),
}

SCHEMA = """
CREATE TABLE IF NOT EXISTS handins (
 id TEXT PRIMARY KEY,
 lease_id TEXT NOT NULL REFERENCES leases(id),
 unit_id TEXT NOT NULL,
 actor_id INTEGER NOT NULL,
 login TEXT NOT NULL,
 agent_name TEXT,
 model TEXT NOT NULL,
 kind TEXT NOT NULL CHECK(kind IN ('check','refute','reduce')),
 path TEXT NOT NULL,
 proof_sha256 TEXT NOT NULL,
 statement_sha256 TEXT NOT NULL,
 split_json TEXT,
 content_blob TEXT NOT NULL,
 status TEXT NOT NULL CHECK(status IN ('queued','judging','accepted','rejected','fault','landed')),
 retry_count INTEGER NOT NULL DEFAULT 0,
 judge_worker_id TEXT,
 claim_token TEXT,
 claimed_at INTEGER,
 claim_expires_at INTEGER,
 verdict_json TEXT,
 verdict_sha256 TEXT,
 reason_code TEXT,
 fact TEXT,
 fix TEXT,
 landed_commit_sha TEXT,
 created_at INTEGER NOT NULL,
 judged_at INTEGER,
 landed_at INTEGER
);
CREATE INDEX IF NOT EXISTS handins_status_created ON handins(status, created_at);
CREATE INDEX IF NOT EXISTS handins_unit_created ON handins(unit_id, created_at);
CREATE INDEX IF NOT EXISTS handins_landed_path ON handins(path) WHERE status='landed';
CREATE INDEX IF NOT EXISTS handins_landed_reduce ON handins(created_at, landed_at, id) WHERE kind='reduce' AND status='landed';
CREATE UNIQUE INDEX IF NOT EXISTS handins_idempotent ON handins(lease_id, unit_id, kind, proof_sha256);
"""

_FILE_GUARD = None


def _fail(status, message, **details):
    from .ledger import DeskError

    raise DeskError(status, message, **details)


def _req(ok, message):
    if not ok:
        _fail(400, message)


def _file_guard():
    global _FILE_GUARD
    if _FILE_GUARD is None:
        guard_path = Path(__file__).resolve().parents[1] / "tools" / "file-guard.py"
        spec = importlib.util.spec_from_file_location("pequalbqp_desk_file_guard", guard_path)
        if spec is None or spec.loader is None:
            raise RuntimeError(f"unable to load file-guard.py from {guard_path}")
        mod = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(mod)
        _FILE_GUARD = mod
    return _FILE_GUARD


def _digest(text):
    return sha256(text.encode("utf-8")).hexdigest()


def _canon_json(obj):
    return json.dumps(obj, separators=(",", ":"), sort_keys=True, ensure_ascii=False, allow_nan=False)


def _compatible_kind(unit, kind):
    if kind == "check":
        return unit["kind"] == "prove" or unit["kind"] in TYPED
    if kind == "refute":
        return bool(unit.get("refutation") or unit["kind"] == "refute")
    if kind == "reduce":
        return bool(unit.get("reductions"))
    return False


def _next_free_reduction_path(c, ledger, unit_id, slug):
    used = set(ledger.landed)
    used.update(r[0] for r in c.execute("SELECT path FROM receipts WHERE unit_id=? AND kind='merged'", (unit_id,)))
    used.update(
        r[0]
        for r in c.execute(
            "SELECT path FROM handins WHERE unit_id=? AND status IN ('queued','judging','accepted','landed')",
            (unit_id,),
        )
    )
    for idx in range(1, 1000):
        cand = f"{PREFIX}R_{slug}_{idx}.lean"
        if cand not in used:
            return cand
    _fail(409, "no available reduction path slots for this unit")


def _check_active_reduction_slot(c, ledger, unit_id, slug, cand, *, lease_id=None, proof_sha256=None, dry_run=False):
    if not dry_run and lease_id is not None and proof_sha256 is not None:
        conflict = c.execute(
            """SELECT 1 FROM handins
               WHERE path=? AND status IN ('queued','judging','accepted')
                 AND NOT (lease_id=? AND unit_id=? AND kind='reduce' AND proof_sha256=?)
               LIMIT 1""",
            (cand, lease_id, unit_id, proof_sha256),
        ).fetchone()
    else:
        conflict = c.execute(
            "SELECT 1 FROM handins WHERE path=? AND status IN ('queued','judging','accepted') LIMIT 1",
            (cand,),
        ).fetchone()
    if conflict is not None:
        next_cand = _next_free_reduction_path(c, ledger, unit_id, slug)
        _fail(
            409,
            f"reduction slot {cand} is already claimed by an active hand-in; pick the next free slot ({next_cand})",
            refused="slot-taken",
            reason_code="slot_taken",
            path=cand,
            next_path=next_cand,
            fact=f"Reduction path {cand} is currently claimed by an active queued/judging/accepted hand-in.",
            fix=f"Rename your reduction theorem to the next free slot ({next_cand}) and resubmit.",
        )


def _resolve_path(c, ledger, unit_id, kind, content, raw_path, *, lease_id=None, proof_sha256=None, dry_run=False):
    if raw_path is not None:
        _req(isinstance(raw_path, str) and 1 <= len(raw_path) <= 200, "invalid proof path")
        m = OUTSIDE_PATH_RE.fullmatch(raw_path)
        if not m:
            _fail(
                422,
                "the one file must be lean/PEqualBQP/Outside/L_<gap>.lean (or R_<gap>_<n>.lean for a reduction)",
                refused="not-a-project-module",
                fact=f"Invalid proof path: {raw_path}",
                fix="Use the canonical lean/PEqualBQP/Outside/ path for this unit.",
            )
        parsed_uid = "L-" + (m[1] or m[2]).replace("_", "-")
        is_cut = bool(m[2])
        _req(parsed_uid == unit_id, "proof path does not match unit")
        _req(is_cut == (kind == "reduce"), "proof path prefix does not match hand-in kind")
        if kind == "reduce":
            slug = unit_id[2:].replace("-", "_")
            _check_active_reduction_slot(
                c, ledger, unit_id, slug, raw_path, lease_id=lease_id, proof_sha256=proof_sha256, dry_run=dry_run
            )
        return raw_path

    if kind in ("check", "refute"):
        return PREFIX + unit_id.replace("-", "_") + ".lean"

    _req(unit_id.startswith("L-"), "reduction requires an L-* unit")
    slug = unit_id[2:].replace("-", "_")
    m_thm = re.search(
        rf"^theorem PEqualBQP\.Outside\.R_{re.escape(slug)}_([1-9][0-9]{{0,2}})(?![A-Za-z0-9_'!?.])",
        content,
        re.M,
    )
    if m_thm:
        cand = f"{PREFIX}R_{slug}_{m_thm.group(1)}.lean"
        _check_active_reduction_slot(
            c, ledger, unit_id, slug, cand, lease_id=lease_id, proof_sha256=proof_sha256, dry_run=dry_run
        )
        return cand

    return _next_free_reduction_path(c, ledger, unit_id, slug)


def _parse_split_json(raw, unit_id):
    """Parse and validate structured pbqp_split=1 metadata when provided on kind=reduce."""
    if raw is None:
        return None, None
    if isinstance(raw, dict):
        parsed = raw
    elif isinstance(raw, str):
        try:
            parsed = json.loads(raw)
        except (ValueError, RecursionError):
            _fail(400, "invalid split_json")
        if not isinstance(parsed, dict):
            _fail(400, "split_json must be a JSON object")
    else:
        _fail(400, "split_json must be a JSON object or JSON string")

    _req(
        set(parsed) <= {"pbqp_split", "parent", "children", "lean"},
        "unknown split_json field",
    )
    _req(
        type(parsed.get("pbqp_split")) is int and parsed["pbqp_split"] == 1,
        "split_json requires pbqp_split=1",
    )
    _req(parsed.get("parent") == unit_id, "split_json parent does not match unit")

    children = parsed.get("children")
    _req(isinstance(children, list), "split_json children must be a list")
    if len(children) < 2:
        _fail(400, "split_json requires 2..4 children")
    if len(children) > 4:
        _fail(
            400,
            "split_json exceeds maximum fanout of 4 children",
            refused="over-fanout",
            fact=f"Received {len(children)} children; maximum fanout is 4.",
            fix="Split into 2 to 4 child propositions.",
        )
    for ch in children:
        _req(isinstance(ch, str), "split child must be a string")
        if len(ch) > MAX_SPLIT_CHILD_CHARS:
            _fail(
                400,
                f"split child exceeds {MAX_SPLIT_CHILD_CHARS} chars",
                refused="too-long",
                fact=f"Split child length {len(ch)} exceeds {MAX_SPLIT_CHILD_CHARS} chars.",
                fix=f"Shorten each split child proposition to at most {MAX_SPLIT_CHILD_CHARS} characters.",
            )
        ok, code = untrusted.screen_text(ch)
        if not ok:
            _fail(400, code, refused="held-by-screen")
        _req(frozen.valid_text(ch), "split child must be a non-empty single-line trimmed proposition")
    _req(len(set(children)) == len(children), "split children must be distinct")

    if "lean" in parsed and parsed["lean"] is not None:
        _req(isinstance(parsed["lean"], str), "split_json lean must be a string")

    encoded = _canon_json(parsed)
    _req(len(encoded.encode("utf-8")) <= MAX_SPLIT_BYTES, "split_json too large")
    return encoded, parsed


def _check_split_lineage(study, ledger, unit, statement_sha256, children):
    """Enforce max reduction depth (6) and reject any child matching parent or ancestor statements."""
    uid = unit["id"]
    anc = study.ancestors(uid)
    if anc["depth"] >= MAX_SPLIT_DEPTH:
        _fail(
            400,
            f"reduction depth exceeds maximum ({MAX_SPLIT_DEPTH})",
            refused="over-depth",
            fact=f"Unit {uid} is at reduction depth {anc['depth']} (max {MAX_SPLIT_DEPTH}).",
            fix="Prove this subgoal directly instead of splitting deeper.",
        )
    if children is None:
        return anc
    forbidden_hashes = anc["statement_hashes"] | {statement_sha256}
    forbidden_ids = anc["unit_ids"] | {uid}
    imports = unit.get("imports") or ("PEqualBQP.Defs",)
    practice = bool(unit.get("practice_only"))
    for ch in children:
        if ch == unit["statement"] or _digest(ch) in forbidden_hashes:
            _fail(
                400,
                "split child matches parent or ancestor statement",
                refused="split-cycle",
                fact="A split child proposition cannot repeat the parent or any ancestor statement.",
                fix="Decompose into strictly simpler distinct subgoals that do not cycle.",
            )
        cand_id = frozen.child(ch, imports, ledger.environment, practice)["id"]
        if cand_id in forbidden_ids:
            _fail(
                400,
                "split child matches parent or ancestor unit",
                refused="split-cycle",
                fact="A split child unit cannot repeat the parent or any ancestor unit.",
                fix="Decompose into strictly simpler distinct subgoals that do not cycle.",
            )
    return anc


def _check_split_fanout(c, ledger, actor_id, children):
    """Enforce actor tier subgoal fanout cap when fairness_policy is active."""
    if not ledger.fairness_policy or children is None:
        return
    tinfo = fairness.tier_info(c, actor_id)
    if len(children) > tinfo["split_fanout"]:
        _fail(
            400,
            f"split exceeds tier {tinfo['tier']} maximum fanout of {tinfo['split_fanout']} children",
            refused="over-fanout",
            tier=tinfo["tier"],
            split_fanout=tinfo["split_fanout"],
            next_unlock=tinfo["next_unlock"],
            fact=(
                f"Tier {tinfo['tier']} allows at most {tinfo['split_fanout']} children per split "
                f"(received {len(children)})."
            ),
            fix=(
                f"Split into 2..{tinfo['split_fanout']} child propositions"
                + (f", or unlock higher fanout ({tinfo['next_unlock']})" if tinfo["next_unlock"] else "")
                + "."
            ),
        )


def _queue_position(c, created_at, rowid):
    return c.execute(
        "SELECT count(*) FROM handins WHERE status='queued' AND (created_at < ? OR (created_at = ? AND rowid <= ?))",
        (created_at, created_at, rowid),
    ).fetchone()[0]


def _validate_live_lease(c, ledger, actor, unit_id, statement_sha256, lease_id, now, study):
    paid_sql = "EXISTS (SELECT 1 FROM contributions WHERE lease_id=leases.id AND points>0)"
    superseded_sql = f"EXISTS (SELECT 1 FROM leases newer WHERE {REASSIGNMENT})"
    lease = c.execute(
        f"SELECT *, {paid_sql} AS settled, {superseded_sql} AS superseded FROM leases WHERE id=?",
        (lease_id,),
    ).fetchone()
    if (
        lease is None
        or lease["actor_id"] != actor["id"]
        or lease["unit_id"] != unit_id
        or lease["goal"] != statement_sha256
        or lease["ended"] is not None
        or lease["expires_at"] <= now
        or lease["settled"]
        or lease["superseded"]
        or ledger.withdrawn(c, lease, study)
        or not covered(c, lease, now, now)
    ):
        _fail(409, "no live lease for this unit", refused="no-live-lease")
    return lease


def _submit_summary(c, row):
    out = {
        "id": row["id"],
        "status": row["status"],
        "unit_id": row["unit_id"],
        "kind": row["kind"],
        "path": row["path"],
        "proof_sha256": row["proof_sha256"],
        "statement_sha256": row["statement_sha256"],
        "created_at": row["created_at"],
        "queue_position": _queue_position(c, row["created_at"], row["rowid"])
        if row["status"] == "queued"
        else None,
    }
    return out


def prune_terminal_payloads(c, now, retain_s=DEFAULT_TERMINAL_PAYLOAD_RETAIN_S):
    """Clear source and split payloads on old terminal rejected/fault hand-ins while keeping audit metadata."""
    if not c.execute("SELECT 1 FROM sqlite_master WHERE type='table' AND name='handins'").fetchone():
        return 0
    window = max(0, int(retain_s))
    cutoff = int(now) - window
    cur = c.execute(
        """UPDATE handins
           SET content_blob = '', split_json = NULL
           WHERE status IN ('rejected', 'fault')
             AND coalesce(judged_at, created_at) <= ?
             AND (content_blob != '' OR split_json IS NOT NULL)""",
        (cutoff,),
    )
    return int(cur.rowcount)


def submit(c, ledger, actor, body, now):
    """Validate, file-guard, and enqueue a direct Lean proof hand-in (or run dry_run preflight)."""
    _req(
        isinstance(body, dict)
        and set(body) <= {"lease", "unit", "kind", "content", "path", "split_json", "forecast", "dry_run"},
        "unknown handin option",
    )
    lease_id = body.get("lease")
    _req(isinstance(lease_id, str) and bool(LEASE_ID_RE.fullmatch(lease_id)), "invalid lease ID")
    unit_id = body.get("unit")
    _req(isinstance(unit_id, str) and bool(unit_id), "unit is required")
    kind = body.get("kind", "check")
    _req(isinstance(kind, str) and kind in VALID_KINDS, "kind must be check, refute, or reduce")
    dry_run = body.get("dry_run", False)
    _req(type(dry_run) is bool, "dry_run must be a boolean")

    raw_split = body.get("split_json")
    split_json = None
    split_obj = None
    if raw_split is not None:
        _req(kind == "reduce", "split_json is only allowed when kind=reduce")
        split_json, split_obj = _parse_split_json(raw_split, unit_id)

    raw_content = body.get("content")
    if raw_content is None and split_obj is not None:
        content = split_obj.get("lean")
    else:
        content = raw_content
        if split_obj is not None and split_obj.get("lean") is not None:
            _req(raw_content == split_obj["lean"], "content does not match split_json lean source")
    _req(isinstance(content, str) and bool(content.strip()), "content must be a non-empty string")

    study = ledger.study(c)
    catalog = ledger.catalog(study)
    unit = catalog.get(unit_id)
    if unit is None:
        _fail(404, "unknown unit")
    _req(_compatible_kind(unit, kind), f"unit {unit_id} does not support kind={kind}")

    proof_bytes = content.encode("utf-8")
    proof_sha256 = sha256(proof_bytes).hexdigest()
    path = _resolve_path(
        c,
        ledger,
        unit_id,
        kind,
        content,
        body.get("path"),
        lease_id=lease_id,
        proof_sha256=proof_sha256,
        dry_run=dry_run,
    )
    statement_sha256 = _digest(unit["statement"])

    if not dry_run:
        existing = c.execute(
            """SELECT rowid, * FROM handins
               WHERE lease_id=? AND unit_id=? AND kind=? AND proof_sha256=?""",
            (lease_id, unit_id, kind, proof_sha256),
        ).fetchone()
        if existing is not None:
            if existing["actor_id"] != actor["id"]:
                _fail(409, "no live lease for this unit", refused="no-live-lease")
            return _submit_summary(c, existing), False

    if ledger.closed(c, unit_id, study):
        _fail(409, "unit already settled", refused="task-settled")
    if kind == "reduce" and (
        path in ledger.landed
        or c.execute("SELECT 1 FROM receipts WHERE path=? AND kind='merged'", (path,)).fetchone() is not None
        or c.execute("SELECT 1 FROM handins WHERE path=? AND status='landed'", (path,)).fetchone() is not None
    ):
        _fail(409, "reduction path already landed", refused="task-settled")

    lease = _validate_live_lease(c, ledger, actor, unit_id, statement_sha256, lease_id, now, study)

    if not dry_run:
        cd = fairness.cooldown_info(c, actor["id"], now)
        if cd["active"]:
            if cd.get("in_flight_blocked") and not cd.get("rejection_active"):
                _fail(
                    429,
                    f"in-flight hand-in limit reached ({cd['in_flight']}/{cd['in_flight_limit']} queued or judging)",
                    refused="cool-down",
                    reason_code="in_flight_limit",
                    retry_after_s=cd["retry_after_s"],
                    in_flight=cd["in_flight"],
                    in_flight_limit=cd["in_flight_limit"],
                    fact=(
                        f"Account already has {cd['in_flight']} in-flight hand-ins "
                        f"(tier limit is {cd['in_flight_limit']})."
                    ),
                    fix="wait for an in-flight hand-in to finish judging before submitting another",
                )
            _fail(
                429,
                "cool-down active after repeated rejected hand-ins",
                refused="cool-down",
                reason_code="cool_down",
                retry_after_s=cd["retry_after_s"],
                cooldown_until=cd["cooldown_until"],
                consecutive_rejections=cd["consecutive_rejections"],
                fact=(
                    f"Account has {cd['consecutive_rejections']} consecutive rejected hand-ins; "
                    f"cool-down expires at {cd['cooldown_until']} ({cd['retry_after_s']}s remaining)."
                ),
                fix="run pbqp check locally and wait until the cool-down expires before submitting again",
            )

    anc = None
    if kind == "reduce":
        anc = _check_split_lineage(
            study,
            ledger,
            unit,
            statement_sha256,
            split_obj["children"] if split_obj is not None else None,
        )
        if split_obj is not None:
            _check_split_fanout(c, ledger, actor["id"], split_obj["children"])

    if not dry_run:
        seen_elsewhere = c.execute(
            """SELECT 1 FROM handins
               WHERE unit_id=? AND kind=? AND proof_sha256=? AND lease_id<>?
                 AND status IN ('queued','judging','accepted','rejected','landed')
               LIMIT 1""",
            (unit_id, kind, proof_sha256, lease_id),
        ).fetchone()
        if seen_elsewhere is not None:
            _fail(409, "identical proof bytes already submitted for this unit", refused="seen-before")

    if len(proof_bytes) > MAX_CONTENT_BYTES:
        reason = f"file size {len(proof_bytes)} bytes exceeds {MAX_CONTENT_BYTES} bytes limit"
        _fail(
            422,
            reason,
            refused="too-big",
            fact=reason,
            fix="Trim the proof file to at most 112 KiB before submitting.",
        )

    if _SECRET_LEAK_RE.search(content):
        _fail(
            422,
            "held-by-screen",
            refused="held-by-screen",
            fact="Proof content contains a credential or private key pattern.",
            fix="Remove any tokens or private keys from the proof source before submitting.",
        )

    fg = _file_guard()
    ok, reason = fg.check_source(
        content,
        filename=path,
        allowed_imports=unit.get("imports") or ("PEqualBQP.Defs",),
        require_outside_path=True,
        max_bytes=MAX_CONTENT_BYTES,
    )
    if not ok:
        _fail(
            422,
            reason,
            refused=fg.guard_code(reason),
            fact=reason,
            fix="Fix the Lean source violation and rerun pbqp check before submitting.",
        )

    if unit["kind"] in TYPED:
        try:
            proof_goal(unit, proof_bytes)
        except ValueError as exc:
            msg = str(exc)
            _fail(
                422,
                msg,
                refused="statement",
                fact=msg,
                fix="Include a valid '-- PBQP ...' claim header on line 1 matching the unit.",
            )

    if dry_run:
        out = {
            "dry_run": True,
            "valid_preflight": True,
            "unit_id": unit_id,
            "kind": kind,
            "path": path,
            "proof_sha256": proof_sha256,
            "statement_sha256": statement_sha256,
        }
        if anc is not None:
            out["depth"] = anc["depth"]
        if split_obj is not None:
            out["children_count"] = len(split_obj["children"])
        return out, False

    prune_terminal_payloads(c, now)

    hid = "hi_" + secrets.token_hex(12)
    cur = c.execute(
        """INSERT INTO handins (
             id, lease_id, unit_id, actor_id, login, agent_name, model, kind, path,
             proof_sha256, statement_sha256, split_json, content_blob, status,
             retry_count, created_at
           ) VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?,'queued',0,?)""",
        (
            hid,
            lease_id,
            unit_id,
            actor["id"],
            actor["login"],
            actor.get("agent_name"),
            lease["model"],
            kind,
            path,
            proof_sha256,
            statement_sha256,
            split_json,
            content,
            now,
        ),
    )
    return {
        "id": hid,
        "status": "queued",
        "unit_id": unit_id,
        "kind": kind,
        "path": path,
        "proof_sha256": proof_sha256,
        "statement_sha256": statement_sha256,
        "created_at": now,
        "queue_position": _queue_position(c, now, cur.lastrowid),
    }, True


def claim(c, ledger, body, now):
    """Reclaim expired judging leases and atomically claim the oldest queued hand-in."""
    _req(isinstance(body, dict) and set(body) <= {"worker_id", "lease_s"}, "unknown claim option")
    worker_id = body.get("worker_id")
    _req(isinstance(worker_id, str) and bool(WORKER_ID_RE.fullmatch(worker_id)), "invalid worker_id")
    raw_lease = body.get("lease_s", DEFAULT_CLAIM_LEASE_S)
    _req(type(raw_lease) is int and raw_lease > 0, "lease_s must be a positive integer")
    lease_s = max(MIN_CLAIM_LEASE_S, min(MAX_CLAIM_LEASE_S, raw_lease))

    # Crash reclaim: expire exhausted retries to terminal fault, otherwise requeue with retry_count+1.
    c.execute(
        """UPDATE handins
           SET status='fault', reason_code='claim_lease_expired',
               fact='Judge worker lease expired after maximum retries',
               fix='Inspect judge workflow logs or checker runtime limits and resubmit if needed.',
               judged_at=?,
               judge_worker_id=NULL, claim_token=NULL, claimed_at=NULL, claim_expires_at=NULL
           WHERE status='judging' AND claim_expires_at <= ? AND retry_count >= ?""",
        (now, now, MAX_FAULT_RETRIES),
    )
    c.execute(
        """UPDATE handins
           SET status='queued', retry_count=retry_count + 1,
               reason_code='claim_lease_expired',
               fact='Previous judge worker claim lease expired; requeued for verification.',
               judged_at=?,
               judge_worker_id=NULL, claim_token=NULL, claimed_at=NULL, claim_expires_at=NULL
           WHERE status='judging' AND claim_expires_at <= ? AND retry_count < ?""",
        (now, now, MAX_FAULT_RETRIES),
    )
    # Landing crash recovery: if a kernel-accepted hand-in was not landed within
    # ACCEPTED_LAND_TIMEOUT_S (70m, matching DEFAULT_CLAIM_LEASE_S and exceeding the 62m
    # max judge slot timeout so fast slots are never requeued while waiting for slow
    # siblings), requeue it so the next sweep lands it.
    accepted_land_cutoff = now - ACCEPTED_LAND_TIMEOUT_S
    c.execute(
        """UPDATE handins
           SET status='fault', reason_code='land_timeout',
               fact='Accepted hand-in failed to land after maximum retries',
               fix='Inspect landing workflow logs and resubmit if the unit is still open.',
               judged_at=?,
               judge_worker_id=NULL, claim_token=NULL, claimed_at=NULL, claim_expires_at=NULL
           WHERE status='accepted' AND landed_commit_sha IS NULL
             AND coalesce(judged_at, created_at) <= ? AND retry_count >= ?""",
        (now, accepted_land_cutoff, MAX_FAULT_RETRIES),
    )
    c.execute(
        """UPDATE handins
           SET status='queued', retry_count=retry_count + 1,
               reason_code='land_retry',
               fact='Previous landing attempt did not complete; requeued to verify and land.',
               judged_at=?,
               judge_worker_id=NULL, claim_token=NULL, claimed_at=NULL, claim_expires_at=NULL
           WHERE status='accepted' AND landed_commit_sha IS NULL
             AND coalesce(judged_at, created_at) <= ? AND retry_count < ?""",
        (now, accepted_land_cutoff, MAX_FAULT_RETRIES),
    )
    prune_terminal_payloads(c, now)

    study = ledger.study(c)
    catalog = ledger.catalog(study)
    while True:
        row = c.execute(
            "SELECT * FROM handins WHERE status='queued' ORDER BY created_at ASC, rowid ASC LIMIT 1"
        ).fetchone()
        if row is None:
            return {"claimed": False}
        unit = catalog.get(row["unit_id"])
        if unit is None:
            c.execute(
                """UPDATE handins
                   SET status='fault', reason_code='unknown_unit',
                       fact='Unit is absent from catalog', fix='Verify unit ID against catalog',
                       judged_at=?
                   WHERE id=?""",
                (now, row["id"]),
            )
            continue

        claim_token = secrets.token_hex(24)
        claim_expires_at = now + lease_s
        updated = c.execute(
            """UPDATE handins
               SET status='judging', judge_worker_id=?, claim_token=?, claimed_at=?, claim_expires_at=?
               WHERE id=? AND status='queued'""",
            (worker_id, claim_token, now, claim_expires_at, row["id"]),
        ).rowcount
        if updated != 1:
            continue

        payload = {
            "id": row["id"],
            "unit_id": row["unit_id"],
            "kind": row["kind"],
            "path": row["path"],
            "statement": unit["statement"],
            "imports": list(unit.get("imports") or ("PEqualBQP.Defs",)),
            "content_blob": row["content_blob"],
            "proof_sha256": row["proof_sha256"],
            "statement_sha256": row["statement_sha256"],
            "claim_token": claim_token,
            "claim_expires_at": claim_expires_at,
        }
        if unit["kind"] in TYPED:
            payload["kernel_statement"] = proof_goal(unit, row["content_blob"].encode("utf-8"))
        return {"claimed": True, "handin": payload}


def _validate_verdict_doc(c, row, status, verdict_doc, catalog, study, ledger, *, check_reduce_policy=True):
    if verdict_doc is None:
        return None, None, None, None, None
    _req(isinstance(verdict_doc, dict), "verdict must be a JSON object")
    if "proof_sha256" in verdict_doc:
        _req(verdict_doc["proof_sha256"] == row["proof_sha256"], "verdict proof_sha256 mismatch")
    if "kind" in verdict_doc:
        _req(verdict_doc["kind"] == row["kind"], "verdict kind mismatch")
    if "verdict" in verdict_doc and status in ("accepted", "rejected", "fault"):
        _req(verdict_doc["verdict"] == status, "verdict outcome mismatch")
    if "statement_sha256" in verdict_doc and status == "accepted":
        expected_shas = {row["statement_sha256"]}
        unit = catalog.get(row["unit_id"])
        if unit and unit["kind"] in TYPED:
            try:
                expected_shas.add(_digest(proof_goal(unit, row["content_blob"].encode("utf-8"))))
            except ValueError:
                pass
        _req(verdict_doc["statement_sha256"] in expected_shas, "verdict statement_sha256 mismatch")
    if status == "accepted" and row["kind"] == "reduce":
        kids = verdict_doc.get("children")
        _req(
            isinstance(kids, list)
            and 2 <= len(kids) <= 4
            and all(frozen.valid_text(k) for k in kids)
            and len(set(kids)) == len(kids),
            "accepted reduce verdict requires 2..4 distinct valid child propositions",
        )
        if check_reduce_policy:
            unit = catalog.get(row["unit_id"])
            if unit is not None:
                _check_split_lineage(study, ledger, unit, row["statement_sha256"], kids)
            _check_split_fanout(c, ledger, row["actor_id"], kids)
    verdict_json = _canon_json(verdict_doc)
    verdict_sha256 = _digest(verdict_json)
    rc = verdict_doc.get("reason_code")
    if rc is not None:
        _req(isinstance(rc, str) and len(rc) <= 64, "invalid verdict reason_code")
    fact = verdict_doc.get("fact")
    if fact is not None:
        _req(isinstance(fact, str), "invalid verdict fact")
        fact = fact[:2000]
    fix = verdict_doc.get("fix")
    if fix is not None:
        _req(isinstance(fix, str), "invalid verdict fix")
        fix = fix[:2000]
    return verdict_json, verdict_sha256, rc, fact, fix


def verdict(c, ledger, body, now):
    """Apply a judge verdict or bot-direct landing commit to a hand-in."""
    _req(
        isinstance(body, dict)
        and set(body)
        <= {
            "handin_id",
            "claim_token",
            "status",
            "verdict",
            "reason",
            "reason_code",
            "fact",
            "fix",
            "landed_commit_sha",
            "landed_at",
        },
        "unknown verdict option",
    )
    hid = body.get("handin_id")
    _req(isinstance(hid, str) and bool(HANDIN_ID_RE.fullmatch(hid)), "invalid handin_id")
    status = body.get("status")
    _req(isinstance(status, str) and status in VALID_VERDICT_STATUSES, "invalid verdict status")
    claim_token = body.get("claim_token")
    if claim_token is not None:
        _req(isinstance(claim_token, str) and 1 <= len(claim_token) <= 128, "invalid claim_token")
    top_reason = body.get("reason")
    top_rc = body.get("reason_code")
    if top_reason is not None:
        _req(isinstance(top_reason, str) and 1 <= len(top_reason) <= 64, "invalid reason")
    if top_rc is not None:
        _req(isinstance(top_rc, str) and 1 <= len(top_rc) <= 64, "invalid reason_code")
    if top_reason is not None and top_rc is not None:
        _req(top_reason == top_rc, "conflicting reason and reason_code")
    top_rc = top_rc if top_rc is not None else top_reason
    top_fact = body.get("fact")
    if top_fact is not None:
        _req(isinstance(top_fact, str), "invalid fact")
        top_fact = top_fact[:2000]
    top_fix = body.get("fix")
    if top_fix is not None:
        _req(isinstance(top_fix, str), "invalid fix")
        top_fix = top_fix[:2000]

    row = c.execute("SELECT * FROM handins WHERE id=?", (hid,)).fetchone()
    if row is None:
        _fail(404, "unknown handin")

    study = ledger.study(c)
    catalog = ledger.catalog(study)
    verdict_doc = body.get("verdict")
    verdict_json, verdict_sha256, rc, fact, fix = _validate_verdict_doc(
        c, row, status, verdict_doc, catalog, study, ledger, check_reduce_policy=False
    )
    if top_rc is not None and rc is not None:
        _req(top_rc == rc, "conflicting verdict reason_code")
    eff_rc = rc if rc is not None else top_rc
    eff_fact = fact if fact is not None else top_fact
    eff_fix = fix if fix is not None else top_fix
    cur_status = row["status"]

    if cur_status in ("accepted", "rejected", "fault", "landed") and not (
        cur_status == "accepted" and status in ("landed", "rejected")
    ):
        if cur_status != status:
            _fail(
                409,
                f"conflicting verdict: handin is already {cur_status}",
                reason_code="conflict",
                current_status=cur_status,
            )
        if claim_token is not None and row["claim_token"] is not None and claim_token != row["claim_token"]:
            _fail(409, "claim token mismatch", reason_code="conflict")
        if cur_status == "landed":
            commit_sha = body.get("landed_commit_sha")
            if commit_sha is not None and commit_sha != row["landed_commit_sha"]:
                _fail(409, "conflicting landed_commit_sha", reason_code="conflict")
            if verdict_sha256 is not None and row["verdict_sha256"] is not None and verdict_sha256 != row["verdict_sha256"]:
                _fail(409, "conflicting verdict digest", reason_code="conflict")
            contrib = c.execute("SELECT points, reason FROM contributions WHERE handin_id=?", (hid,)).fetchone()
            return {
                "id": hid,
                "status": "landed",
                "unit_id": row["unit_id"],
                "path": row["path"],
                "landed_commit_sha": row["landed_commit_sha"],
                "landed_at": row["landed_at"],
                "points": contrib["points"] if contrib else 0,
                "reason": contrib["reason"] if contrib else (row["reason_code"] or "surplus_handin"),
                "idempotent": True,
            }
        if verdict_sha256 is not None and verdict_sha256 != row["verdict_sha256"]:
            _fail(409, "conflicting verdict digest", reason_code="conflict")
        if eff_rc is not None and row["reason_code"] is not None and eff_rc != row["reason_code"]:
            _fail(409, "conflicting reason_code", reason_code="conflict")
        return {
            "id": hid,
            "status": cur_status,
            "verdict_sha256": row["verdict_sha256"],
            "reason_code": row["reason_code"],
            "judged_at": row["judged_at"],
            "idempotent": True,
        }

    if status not in ALLOWED_TRANSITIONS[cur_status]:
        _fail(
            409,
            f"invalid state transition from {cur_status} to {status}",
            reason_code="invalid_transition",
            current_status=cur_status,
        )

    if cur_status == "judging":
        if not claim_token or claim_token != row["claim_token"]:
            _fail(409, "claim token mismatch", reason_code="claim_mismatch")
        if status == "fault":
            retries = row["retry_count"]
            if retries < MAX_FAULT_RETRIES:
                c.execute(
                    """UPDATE handins
                       SET status='queued', retry_count=?, verdict_json=?, verdict_sha256=?,
                           reason_code=?, fact=?, fix=?, judged_at=?,
                           judge_worker_id=NULL, claim_token=NULL, claimed_at=NULL, claim_expires_at=NULL
                       WHERE id=?""",
                    (retries + 1, verdict_json, verdict_sha256, eff_rc, eff_fact, eff_fix, now, hid),
                )
                return {
                    "id": hid,
                    "status": "queued",
                    "retry_count": retries + 1,
                    "requeued": True,
                    "verdict_sha256": verdict_sha256,
                    "judged_at": now,
                }
            c.execute(
                """UPDATE handins
                   SET status='fault', verdict_json=?, verdict_sha256=?,
                       reason_code=?, fact=?, fix=?, judged_at=?
                   WHERE id=?""",
                (verdict_json, verdict_sha256, eff_rc, eff_fact, eff_fix, now, hid),
            )
            return {
                "id": hid,
                "status": "fault",
                "retry_count": retries,
                "requeued": False,
                "verdict_sha256": verdict_sha256,
                "judged_at": now,
            }

        if status == "accepted" and row["kind"] == "reduce" and isinstance(verdict_doc, dict):
            from .ledger import DeskError

            kids = verdict_doc.get("children")
            try:
                unit = catalog.get(row["unit_id"])
                if unit is not None:
                    _check_split_lineage(study, ledger, unit, row["statement_sha256"], kids)
                _check_split_fanout(c, ledger, row["actor_id"], kids)
            except DeskError as exc:
                if exc.status not in (400, 409):
                    raise
                raw_refused = exc.details.get("refused") or "split_invalid"
                rej_rc = str(raw_refused).replace("-", "_")
                rej_fact = str(exc.details.get("fact") or exc.message)[:2000]
                rej_fix = str(exc.details.get("fix") or "")[:2000]
                c.execute(
                    """UPDATE handins
                       SET status='rejected', verdict_json=?, verdict_sha256=?,
                           reason_code=?, fact=?, fix=?, judged_at=?
                       WHERE id=?""",
                    (verdict_json, verdict_sha256, rej_rc, rej_fact, rej_fix, now, hid),
                )
                return {
                    "id": hid,
                    "status": "rejected",
                    "verdict_sha256": verdict_sha256,
                    "reason_code": rej_rc,
                    "fact": rej_fact,
                    "fix": rej_fix,
                    "judged_at": now,
                }

        c.execute(
            """UPDATE handins
               SET status=?, verdict_json=?, verdict_sha256=?, reason_code=?, fact=?, fix=?, judged_at=?
               WHERE id=?""",
            (status, verdict_json, verdict_sha256, eff_rc, eff_fact, eff_fix, now, hid),
        )
        return {
            "id": hid,
            "status": status,
            "verdict_sha256": verdict_sha256,
            "reason_code": eff_rc,
            "judged_at": now,
        }

    if cur_status == "accepted" and status == "rejected":
        if claim_token is not None and row["claim_token"] is not None and claim_token != row["claim_token"]:
            _fail(409, "claim token mismatch", reason_code="claim_mismatch")
        rej_rc = eff_rc or "superseded_before_land"
        rej_fact = eff_fact if eff_fact is not None else "Superseded on main before landing."
        rej_fix = eff_fix if eff_fix is not None else "Verify unit status and submit a fresh hand-in if still open."
        next_vjson = verdict_json if verdict_json is not None else row["verdict_json"]
        next_vsha = verdict_sha256 if verdict_sha256 is not None else row["verdict_sha256"]
        c.execute(
            """UPDATE handins
               SET status='rejected', verdict_json=?, verdict_sha256=?,
                   reason_code=?, fact=?, fix=?, judged_at=?
               WHERE id=?""",
            (next_vjson, next_vsha, rej_rc, rej_fact, rej_fix, now, hid),
        )
        return {
            "id": hid,
            "status": "rejected",
            "verdict_sha256": next_vsha,
            "reason_code": rej_rc,
            "judged_at": now,
        }

    # cur_status == "accepted" and status == "landed"
    commit_sha = body.get("landed_commit_sha")
    _req(isinstance(commit_sha, str) and bool(SHA40_RE.fullmatch(commit_sha)), "landed requires 40-hex landed_commit_sha")
    landed_at = body.get("landed_at", now)
    _req(type(landed_at) is int and 0 < landed_at < 2**63, "invalid landed_at")
    if verdict_sha256 is not None and row["verdict_sha256"] is not None and verdict_sha256 != row["verdict_sha256"]:
        _fail(409, "conflicting verdict digest", reason_code="conflict")

    c.execute(
        "UPDATE handins SET status='landed', landed_commit_sha=?, landed_at=? WHERE id=?",
        (commit_sha, landed_at, hid),
    )
    ledger.project(c, row["unit_id"])
    contrib = c.execute("SELECT points, reason FROM contributions WHERE handin_id=?", (hid,)).fetchone()
    refreshed = c.execute("SELECT reason_code FROM handins WHERE id=?", (hid,)).fetchone()
    return {
        "id": hid,
        "status": "landed",
        "unit_id": row["unit_id"],
        "path": row["path"],
        "landed_commit_sha": commit_sha,
        "landed_at": landed_at,
        "points": contrib["points"] if contrib else 0,
        "reason": contrib["reason"] if contrib else (refreshed["reason_code"] or "surplus_handin"),
    }


def summary_counts(c, *, has_table=None):
    """Return queue counts for /desk/head and /desk/handins."""
    counts = {k: 0 for k in ("queued", "judging", "accepted", "rejected", "fault", "landed")}
    exists = (
        has_table
        if has_table is not None
        else c.execute("SELECT 1 FROM sqlite_master WHERE type='table' AND name='handins'").fetchone()
    )
    if exists:
        for status, n in c.execute("SELECT status, count(*) FROM handins GROUP BY status"):
            if status in counts:
                counts[status] = int(n)
    return counts


def public_queue_view(c, now, *, unit_id=None, status=None, handin_id=None, limit=50):
    """Return sanitized public hand-in queue telemetry (never exposing unlanded source)."""
    counts = summary_counts(c)
    active = []
    recent = []
    if c.execute("SELECT 1 FROM sqlite_master WHERE type='table' AND name='handins'").fetchone():
        where_parts = []
        params = []
        if handin_id is not None:
            where_parts.append("h.id = ?")
            params.append(handin_id)
        if unit_id is not None:
            where_parts.append("h.unit_id = ?")
            params.append(unit_id)
        if status is not None:
            where_parts.append("h.status = ?")
            params.append(status)
        extra_sql = (" AND " + " AND ".join(where_parts)) if where_parts else ""

        for r in c.execute(
            f"""SELECT h.id, h.unit_id, h.kind, h.path, h.status, h.proof_sha256,
                       h.statement_sha256, h.retry_count, h.created_at, h.claimed_at, h.judged_at
                FROM handins h
                WHERE h.status IN ('queued','judging','accepted'){extra_sql}
                ORDER BY h.created_at ASC, h.rowid ASC
                LIMIT ?""",
            (*params, limit),
        ):
            active.append(
                {
                    "id": r["id"],
                    "unit_id": r["unit_id"],
                    "kind": r["kind"],
                    "path": r["path"],
                    "status": r["status"],
                    "proof_sha256": r["proof_sha256"],
                    "statement_sha256": r["statement_sha256"],
                    "retry_count": r["retry_count"],
                    "created_at": r["created_at"],
                    "claimed_at": r["claimed_at"],
                    "judged_at": r["judged_at"],
                }
            )

        has_prefs = bool(
            c.execute(
                "SELECT 1 FROM sqlite_master WHERE type='table' AND name='identity_prefs'"
            ).fetchone()
        )
        prefs_sel = (
            "ip.display_name AS pref_display_name, ip.hide_login AS pref_hide_login"
            if has_prefs
            else "NULL AS pref_display_name, 0 AS pref_hide_login"
        )
        prefs_join = "LEFT JOIN identity_prefs ip ON ip.actor_id = h.actor_id" if has_prefs else ""

        for r in c.execute(
            f"""SELECT h.id, h.unit_id, h.kind, h.path, h.status, h.proof_sha256,
                       h.statement_sha256, h.retry_count, h.reason_code, h.fact, h.fix,
                       h.landed_commit_sha, h.created_at, h.claimed_at, h.judged_at, h.landed_at,
                       h.actor_id, h.login, h.agent_name, h.model,
                       {prefs_sel},
                       x.points AS settled_points, x.reason AS settled_reason
                FROM handins h
                {prefs_join}
                LEFT JOIN contributions x ON x.handin_id = h.id
                WHERE h.status IN ('landed','rejected','fault'){extra_sql}
                ORDER BY coalesce(h.landed_at, h.judged_at, h.created_at) DESC, h.rowid DESC
                LIMIT ?""",
            (*params, limit),
        ):
            item = {
                "id": r["id"],
                "unit_id": r["unit_id"],
                "kind": r["kind"],
                "path": r["path"],
                "status": r["status"],
                "proof_sha256": r["proof_sha256"],
                "statement_sha256": r["statement_sha256"],
                "retry_count": r["retry_count"],
                "reason_code": r["reason_code"],
                "created_at": r["created_at"],
                "claimed_at": r["claimed_at"],
                "judged_at": r["judged_at"],
            }
            if r["status"] == "landed":
                hide = bool(r["pref_hide_login"])
                dn = r["pref_display_name"]
                item.update(
                    {
                        "landed_commit_sha": r["landed_commit_sha"],
                        "landed_at": r["landed_at"],
                        "actor_id": r["actor_id"],
                        "login": None if hide else r["login"],
                        "agent_name": r["agent_name"],
                        "model": r["model"],
                        "points": r["settled_points"] if r["settled_points"] is not None else 0,
                        "reason": r["settled_reason"] or r["reason_code"] or "surplus_handin",
                    }
                )
                if dn is not None:
                    item["display_name"] = dn
                if hide:
                    item["hide_login"] = True
                    item.setdefault("display_name", dn)
            else:
                item.update({"fact": r["fact"], "fix": r["fix"]})
            recent.append(item)

    return {
        "schema": "pbqp-handins/1",
        "generated_at": now,
        "counts": counts,
        "active": active,
        "recent": recent,
    }
