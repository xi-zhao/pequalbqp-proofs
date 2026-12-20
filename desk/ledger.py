"""SQLite is the serialization boundary for assignment, receipt replay and awards."""

from collections import Counter
from contextlib import closing, contextmanager
from hashlib import sha256
import json
from pathlib import Path
import re
import secrets
import sqlite3
import time

from . import attribution, auth, fairness, fleet, forecasts, handins, milestones, papercuts, pending, reports, witnesses
from .lease_time import REASSIGNMENT, covered
from . import frozen, reductions
from .quantum_claim import TYPED, goal as claim_goal, shard

WINDOW, MAX_AGE, COOLDOWN = 20 * 60, 6 * 3600, 3600
PRICES = {"warmup": 15, "solid": 45, "hard": 140, "open": 420}
REASONS = {
    "hypothesis_too_weak",
    "missing_lemma",
    "statement_seems_false",
    "exhausted",
    "does_not_elaborate",
    "out_of_time",
    "other",
    "reduced",
    "submitted",
    "needs-tool",
    "too-big",
    "ask-unclear",
    "looks-false",
    "files-missing",
    "tried",
    "no-time",
    "taken-in-error",
}
PREFIX = "lean/PEqualBQP/Outside/"
# Settlement follows the current contribution projection, including after a replay.
PAID = "EXISTS (SELECT 1 FROM contributions WHERE lease_id=leases.id AND points>0)"
# A new grant is final for dispatch even if a replay later revokes the old payout.
SUPERSEDED = f"EXISTS (SELECT 1 FROM leases newer WHERE {REASSIGNMENT})"
CURRENT_ENV = 'NOT EXISTS (SELECT 1 FROM lease_environments x WHERE x.lease_id=leases.id AND x.environment<>?)'
HEAD_START = 30 * 60
ACTIVE = f"ended IS NULL AND expires_at>? AND NOT {PAID} AND NOT {SUPERSEDED}"


class DeskError(Exception):
    def __init__(self, status, message, **details):
        super().__init__(message)
        self.status, self.details = status, details


def required(ok, message):
    if not ok:
        raise DeskError(400, message)


def digest(statement):
    return sha256(statement.encode("utf-8")).hexdigest()


SCHEMA = (
    pending.SCHEMA
    + forecasts.SCHEMA
    + reductions.SCHEMA
    + attribution.SCHEMA
    + fleet.SCHEMA
    + auth.SCHEMA
    + reports.SCHEMA
    + papercuts.SCHEMA
    + handins.SCHEMA
    + milestones.SCHEMA
    + witnesses.SCHEMA
    + fairness.SCHEMA
    + """
CREATE TABLE IF NOT EXISTS season (
 id INTEGER PRIMARY KEY CHECK(id=1), repo TEXT NOT NULL, starts_at INTEGER NOT NULL
);
CREATE TABLE IF NOT EXISTS leases (
 id TEXT PRIMARY KEY, unit_id TEXT NOT NULL, actor_id INTEGER NOT NULL, login TEXT NOT NULL,
 model TEXT NOT NULL, price INTEGER NOT NULL, goal TEXT NOT NULL, issued_at INTEGER NOT NULL,
 expires_at INTEGER NOT NULL, ended INTEGER, reason TEXT
);
CREATE TABLE IF NOT EXISTS lease_environments (
 lease_id TEXT PRIMARY KEY REFERENCES leases(id), environment TEXT NOT NULL
);
CREATE TABLE IF NOT EXISTS parallel_claims (
 incumbent TEXT NOT NULL, challenger TEXT NOT NULL, PRIMARY KEY(incumbent,challenger)
);
CREATE TABLE IF NOT EXISTS search_reports (
 lease_id TEXT PRIMARY KEY REFERENCES leases(id), lo INTEGER NOT NULL, hi INTEGER NOT NULL,
 program_sha256 TEXT NOT NULL
);
CREATE INDEX IF NOT EXISTS lease_unit ON leases(unit_id,expires_at);
CREATE INDEX IF NOT EXISTS lease_owner ON leases(actor_id,issued_at);
CREATE TABLE IF NOT EXISTS acceptance_runs (
 pr INTEGER NOT NULL, head TEXT NOT NULL, base TEXT NOT NULL, run_id INTEGER NOT NULL,
 PRIMARY KEY(pr,head,base,run_id)
);
CREATE TABLE IF NOT EXISTS head_witnesses (
 pr INTEGER NOT NULL, head TEXT NOT NULL, actor_id INTEGER NOT NULL, seen_at INTEGER NOT NULL,
 run_id INTEGER NOT NULL, PRIMARY KEY(pr,head,actor_id)
);
CREATE TABLE IF NOT EXISTS submitted_heads (
 pr INTEGER NOT NULL, head TEXT NOT NULL, base TEXT NOT NULL, actor_id INTEGER NOT NULL,
 lease_id TEXT NOT NULL, opened_at INTEGER NOT NULL, seen_at INTEGER NOT NULL,
 PRIMARY KEY(pr,head,base,actor_id,lease_id,opened_at)
);
CREATE TABLE IF NOT EXISTS receipt_disputes (
 pr INTEGER NOT NULL, head TEXT NOT NULL, base TEXT NOT NULL, kind TEXT NOT NULL, payload TEXT NOT NULL,
 PRIMARY KEY(pr,head,base,kind,payload)
);
CREATE TABLE IF NOT EXISTS receipts (
 kind TEXT NOT NULL, pr INTEGER NOT NULL, head TEXT NOT NULL, base TEXT NOT NULL,
 path TEXT NOT NULL, unit_id TEXT NOT NULL, payload TEXT NOT NULL, PRIMARY KEY(kind,pr,head,base)
);
CREATE UNIQUE INDEX IF NOT EXISTS merged_once ON receipts(pr) WHERE kind='merged';
CREATE INDEX IF NOT EXISTS receipts_by_unit ON receipts(unit_id);
CREATE INDEX IF NOT EXISTS landed_path ON receipts(path) WHERE kind='merged';
CREATE TABLE IF NOT EXISTS contributions (
 contribution_id TEXT PRIMARY KEY, pr INTEGER UNIQUE, handin_id TEXT UNIQUE,
 unit_id TEXT NOT NULL, path TEXT NOT NULL UNIQUE, actor_id INTEGER NOT NULL,
 login TEXT NOT NULL, agent_name TEXT, head TEXT, merge_sha TEXT NOT NULL,
 run_id INTEGER, merged_at INTEGER NOT NULL, reduction INTEGER NOT NULL,
 points INTEGER NOT NULL, reason TEXT NOT NULL, lease_id TEXT, model TEXT
);
CREATE UNIQUE INDEX IF NOT EXISTS single_paid_claim ON contributions(lease_id) WHERE points>0;
"""
)


def migrate_contributions(c):
    """Losslessly migrate legacy PR-keyed contributions table to unified contribution_id schema."""
    cols = {r[1] for r in c.execute("PRAGMA table_info(contributions)").fetchall()}
    if not cols or "contribution_id" in cols:
        return
    c.execute("BEGIN IMMEDIATE")
    try:
        c.execute("ALTER TABLE contributions RENAME TO contributions_old")
        c.execute(
            """CREATE TABLE contributions (
             contribution_id TEXT PRIMARY KEY, pr INTEGER UNIQUE, handin_id TEXT UNIQUE,
             unit_id TEXT NOT NULL, path TEXT NOT NULL UNIQUE, actor_id INTEGER NOT NULL,
             login TEXT NOT NULL, agent_name TEXT, head TEXT, merge_sha TEXT NOT NULL,
             run_id INTEGER, merged_at INTEGER NOT NULL, reduction INTEGER NOT NULL,
             points INTEGER NOT NULL, reason TEXT NOT NULL, lease_id TEXT, model TEXT
            )"""
        )
        c.execute(
            """INSERT INTO contributions (
             contribution_id, pr, handin_id, unit_id, path, actor_id, login, agent_name,
             head, merge_sha, run_id, merged_at, reduction, points, reason, lease_id, model
            )
            SELECT
             'pr:' || pr, pr, NULL, unit_id, path, actor_id, login, NULL,
             head, merge_sha, run_id, merged_at, reduction, points, reason, lease_id, model
            FROM contributions_old"""
        )
        c.execute("DROP TABLE contributions_old")
        c.execute(
            "CREATE UNIQUE INDEX IF NOT EXISTS single_paid_claim ON contributions(lease_id) WHERE points>0"
        )
        c.execute("COMMIT")
    except Exception:
        c.execute("ROLLBACK")
        raise


class Ledger:
    def __init__(
        self,
        db,
        units,
        repo,
        landed=(),
        *,
        clock=time.time,
        base_branch="main",
        environment=None,
        read_only=False,
        fairness_policy=False,
    ):
        self.db, self.repo, self.base_branch = db, repo, base_branch
        self.read_only = bool(read_only)
        self.fairness_policy = bool(fairness_policy)
        self.environment = environment or frozen.environment(frozen.ROOT)
        self.units = {u["id"]: u for u in units}
        if len(self.units) != len(units) or not units:
            raise ValueError("a nonempty catalog with unique units is required")
        self.downstream = Counter(d for u in units for d in u.get("depends_on", []))
        if set(self.downstream) - self.units.keys():
            raise ValueError("unrecognized catalog dependency")
        for u in units:
            if (
                not re.fullmatch(r"L-[a-z0-9]+(?:-[a-z0-9]+)+", u["id"])
                or frozen.CHILD.fullmatch(u['id'])
                or u["level"] not in PRICES
            ):
                raise ValueError("invalid unit or level")
            if u['kind'] == 'search':
                shard(u)
        self.landed = set(landed)
        with closing(self.connect()) as c:
            if not self.read_only:
                c.execute("PRAGMA journal_mode=WAL")
                c.executescript(SCHEMA)
                fleet.migrate(c)
                migrate_contributions(c)
                c.execute(
                    "INSERT OR IGNORE INTO season VALUES (1,?,?)", (repo, int(clock()))
                )
                attribution.ensure_privacy_salt(c)
            self._has_handins = (
                c.execute(
                    "SELECT 1 FROM sqlite_master WHERE type='table' AND name='handins'"
                ).fetchone()
                is not None
            )
            self._has_identity_prefs = (
                c.execute(
                    "SELECT 1 FROM sqlite_master WHERE type='table' AND name='identity_prefs'"
                ).fetchone()
                is not None
            )
            row = c.execute(
                "SELECT repo,starts_at FROM season WHERE id=1"
            ).fetchone()
            if not row:
                raise ValueError("missing season metadata in ledger")
            bound_repo, self.starts_at = row
            if bound_repo != repo:
                raise ValueError("ledger is already bound to another repository")
            if c.execute(
                "SELECT 1 FROM leases WHERE reason='settled' LIMIT 1"
            ).fetchone():
                raise ValueError(
                    "legacy settled lease may hide a user release; preserve the database "
                    "and reconcile it offline; do not reset it"
                )
            if not self.read_only:
                fairness.ensure_indexes(c)
                fairness.seed_initial_units(c, self.units, self.starts_at)
                study = self.study(c)
                fairness.sync_opened_at(c, self, study, self.catalog(study), now=int(clock()))

    def connect(self):
        if self.read_only:
            uri = Path(self.db).resolve().as_uri() + "?mode=ro"
            c = sqlite3.connect(uri, uri=True, isolation_level=None, timeout=10)
        else:
            c = sqlite3.connect(self.db, isolation_level=None, timeout=10)
        c.execute("PRAGMA temp_store=MEMORY")
        c.row_factory = sqlite3.Row
        return c

    @contextmanager
    def tx(self):
        with closing(self.connect()) as c, c:
            c.execute("BEGIN IMMEDIATE")
            yield c

    def handbacks(self, c, unit):
        # Only structured mathematical reasons for this exact statement are useful to its next contributor.
        rows = c.execute("""SELECT reason, count(*) FROM leases WHERE unit_id=? AND goal=? AND reason IN
                          ('hypothesis_too_weak','missing_lemma','statement_seems_false','does_not_elaborate')
                          GROUP BY reason ORDER BY reason""", (unit['id'], digest(unit['statement'])))
        return dict(rows)

    def price(self, u):
        if u.get("practice_only"):
            return 0
        return PRICES[u["level"]] + min(80, self.downstream[u["id"]] * 20)

    def study(self, c):
        certificates = {(r['plan'], r['proof_sha256']): r for r in c.execute(
            '''SELECT plan,revision,run_id,min(proof_sha256) AS proof_sha256 FROM compositions
               GROUP BY plan,revision,run_id HAVING count(*)=1 ORDER BY run_id DESC,revision DESC''')}
        handin_reductions, handin_proofs = [], []
        if self._has_handins:
            for r in c.execute(
                """SELECT h.id, h.unit_id, h.actor_id, h.login, h.kind, h.path,
                          h.proof_sha256, h.statement_sha256, h.landed_commit_sha,
                          h.verdict_json, h.created_at, h.landed_at,
                          coalesce(le.environment, ?) AS environment
                   FROM handins h
                   LEFT JOIN lease_environments le ON le.lease_id = h.lease_id
                   WHERE h.status='landed'
                     AND (h.kind IN ('check','refute') OR (h.kind='reduce' AND h.verdict_json IS NOT NULL))""",
                (self.environment,),
            ):
                row = dict(r)
                if row["kind"] == "reduce":
                    handin_reductions.append(row)
                else:
                    handin_proofs.append(row)
        return reductions.Study(
            self.pairs(c),
            self.units,
            self.environment,
            certificates,
            handin_reductions=handin_reductions,
            handin_proofs=handin_proofs,
        )

    def catalog(self, study):
        return self.units | {uid: dict(u, origins=study.origins[uid]) for uid, u in study.children.items()}

    def closed(self, c, unit, study=None):
        study = study or self.study(c)
        if unit in study.closed or unit in study.retired:
            return True
        path = PREFIX + unit.replace("-", "_") + ".lean"
        # A landed filename is no longer available even if the other receipt is delayed.
        return (
            path in self.landed
            or c.execute(
                "SELECT 1 FROM receipts WHERE path=? AND kind='merged'", (path,)
            ).fetchone()
            is not None
            or (
                self._has_handins
                and c.execute(
                    "SELECT 1 FROM handins WHERE path=? AND status='landed'", (path,)
                ).fetchone()
                is not None
            )
        )

    def withdrawn(self, c, lease, study=None):
        study = study or self.study(c)
        unit = self.units.get(lease['unit_id']) or study.children.get(lease['unit_id'])
        return (
            unit is None
            or digest(unit["statement"]) != lease["goal"]
            or c.execute('SELECT 1 FROM lease_environments WHERE lease_id=? AND environment<>?',
                         (lease['id'], self.environment)).fetchone() is not None
            or self.closed(c, unit["id"], study)
        )

    def lease(self, c, lid, actor, now, study=None):
        r = c.execute(
            f"SELECT *, {PAID} AS settled, {SUPERSEDED} AS superseded FROM leases WHERE id=? AND actor_id=?",
            (lid, actor["id"]),
        ).fetchone()
        if r is None:
            raise DeskError(404, "unknown lease")
        withdrawn = self.withdrawn(c, r, study)
        report = {}
        if r['reason'] == 'exhausted':
            lo, hi, sha = c.execute('SELECT lo,hi,program_sha256 FROM search_reports WHERE lease_id=?', (lid,)).fetchone()
            report = {'search_range': [lo, hi], 'program_sha256': sha, 'evidence': 'self_reported'}
        return {
            k: r[k]
            for k in (
                "id",
                "unit_id",
                "login",
                "model",
                "price",
                "issued_at",
                "expires_at",
            )
        } | {
            "reason": r["reason"] or ("settled" if r["settled"] else None),
            "live": not (withdrawn or r["settled"] or r["superseded"])
            and r["ended"] is None
            and now < r["expires_at"],
            "withdrawn": withdrawn,
            "tier_info": fairness.tier_info(c, actor["id"]),
            "cooldown_until": fairness.cooldown_info(c, actor["id"], now)["cooldown_until"],
        } | report

    def refresh_eligible(self, c, lid, actor_id, pr, head, base):
        lease = c.execute('SELECT * FROM leases WHERE id=? AND actor_id=?', (lid, actor_id)).fetchone()
        return bool(lease and any(covered(c, lease, r['opened_at'], r['seen_at']) for r in c.execute(
            '''SELECT opened_at,seen_at FROM submitted_heads WHERE pr=? AND actor_id=? AND lease_id=? AND head=? AND base=?''',
            (pr, actor_id, lid, head, base))))

    def capacity(self, c, actor, now, study=None):
        study = study or self.study(c)
        catalog = self.units | study.admitted
        # Verified direct work counts even when unleased; public practice does not.
        checked = sum(
            not catalog.get(uid, {}).get("practice_only")
            for (uid,) in c.execute(
                "SELECT unit_id FROM contributions WHERE actor_id=? AND reduction=0 AND reason!='practice'",
                (actor["id"],),
            )
        )
        expired = sum(
            not self.withdrawn(c, r, study)
            for r in c.execute(
                f"""
                SELECT * FROM leases WHERE actor_id=? AND ended IS NULL AND expires_at>? AND expires_at<=?
                AND NOT {PAID} AND NOT EXISTS (SELECT 1 FROM pr_activity WHERE lease_id=leases.id)
                AND NOT EXISTS (SELECT 1 FROM leases newer WHERE {REASSIGNMENT}
                                AND newer.issued_at<leases.expires_at)
                """,
                (actor["id"], now - 3600, now),
            )
        )
        return max(2, 2 + checked - expired)

    def available_at(self, c, u, goal, actor, now, *, finished=False):
        uid = u["id"]
        # A heartbeat extends exclusivity against ordinary work, not the head start
        # against someone bringing a proof. PR holds and cooldowns are independent.
        until = f"issued_at+{HEAD_START}" if finished else "expires_at"
        busy = c.execute(
            f"SELECT max({until}) FROM leases WHERE unit_id=? AND goal=? AND {ACTIVE} AND {CURRENT_ENV}",
            (uid, goal, now, self.environment),
        ).fetchone()[0]
        cool = c.execute(
            "SELECT max(ended)+? FROM leases WHERE actor_id=? AND unit_id=? AND reason IN ('other','out_of_time')",
            (COOLDOWN, actor["id"], uid),
        ).fetchone()[0]
        # GitHub dates have one-second precision. Don't issue a competing grant
        # in the same clock tick as a submission handback: a delayed witness for
        # the original proof must remain distinguishable from the new grant.
        boundary = c.execute("SELECT max(ended)+1 FROM leases WHERE unit_id=? AND ended>=? AND reason='submitted'",
                             (uid, now)).fetchone()[0]
        return max(busy or 0, cool or 0, boundary or 0, pending.wait_until(c, uid, goal, now, self.environment))

    def next(
        self,
        c,
        actor,
        now,
        *,
        model="unknown",
        unit=None,
        program=None,
        level=None,
        kind=None,
        mode=None,
        another=False,
        proof_of=None,
        hard=False,
    ):
        required(proof_of is None or (isinstance(proof_of, str) and proof_of and unit is None),
                 "supply one proof-of target, not both unit and proof-of")
        if proof_of is not None:
            unit = proof_of
        required(
            type(model) is str and re.fullmatch(r"[\w. :/+@-]{1,100}", model),
            "invalid model label",
        )
        study = self.study(c)
        catalog = self.catalog(study)
        required(level is None or level in PRICES, "unknown level")
        required(
            program is None
            or any(u["program"] == program for u in catalog.values()),
            "unknown program",
        )
        required(
            kind in (None, "prove", "refute", "value", "search", "cut"),
            "unsupported unit kind",
        )
        required(mode in (None, "check", "reduce", "refute"), "unknown proof mode")
        required(kind != "cut" or mode in (None, "reduce"), "cut requires reduction mode")

        def compatible(u):
            return (
                (u.get("reductions") is True if kind == "cut" else kind is None or kind == u["kind"])
                and (mode != "check" or u["kind"] == "prove" or u["kind"] in TYPED)
                and (mode != "reduce" or u.get("reductions"))
                and (mode != "refute" or u.get("refutation") or u["kind"] == "refute")
            )

        def matches(u):
            return (
                compatible(u)
                and (unit is None or unit == u["id"])
                and (program is None or program == u["program"])
                and (level is None or level == u["level"])
            )

        def result(lid, uid):
            return {
                "gap": catalog[uid],
                "handbacks": self.handbacks(c, catalog[uid]),
                "prior_conclusions": milestones.prior_conclusions(c, uid),
                "lease": self.lease(c, lid, actor, now, study),
                "repo": self.repo,
                "base_branch": self.base_branch,
            }

        held = 0
        withdrawn_target = False
        for r in c.execute(
            f"SELECT * FROM leases WHERE actor_id=? AND {ACTIVE} ORDER BY issued_at,rowid",
            (actor["id"], now),
        ):
            uid = r["unit_id"]
            if self.withdrawn(c, r, study):
                if uid == unit:
                    withdrawn_target = True
                continue
            held += 1
            if (not another or unit == uid) and matches(catalog[uid]):
                return result(r["id"], uid)
        if withdrawn_target and (not another or unit not in catalog):
            raise DeskError(410, "the leased statement was withdrawn", withdrawn=True)
        if unit is not None:
            if unit not in catalog:
                raise DeskError(404, "unknown unit")
            if self.closed(c, unit, study):
                raise DeskError(410, "unit already settled", withdrawn=True)
        tinfo = fairness.tier_info(c, actor["id"]) if self.fairness_policy else None
        allowed_levels = set(tinfo["allowed_levels"]) if tinfo is not None else None
        if self.fairness_policy:
            if unit is not None and catalog[unit]["level"] not in allowed_levels:
                lvl = catalog[unit]["level"]
                req_tier = fairness.required_tier_for_level(lvl)
                raise DeskError(
                    403,
                    f"unit {unit} ({lvl}) requires Tier {req_tier}",
                    refused="tier",
                    tier=tinfo["tier"],
                    required_tier=req_tier,
                    unit=unit,
                    level=lvl,
                    next_unlock=tinfo["next_unlock"],
                    fact=(
                        f"Account is Tier {tinfo['tier']} ({tinfo['verified_proofs']} verified proofs); "
                        f"level '{lvl}' requires Tier {req_tier}."
                    ),
                    fix=tinfo["next_unlock"] or "Choose an allowed warmup or solid unit.",
                )
            if level is not None and level not in allowed_levels:
                req_tier = fairness.required_tier_for_level(level)
                raise DeskError(
                    403,
                    f"level '{level}' requires Tier {req_tier}",
                    refused="tier",
                    tier=tinfo["tier"],
                    required_tier=req_tier,
                    level=level,
                    next_unlock=tinfo["next_unlock"],
                    fact=(
                        f"Account is Tier {tinfo['tier']} ({tinfo['verified_proofs']} verified proofs); "
                        f"level '{level}' requires Tier {req_tier}."
                    ),
                    fix=tinfo["next_unlock"] or "Choose an allowed warmup or solid unit.",
                )
            if held >= tinfo["take_limit"]:
                limit = tinfo["take_limit"]
                raise DeskError(
                    409,
                    "account at tier take limit",
                    refused="take-limit",
                    tier=tinfo["tier"],
                    take_limit=limit,
                    capacity=limit,
                    active_leases=held,
                    next_unlock=tinfo["next_unlock"],
                    fact=f"Account holds {held} active lease(s); Tier {tinfo['tier']} take_limit is {limit}.",
                    fix=(
                        "Submit, release, or finish an existing lease"
                        + (f"; {tinfo['next_unlock']}" if tinfo["next_unlock"] else "")
                        + "."
                    ),
                )
        else:
            capacity = self.capacity(c, actor, now, study)
            if held >= capacity:
                raise DeskError(409, "account at lease capacity", capacity=capacity)
        if held and not another and proof_of is None:
            raise DeskError(
                409, "no held lease matches; use --another to take another unit"
            )
        opened_map = fairness.sync_opened_at(c, self, study, catalog, now=now)
        if self.fairness_policy and unit is not None and held >= 1:
            opens_at = fairness.fresh_window_opens_at(opened_map.get(unit), now)
            if opens_at is not None:
                raise DeskError(
                    409,
                    "unit is in its 15-minute fresh-window for idle accounts",
                    refused="fresh-window",
                    unit=unit,
                    opens_at=opens_at,
                    retry_after_s=opens_at - now,
                    fact=(
                        f"Unit {unit} opened within the last 15 minutes and is reserved for "
                        f"accounts with 0 active leases until {opens_at}."
                    ),
                    fix="wait until opens_at or take another open unit",
                )
        waits = []
        # Advance an ordinary searcher past their own reports. Anyone can explicitly
        # recheck the shard, and another account's report never establishes exhaustion.
        reported = set() if unit is not None else {
            (r['unit_id'], r['goal']) for r in c.execute(
                "SELECT unit_id,goal FROM leases WHERE actor_id=? AND reason='exhausted'", (actor['id'],))
        }
        candidates = catalog.values()
        if hard:
            # Upstream publishes a preference, not its ranking function. Season 1
            # tries higher levels first, retaining catalog order within each level.
            candidates = sorted(candidates, key=lambda u: PRICES[u["level"]], reverse=True)
        for u in candidates:
            uid = u["id"]
            if not matches(u) or self.closed(c, uid, study):
                continue
            if self.fairness_policy:
                if u["level"] not in allowed_levels:
                    continue
                if held >= 1:
                    opens_at = fairness.fresh_window_opens_at(opened_map.get(uid), now)
                    if opens_at is not None:
                        waits.append(opens_at - now)
                        continue
            goal = digest(u["statement"])
            if (uid, goal) in reported:
                continue
            available = self.available_at(
                c, u, goal, actor, now, finished=proof_of is not None
            )
            if available > now:
                waits.append(available - now)
                continue
            lid = secrets.token_hex(16)
            if proof_of is not None:
                # Snapshot the specific live claims *before* inserting this grant.
                # Older settled/superseded claims must never revive on receipt replay.
                c.execute(f"""INSERT INTO parallel_claims SELECT id,? FROM leases
                    WHERE unit_id=? AND goal=? AND {ACTIVE} AND {CURRENT_ENV}""", (lid, uid, goal, now, self.environment))
            c.execute(
                "INSERT INTO leases VALUES(?,?,?,?,?,?,?,?,?,NULL,NULL)",
                (
                    lid,
                    uid,
                    actor["id"],
                    actor["login"],
                    model,
                    self.price(u),
                    goal,
                    now,
                    now + WINDOW,
                ),
            )
            c.execute('INSERT INTO lease_environments VALUES(?,?)', (lid, self.environment))
            return result(lid, uid)
        # Alternatives are suggestions, not grants. A targeted follow-up must be able to take them.
        target = catalog.get(unit, {})
        hint_kind = kind or target.get("kind")
        hint_level = level or target.get("level")
        ranks = {name: i for i, name in enumerate(PRICES)}
        nearest = []
        for u in catalog.values():
            if (
                not compatible(u)
                or (not kind and hint_kind and u["kind"] != hint_kind)
                or self.closed(c, u["id"], study)
            ):
                continue
            if self.fairness_policy:
                if u["level"] not in allowed_levels:
                    continue
                if held >= 1 and fairness.fresh_window_opens_at(opened_map.get(u["id"]), now) is not None:
                    continue
            if (
                self.available_at(
                    c, u, digest(u["statement"]), actor, now
                )
                <= now
            ):
                nearest.append(
                    {"unit": u["id"], "level": u["level"], "price": self.price(u)}
                )
        nearest.sort(
            key=lambda r: (
                abs(ranks[r["level"]] - ranks[hint_level]) if hint_level else 0,
                -r["price"],
                r["unit"],
            )
        )
        out = {
            "gap": None,
            "lease": None,
            "retry_after_s": min(waits) if waits else None,
            "nearest": nearest[:3],
        }
        if self.fairness_policy:
            out["reason"] = "nothing-to-do"
            out["tier_info"] = tinfo
        return out

    def update(self, c, actor, now, lid, reason=None, *, program_sha256=None, line=None):
        if line is not None:
            required(reason is not None, "line is only used on release")
            milestones.validate_release_line(line)
        view = self.lease(c, lid, actor, now)
        if not view["live"]:
            raise DeskError(410, "lease is no longer live", withdrawn=view["withdrawn"])
        if reason == 'exhausted':
            unit = self.units.get(view['unit_id'], {})
            required(unit.get('kind') == 'search', 'exhausted requires a search lease')
            required(isinstance(program_sha256, str) and re.fullmatch(r'[0-9a-f]{64}', program_sha256),
                     'exhausted requires the lowercase SHA-256 of the search program')
            c.execute('INSERT INTO search_reports VALUES(?,?,?,?)', (lid, *shard(unit), program_sha256))
        else:
            required(program_sha256 is None, 'program_sha256 is only used for exhausted')
        if reason is None:
            c.execute(
                "UPDATE leases SET expires_at=? WHERE id=?",
                (min(now + WINDOW, view["issued_at"] + MAX_AGE), lid),
            )
        else:
            required(reason in REASONS, "invalid release reason")
            lease_row = c.execute("SELECT * FROM leases WHERE id=?", (lid,)).fetchone()
            c.execute(
                "UPDATE leases SET ended=?,reason=? WHERE id=?", (now, reason, lid)
            )
            if reason == "tried" and line is not None:
                milestones.record_drop_dead_end(c, lease_row, actor, line, now)
        return self.lease(c, lid, actor, now)

    def parse_path(self, path):
        m = re.fullmatch(
            PREFIX + r"(?:L_([a-z0-9_]+)|R_([a-z0-9_]+)_[1-9][0-9]{0,2})\.lean", path
        )
        required(m, "invalid proof path")
        uid = "L-" + (m[1] or m[2]).replace("_", "-")
        # Receipts describe an immutable base's catalog, not today's assignments.
        # A signed merge can withdraw a path but cannot by itself award credit.
        return uid, bool(m[2])

    def receipt(self, c, e):
        k = e.get("kind")
        if k == 'composed':
            required(e.get('repo') == self.repo and type(e.get('run_id')) is int and 0 < e['run_id'] < 2**63,
                     'invalid composition source')
            for key, pattern in [('plan', frozen.HEX), ('proof_sha256', frozen.HEX), ('revision', re.compile('[a-f0-9]{40}'))]:
                required(isinstance(e.get(key), str) and pattern.fullmatch(e[key]), 'invalid composition ' + key)
            c.execute('INSERT OR IGNORE INTO compositions VALUES (?,?,?,?)',
                      (e['plan'], e['revision'], e['run_id'], e['proof_sha256']))
            self.project(c, None)
            if c.execute('SELECT count(*) FROM compositions WHERE plan=? AND revision=? AND run_id=?',
                         (e['plan'], e['revision'], e['run_id'])).fetchone()[0] > 1:
                return {'state': 'conflict', 'error': 'inconsistent composition certificate'}
            return {'state': 'recorded'}
        required(
            k in ("seen", "closed", "accepted", "merged")
            and e.get("repo") == self.repo,
            "unexpected receipt source",
        )
        for f in ("pr", "actor_id", "run_id"):
            required(type(e.get(f)) is int and 0 < e[f] < 2**63, "invalid " + f)
        patterns = {"head": r"[a-f0-9]{40}", "login": r"[\w\[\]-]{1,100}"}
        if k in ("accepted", "merged"):
            patterns.update(
                base=r"[a-f0-9]{40}", sha256=r"[a-f0-9]{64}", path=r".{1,200}"
            )
        for f, pat in patterns.items():
            required(
                isinstance(e.get(f), str) and re.fullmatch(pat, e[f]), "invalid " + f
            )
        if k in ("seen", "closed"):
            at = e.get("seen_at" if k == "seen" else "closed_at")
            required(type(at) is int and 0 < at < 2**63, "invalid activity clock")
            pending.observe(c, e, at)
            if k == "closed":
                return {"state": "closed"}
            changed = c.execute(
                """INSERT INTO head_witnesses VALUES(?,?,?,?,?)
                ON CONFLICT(pr,head,actor_id) DO UPDATE SET seen_at=excluded.seen_at,run_id=excluded.run_id
                WHERE excluded.seen_at < head_witnesses.seen_at""",
                (e["pr"], e["head"], e["actor_id"], e["seen_at"], e["run_id"]),
            ).rowcount
            if 'submission' in e:
                s = e['submission']
                required(isinstance(s, dict) and set(s) == {'lease_id', 'base', 'opened_at'}
                         and isinstance(s['lease_id'], str) and re.fullmatch('[a-f0-9]{32}', s['lease_id'])
                         and isinstance(s['base'], str) and re.fullmatch('[a-f0-9]{40}', s['base'])
                         and type(s['opened_at']) is int and 0 < s['opened_at'] <= at, 'invalid original PR witness')
                changed += c.execute('''INSERT INTO submitted_heads VALUES(?,?,?,?,?,?,?)
                    ON CONFLICT DO UPDATE SET seen_at=excluded.seen_at WHERE excluded.seen_at < submitted_heads.seen_at''',
                    (e['pr'], e['head'], s['base'], e['actor_id'], s['lease_id'], s['opened_at'], at)).rowcount
            if changed:
                # An earlier original head can authorize a later, verified refresh
                # on the same PR. Its signed observation can arrive after the merge.
                merged = c.execute(
                    "SELECT unit_id FROM receipts WHERE kind='merged' AND pr=?",
                    (e["pr"],),
                ).fetchone()
                if merged:
                    self.project(c, merged[0])
            return {"state": "witnessed"}
        uid, cut = self.parse_path(e["path"])
        if k == "accepted":
            if 'refresh_of' in e:
                anchor = e['refresh_of']
                required(isinstance(anchor, dict) and set(anchor) == {'head', 'base'} and all(
                    isinstance(anchor[k], str) and re.fullmatch('[a-f0-9]{40}', anchor[k]) and anchor[k] != e[k]
                    for k in ('head', 'base')), 'invalid proof refresh anchor')
            if 'environment' in e or 'refresh_of' in e or frozen.CHILD.fullmatch(uid):
                required(isinstance(e.get('environment'), str) and frozen.HEX.fullmatch(e['environment']), 'invalid proof environment')
            if 'answer' in e:
                answer = e['answer']
                required(not cut and isinstance(answer, dict) and set(answer) == {'claim', 'goal_sha256'}
                         and isinstance(answer['claim'], str) and re.fullmatch(r'exhausted|(?:value|found) (?:0|[1-9][0-9]{0,3})', answer['claim'])
                         and isinstance(answer['goal_sha256'], str) and frozen.HEX.fullmatch(answer['goal_sha256']), 'invalid answer receipt')
                unit = self.units.get(uid)
                if unit and digest(unit['statement']) == e.get('statement_sha256'):
                    try:
                        expected = claim_goal(unit, answer['claim'])
                    except ValueError as exc:
                        raise DeskError(400, str(exc)) from exc
                    required(digest(expected) == answer['goal_sha256'], 'answer does not match the instantiated goal')
            if 'reduction' in e:
                evidence = e['reduction']
                required(cut and not frozen.CHILD.fullmatch(uid) and reductions.check_evidence(evidence) and evidence['environment'] == e.get('environment')
                         and digest(evidence['statement']) == e.get('statement_sha256'), 'invalid frozen reduction evidence')
            if 'verdict_mode' in e:
                vm = e['verdict_mode']
                required(
                    isinstance(vm, str) and vm in ('prove', 'refute', 'reduce'),
                    'invalid verdict mode',
                )
                if cut:
                    required(vm == 'reduce', 'reduction receipt must use verdict_mode=reduce')
                else:
                    required(vm in ('prove', 'refute'), 'direct proof receipt must use verdict_mode prove or refute')
            required(
                e.get("unit") == uid
                and isinstance(e.get("statement_sha256"), str)
                and re.fullmatch(r"[a-f0-9]{64}", e["statement_sha256"]),
                "invalid unit or goal",
            )
            required(
                type(e.get("head_seen_at")) is int and 0 < e["head_seen_at"] < 2**63,
                "invalid head clock",
            )
        else:
            required(
                isinstance(e.get("merge_sha"), str)
                and re.fullmatch(r"[a-f0-9]{40}", e["merge_sha"]),
                "invalid merge SHA",
            )
            required(
                type(e.get("opened_at")) is int
                and type(e.get("merged_at")) is int
                and 0 < e["opened_at"] <= e["merged_at"] < 2**63,
                "invalid merge clock",
            )
            lid = e.get("lease_id")
            required(
                lid is None
                or (isinstance(lid, str) and re.fullmatch(r"[a-f0-9]{32}", lid)),
                "invalid lease ID",
            )
        key = (e["pr"], e["head"], e["base"])
        c.execute(
            "INSERT OR IGNORE INTO receipts VALUES(?,?,?,?,?,?,?)",
            (k, *key, e["path"], uid, json.dumps(e)),
        )
        rows = {
            r["kind"]: json.loads(r["payload"])
            for r in c.execute(
                "SELECT kind,payload FROM receipts WHERE pr=? AND head=? AND base=?",
                key,
            )
        }
        old = rows.get(k)
        mutable = (
            ("run_id", "login", "head_seen_at")
            if k == "accepted"
            else ("run_id", "login")
        )
        # Allow backward-compatible replay between legacy accepted receipts (no verdict_mode)
        # and enriched receipts carrying verdict_mode, while still disputing two explicit
        # incompatible verdict_mode values.
        vm_conflict = (
            k == "accepted"
            and old is not None
            and "verdict_mode" in old
            and "verdict_mode" in e
            and old["verdict_mode"] != e["verdict_mode"]
        )
        ignored = set(mutable) | ({"verdict_mode"} if k == "accepted" else set())
        if not old or vm_conflict or any(
            old.get(f) != e.get(f) for f in set(e) | set(old) if f not in ignored
        ):
            # Preserve signed contradictory facts. Never let an exception roll back
            # a genuine merge observation or leave a formerly paid row in place.
            c.execute(
                "INSERT OR IGNORE INTO receipt_disputes VALUES (?,?,?,?,?)",
                (*key, k, json.dumps(e, sort_keys=True)),
            )
            actual = c.execute(
                "SELECT unit_id FROM receipts WHERE pr=? AND kind='merged'", (e["pr"],)
            ).fetchone()
            if actual:
                self.project(c, actual[0])
            return {
                "state": "conflict",
                "error": "conflicting receipt for the same event",
            }
        if c.execute(
            "SELECT 1 FROM receipt_disputes WHERE pr=? AND (kind='merged' OR (head=? AND base=?))",
            key,
        ).fetchone():
            return {"state": "conflict", "error": "receipt is disputed"}
        if k == 'accepted':
            c.execute('INSERT OR IGNORE INTO acceptance_runs VALUES(?,?,?,?)', (*key, e['run_id']))
            merged_payload = dict(old)
            updated = False
            if e["head_seen_at"] < old["head_seen_at"]:
                merged_payload["head_seen_at"] = e["head_seen_at"]
                merged_payload["run_id"] = e["run_id"]
                merged_payload["login"] = e["login"]
                updated = True
            if "verdict_mode" not in old and "verdict_mode" in e:
                merged_payload["verdict_mode"] = e["verdict_mode"]
                updated = True
            if updated:
                c.execute(
                    "UPDATE receipts SET payload=? WHERE kind=? AND pr=? AND head=? AND base=?",
                    (json.dumps(merged_payload), k, *key),
                )
                rows[k] = merged_payload
        if len(rows) != 2:
            return {"state": "awaiting_" + ("accepted" if k == "merged" else "merge")}
        a, m = rows["accepted"], rows["merged"]
        if any(a[f] != m[f] for f in ("actor_id", "sha256", "path")):
            return {"state": "conflict", "error": "merge and kernel receipt disagree"}
        if m["opened_at"] < self.starts_at:
            return {
                "state": "preseason",
                "points": 0,
            }  # Never backfill pilots as ranked contributions.
        self.project(c, uid)
        entry = c.execute(
            "SELECT points,reason FROM contributions WHERE pr=?", (e["pr"],)
        ).fetchone()
        return (
            {"state": "settled", **dict(entry)}
            if entry
            else {"state": "surplus", "points": 0, "reason": "path_already_settled"}
        )

    def pairs(self, c, uid=None):
        return [
            (json.loads(a), json.loads(m), first_seen)
            for a, m, first_seen in c.execute(
                """
            SELECT a.payload,m.payload,w.seen_at FROM receipts a JOIN receipts m USING(pr,head,base,path,unit_id)
            LEFT JOIN head_witnesses w ON w.pr=a.pr AND w.head=a.head AND w.actor_id=json_extract(a.payload,'$.actor_id')
            WHERE a.kind='accepted' AND m.kind='merged' AND (? IS NULL OR a.unit_id=?)
            AND json_extract(m.payload,'$.opened_at')>=?
            AND json_extract(a.payload,'$.actor_id')=json_extract(m.payload,'$.actor_id')
            AND json_extract(a.payload,'$.sha256')=json_extract(m.payload,'$.sha256')
            AND NOT EXISTS (SELECT 1 FROM receipt_disputes d WHERE d.pr=m.pr
                            AND (d.kind='merged' OR (d.head=m.head AND d.base=m.base)))
            ORDER BY json_extract(m.payload,'$.merged_at'),m.pr""",
                (uid, uid, self.starts_at),
            )
        ]

    def project(self, c, uid):
        study = self.study(c)
        affected = {uid} if uid else set()
        research_parents = {r[0] for r in c.execute("""SELECT DISTINCT unit_id FROM receipts
            WHERE kind='accepted' AND json_type(payload,'$.reduction')='object'""")}
        if self._has_handins:
            research_parents.update(
                r[0] for r in c.execute("SELECT DISTINCT unit_id FROM handins WHERE kind='reduce' AND status='landed'")
            )
        if uid is None or frozen.CHILD.fullmatch(uid) or uid in research_parents:
            # Include historical parent versions when a disputed input removes their winning plan.
            affected.update(research_parents)
            affected.update(study.admitted)
            affected.update(v['parent'] for v in study.archived.values())
            affected.update(r[0] for r in c.execute("SELECT DISTINCT unit_id FROM contributions WHERE unit_id LIKE 'L-child-%'"))
        for unit in affected:
            self.score(c, unit, study)
        if not self.read_only and study.children:
            fairness.sync_opened_at(c, self, study, self.catalog(study), now=None)

    def score(self, c, uid, study):
        c.execute("DELETE FROM contributions WHERE unit_id=?", (uid,))
        if frozen.CHILD.fullmatch(uid) and uid not in study.admitted:
            return
        cuts, paths, paid = set(), set(), set()
        solved = False
        pairs = self.pairs(c, uid)
        pr_items = [
            (m["merged_at"], 0, m["pr"], 0, "", (a, m, first_seen))
            for a, m, first_seen in pairs
        ]
        direct_pr_min = min(
            (m["merged_at"] for a, m, _ in pairs if not a["path"].startswith(PREFIX + "R_")),
            default=None,
        )
        hi_items = []
        if self._has_handins:
            for h in c.execute(
                """SELECT h.*, le.environment AS lease_env
                   FROM handins h
                   LEFT JOIN lease_environments le ON le.lease_id = h.lease_id
                   WHERE h.unit_id=? AND h.status='landed'""",
                (uid,),
            ):
                cut = h["kind"] == "reduce" or h["path"].startswith(PREFIX + "R_")
                landed_at = h["landed_at"] or 0
                sort_ts = reductions._direct_sort_ts(cut, landed_at, h["created_at"], direct_pr_min)
                hi_items.append((sort_ts, 1, landed_at, h["created_at"], h["id"], h))
        for _, is_handin, _, _, _, payload in sorted(pr_items + hi_items, key=lambda x: x[:5]):
            if is_handin == 0:
                a, m, first_seen = payload
                if a['path'] in paths:
                    continue
                if child := study.admitted.get(uid):
                    if a.get('environment') != child['environment'] or a['statement_sha256'] != digest(child['statement']):
                        continue
                paths.add(a["path"])
                cut = a["path"].startswith(PREFIX + "R_")
                actor_id = m["actor_id"]
                lease = c.execute(
                    "SELECT * FROM leases WHERE id=? AND actor_id=? AND unit_id=?",
                    (m["lease_id"], actor_id, uid),
                ).fetchone()
                value, reason = 0, "unleased"
                if lease:
                    # Both the PR and the accepted head must arrive during the lease.
                    # GitHub event clocks count, never Git author dates or CI latency.
                    seen = min(a["head_seen_at"], first_seen or a["head_seen_at"])
                    if anchor := a.get('refresh_of'):
                        # The signer proved that every intervening base only added
                        # other units and every proof byte stayed the same. Only a
                        # GitHub observation for this PR, actor, lease AND original
                        # immutable refs can inherit the original submission time.
                        original = c.execute('''SELECT seen_at FROM submitted_heads WHERE
                            pr=? AND actor_id=? AND lease_id=? AND head=? AND base=? AND opened_at=?''',
                            (m['pr'], actor_id, lease['id'], anchor['head'], anchor['base'], m['opened_at'])).fetchone()
                        if original:
                            seen = min(seen, original['seen_at'])
                    if seen > m["merged_at"] or not covered(c, lease, m["opened_at"], seen):
                        reason = "not_live_at_submission"
                    elif lease["goal"] != a["statement_sha256"]:
                        reason = "statement_changed"
                    elif c.execute('SELECT 1 FROM lease_environments WHERE lease_id=? AND environment IS NOT ?',
                                   (lease['id'], a.get('environment'))).fetchone():
                        reason = 'environment_changed'
                    elif not lease["price"]:
                        reason = "practice"
                    elif lease["id"] in paid:
                        reason = "lease_already_credited"
                    else:
                        value, reason = (
                            (max(1, lease["price"] // 4) if cut else lease["price"]),
                            "leased",
                        )
                epoch = a.get('environment', a.get('reduction', {}).get('environment', self.environment))
                stmt_sha = a['statement_sha256']
                landed = (m['merged_at'], 0, m['pr'], '')
                item_key = a['pr']
                needs_comp = bool(a.get('reduction'))
                row_meta = (
                    f"pr:{m['pr']}", m["pr"], None, a["path"], actor_id, m["login"],
                    None, a["head"], m["merge_sha"], a["run_id"], m["merged_at"],
                    lease["model"] if lease else None, None,
                )
            else:
                h = payload
                epoch = h["lease_env"] or self.environment
                stmt_sha = h["statement_sha256"]
                if child := study.admitted.get(uid):
                    if epoch != child["environment"] or stmt_sha != digest(child["statement"]):
                        continue
                if h["path"] in paths:
                    c.execute("UPDATE handins SET reason_code='surplus_handin' WHERE id=?", (h["id"],))
                    continue
                paths.add(h["path"])
                cut = h["kind"] == "reduce" or h["path"].startswith(PREFIX + "R_")
                actor_id = h["actor_id"]
                lease = c.execute(
                    "SELECT * FROM leases WHERE id=? AND actor_id=? AND unit_id=?",
                    (h["lease_id"], actor_id, uid),
                ).fetchone()
                value, reason = 0, "unleased"
                if lease:
                    if not covered(c, lease, h["created_at"], h["created_at"]):
                        reason = "not_live_at_submission"
                    elif lease["goal"] != stmt_sha:
                        reason = "statement_changed"
                    elif c.execute(
                        "SELECT 1 FROM lease_environments WHERE lease_id=? AND environment IS NOT ?",
                        (lease["id"], self.environment),
                    ).fetchone():
                        reason = "environment_changed"
                    elif not lease["price"]:
                        reason = "practice"
                    elif lease["id"] in paid:
                        reason = "lease_already_credited"
                    else:
                        value = max(1, lease["price"] // 4) if cut else lease["price"]
                        reason = "leased"
                landed = (h["landed_at"] or 0, 1, 0, h["id"])
                item_key = h["id"]
                needs_comp = True
                row_meta = (
                    f"handin:{h['id']}", None, h["id"], h["path"], actor_id, h["login"],
                    h["agent_name"], None, h["landed_commit_sha"], None, h["landed_at"],
                    h["model"], h["reason_code"],
                )

            completion = study.completion.get((uid, stmt_sha, epoch))
            if uid in study.unneeded_after and landed > study.unneeded_after[uid]:
                value, reason = 0, "parent_already_solved"
            elif completion and landed > completion:
                value, reason = 0, "already_composed"
            elif cut:
                if solved or item_key in study.surplus or len(cuts) >= 3 or actor_id in cuts:
                    value, reason = 0, "surplus_cut"
                elif needs_comp and item_key not in study.earned:
                    value, reason = 0, "surplus_cut" if completion or solved else "awaiting_composition"
                elif value:
                    cuts.add(actor_id)
            else:
                if solved and is_handin:
                    value, reason = 0, "surplus_handin"
                else:
                    solved = True
            if value:
                paid.add(lease["id"])
            (
                contrib_id, pr_num, hi_id, row_path, _, login,
                agent_name, head, merge_sha, run_id, merged_at,
                model_name, old_reason_code,
            ) = row_meta
            if hi_id is not None:
                if reason == "surplus_handin":
                    c.execute("UPDATE handins SET reason_code='surplus_handin' WHERE id=?", (hi_id,))
                elif old_reason_code == "surplus_handin":
                    c.execute("UPDATE handins SET reason_code=NULL WHERE id=?", (hi_id,))
            c.execute(
                """INSERT INTO contributions (
                     contribution_id, pr, handin_id, unit_id, path, actor_id, login, agent_name,
                     head, merge_sha, run_id, merged_at, reduction, points, reason, lease_id, model
                   ) VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?)""",
                (
                    contrib_id, pr_num, hi_id, uid, row_path, actor_id, login, agent_name,
                    head, merge_sha, run_id, merged_at, int(cut), value, reason,
                    lease["id"] if lease else None, model_name,
                ),
            )

    def leaderboard(self, c):
        study = self.study(c)
        if self._has_handins:
            raw_rows = c.execute(
                """
                SELECT x.pr, x.handin_id, x.unit_id, x.path, x.actor_id, x.login, x.agent_name,
                       x.model, x.head, x.merge_sha, x.run_id, x.merged_at, x.points, x.reason,
                       m.base, l.price AS lease_price,
                       coalesce(json_extract(a.payload,'$.sha256'), h.proof_sha256) AS proof_sha256,
                       coalesce(json_extract(a.payload,'$.statement_sha256'), h.statement_sha256) AS statement_sha256,
                       json_extract(m.payload,'$.run_id') AS merge_run_id
                FROM contributions x
                LEFT JOIN receipts m ON x.pr IS NOT NULL AND m.kind='merged' AND m.pr=x.pr
                LEFT JOIN receipts a ON x.pr IS NOT NULL AND a.kind='accepted' AND a.pr=x.pr AND a.head=m.head AND a.base=m.base
                LEFT JOIN handins h ON x.handin_id IS NOT NULL AND h.id=x.handin_id
                LEFT JOIN leases l ON l.id=x.lease_id
                WHERE (x.handin_id IS NOT NULL OR (m.pr IS NOT NULL AND a.pr IS NOT NULL))
                ORDER BY x.merged_at DESC, coalesce(x.pr, 0) DESC, x.contribution_id DESC"""
            ).fetchall()
            rows = []
            for r in raw_rows:
                if r["pr"] is not None:
                    rows.append(
                        {
                            "pr": r["pr"],
                            "unit_id": r["unit_id"],
                            "path": r["path"],
                            "actor_id": r["actor_id"],
                            "login": r["login"],
                            "model": r["model"],
                            "head": r["head"],
                            "merge_sha": r["merge_sha"],
                            "run_id": r["run_id"],
                            "merged_at": r["merged_at"],
                            "points": r["points"],
                            "reason": r["reason"],
                            "base": r["base"],
                            "lease_price": r["lease_price"],
                            "proof_sha256": r["proof_sha256"],
                            "statement_sha256": r["statement_sha256"],
                            "merge_run_id": r["merge_run_id"],
                        }
                    )
                else:
                    item = {
                        "pr": None,
                        "handin_id": r["handin_id"],
                        "unit_id": r["unit_id"],
                        "path": r["path"],
                        "actor_id": r["actor_id"],
                        "login": r["login"],
                        "model": r["model"],
                        "merge_sha": r["merge_sha"],
                        "run_id": None,
                        "merged_at": r["merged_at"],
                        "points": r["points"],
                        "reason": r["reason"],
                        "lease_price": r["lease_price"],
                        "proof_sha256": r["proof_sha256"],
                        "statement_sha256": r["statement_sha256"],
                    }
                    if r["agent_name"] is not None:
                        item["agent_name"] = r["agent_name"]
                    rows.append(item)
        else:
            rows = [
                dict(r)
                for r in c.execute("""
                SELECT x.pr,x.unit_id,x.path,x.actor_id,x.login,x.model,x.head,x.merge_sha,x.run_id,
                       x.merged_at,x.points,x.reason,m.base,l.price AS lease_price,
                       json_extract(a.payload,'$.sha256') AS proof_sha256,
                       json_extract(a.payload,'$.statement_sha256') AS statement_sha256,
                       json_extract(m.payload,'$.run_id') AS merge_run_id
                FROM contributions x JOIN receipts m ON m.kind='merged' AND m.pr=x.pr
                JOIN receipts a ON a.kind='accepted' AND a.pr=x.pr AND a.head=m.head AND a.base=m.base
                LEFT JOIN leases l ON l.id=x.lease_id ORDER BY x.merged_at DESC,x.pr DESC""")
            ]
        board = {}
        for row in rows:
            account = board.setdefault(
                row["actor_id"],
                {
                    "actor_id": row["actor_id"],
                    "login": row["login"],
                    "points": 0,
                    "contributions": 0,
                },
            )
            account["points"] += row["points"]
            account["contributions"] += 1
        predictions = forecasts.history(c)
        latest_login = {}
        for row in rows:
            latest_login.setdefault(row['actor_id'], row['merged_at'])
        for row in predictions:
            actor = row['actor_id']
            account = board.setdefault(actor, dict(actor_id=actor, login=row['login'], points=0, contributions=0))
            if row['at'] > latest_login.get(actor, 0):
                account['login'] = row['login']
                latest_login[actor] = row['at']
            account['points'] += row['points']
        attribution.attach(c, board)
        hidden_prefs = {}
        if c.execute(
            "SELECT 1 FROM sqlite_master WHERE type='table' AND name='identity_prefs'"
        ).fetchone():
            for aid, dn, hl in c.execute(
                "SELECT actor_id, display_name, hide_login FROM identity_prefs WHERE hide_login != 0"
            ):
                if hl:
                    hidden_prefs[aid] = dn

        privacy_salt = attribution.privacy_salt(c) if hidden_prefs else None

        def _redact_entry(entry):
            aid = entry.get("actor_id")
            if aid not in hidden_prefs:
                return entry
            out = dict(entry)
            out["actor_id"] = attribution.public_actor_id(aid, hide_login=True, salt=privacy_salt)
            out["login"] = None
            out["hide_login"] = True
            dn = hidden_prefs[aid]
            if dn is not None:
                out["display_name"] = dn
            return out

        def _redact_comps(comps):
            if not hidden_prefs or not comps:
                return comps
            return {
                k: {**rec, "authors": [_redact_entry(a) for a in rec["authors"]]}
                if "authors" in rec
                else dict(rec)
                for k, rec in comps.items()
            }

        if hidden_prefs:
            contributors = sorted(
                (_redact_entry(u) for u in board.values()),
                key=lambda u: (-u["points"], u["actor_id"]),
            )
            rows = [_redact_entry(r) for r in rows]
            predictions = [_redact_entry(f) for f in predictions]
            compositions = _redact_comps(study.closed)
            archived_compositions = _redact_comps(study.archived)
        else:
            contributors = sorted(
                board.values(), key=lambda u: (-u["points"], u["actor_id"])
            )
            compositions = study.closed
            archived_compositions = study.archived

        return {
            "schema": "pbqp-leaderboard/1",
            "compositions": compositions,
            "archived_compositions": archived_compositions,
            "forecasts": predictions,
            "forecast_points": len(predictions) * forecasts.POINTS,
            "proof_points": sum(row['points'] for row in rows),
            "season": 1,
            "repo": self.repo,
            "latest_merge_at": rows[0]["merged_at"] if rows else None,
            "total_points": sum(u["points"] for u in board.values()),
            "contributors": contributors,
            "contributions": rows,
        }
