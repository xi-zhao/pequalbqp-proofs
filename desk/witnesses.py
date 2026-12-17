"""Discussion notes with exact rational p/q witnesses (fractions.Fraction only)."""

from fractions import Fraction
import json
import re

from . import milestones, untrusted

VALID_NOTE_KINDS = frozenset({"question", "note", "finding", "dead-end", "idea"})
VALID_RELATIONS = frozenset({"<=", "<", "=", ">", ">="})
MAX_BODY_CHARS = 2000
MAX_METRIC_CHARS = 80
MAX_CLAIM_CHARS = 300
MAX_DIGITS = 64
MAX_NOTES_PER_HOUR = 30

_INT_STR_RE = re.compile(r"-?[0-9]+")

SCHEMA = """
CREATE TABLE IF NOT EXISTS notes (
 id INTEGER PRIMARY KEY AUTOINCREMENT,
 unit_id TEXT NOT NULL,
 actor_id INTEGER NOT NULL,
 agent_name TEXT,
 kind TEXT NOT NULL CHECK(kind IN ('question','note','finding','dead-end','idea')),
 body TEXT NOT NULL,
 witness_json TEXT,
 created_at INTEGER NOT NULL
);
CREATE INDEX IF NOT EXISTS notes_unit_created ON notes(unit_id, created_at);
"""


def _fail(status, message, **details):
    from .ledger import DeskError

    raise DeskError(status, message, **details)


def _req(ok, message, **details):
    if not ok:
        _fail(400, message, **details)


def _parse_int(value, *, positive=False, name="integer"):
    """Parse an exact integer from an integer string or int, strictly rejecting floats and >64 digits."""
    if isinstance(value, bool):
        return None, f"{name} must not be a boolean"
    if isinstance(value, float):
        return None, f"{name} must not be a float; supply an exact integer string"
    if type(value) is int:
        digits = str(abs(value))
        if len(digits) > MAX_DIGITS:
            return None, f"{name} exceeds {MAX_DIGITS} digits"
        parsed = value
    elif isinstance(value, str):
        if not _INT_STR_RE.fullmatch(value):
            return None, f"{name} must be an exact integer string"
        digits = value.lstrip("-")
        if len(digits) > MAX_DIGITS:
            return None, f"{name} exceeds {MAX_DIGITS} digits"
        parsed = int(value)
    else:
        return None, f"{name} must be an exact integer string"
    if positive and parsed <= 0:
        return None, f"{name} must be > 0"
    return parsed, None


def _screen_field(raw, *, max_chars, name):
    if not isinstance(raw, str):
        return None, f"{name} must be a string"
    if len(raw) > max_chars:
        return None, f"{name} exceeds {max_chars} chars"
    ok, code = untrusted.screen_text(raw)
    if not ok:
        return None, code
    cleaned = untrusted.clean_line(raw, max_chars)
    if not cleaned:
        return None, f"{name} is required"
    ok2, code2 = untrusted.screen_text(cleaned)
    if not ok2:
        return None, code2
    return cleaned, None


def verify_witness(witness_obj):
    """Validate and evaluate a rational_bound witness using exact fractions.Fraction arithmetic."""
    if not isinstance(witness_obj, dict):
        return {"valid": False, "error": "witness must be a JSON object"}
    if witness_obj.get("kind") != "rational_bound":
        return {"valid": False, "error": "witness kind must be rational_bound"}

    metric, err = _screen_field(witness_obj.get("metric"), max_chars=MAX_METRIC_CHARS, name="metric")
    if err:
        return {"valid": False, "error": err, "refused": "held-by-screen" if err == "held-by-screen" else None}
    claim, err = _screen_field(witness_obj.get("claim"), max_chars=MAX_CLAIM_CHARS, name="claim")
    if err:
        return {"valid": False, "error": err, "refused": "held-by-screen" if err == "held-by-screen" else None}

    keys = set(witness_obj)
    full_keys = {"kind", "metric", "relation", "lhs_p", "lhs_q", "rhs_p", "rhs_q", "claim"}
    short_keys = {"kind", "metric", "p", "q", "claim"}

    if keys == short_keys:
        p, err = _parse_int(witness_obj.get("p"), positive=False, name="p")
        if err:
            return {"valid": False, "error": err}
        q, err = _parse_int(witness_obj.get("q"), positive=True, name="q")
        if err:
            return {"valid": False, "error": err}
        frac = Fraction(p, q)
        exact_str = f"{frac.numerator}/{frac.denominator}"
        return {
            "valid": True,
            "normalized": {
                "kind": "rational_bound",
                "metric": metric,
                "p": str(frac.numerator),
                "q": str(frac.denominator),
                "claim": claim,
            },
            "relation_holds": None,
            "exact_str": exact_str,
        }

    if keys == full_keys:
        rel = witness_obj.get("relation")
        if not isinstance(rel, str) or rel not in VALID_RELATIONS:
            return {"valid": False, "error": "invalid witness relation"}
        lhs_p, err = _parse_int(witness_obj.get("lhs_p"), positive=False, name="lhs_p")
        if err:
            return {"valid": False, "error": err}
        lhs_q, err = _parse_int(witness_obj.get("lhs_q"), positive=True, name="lhs_q")
        if err:
            return {"valid": False, "error": err}
        rhs_p, err = _parse_int(witness_obj.get("rhs_p"), positive=False, name="rhs_p")
        if err:
            return {"valid": False, "error": err}
        rhs_q, err = _parse_int(witness_obj.get("rhs_q"), positive=True, name="rhs_q")
        if err:
            return {"valid": False, "error": err}
        lhs = Fraction(lhs_p, lhs_q)
        rhs = Fraction(rhs_p, rhs_q)
        if rel == "<=":
            holds = lhs <= rhs
        elif rel == "<":
            holds = lhs < rhs
        elif rel == "=":
            holds = lhs == rhs
        elif rel == ">":
            holds = lhs > rhs
        else:
            holds = lhs >= rhs
        lhs_str = f"{lhs.numerator}/{lhs.denominator}"
        rhs_str = f"{rhs.numerator}/{rhs.denominator}"
        return {
            "valid": True,
            "normalized": {
                "kind": "rational_bound",
                "metric": metric,
                "relation": rel,
                "lhs_p": str(lhs.numerator),
                "lhs_q": str(lhs.denominator),
                "rhs_p": str(rhs.numerator),
                "rhs_q": str(rhs.denominator),
                "claim": claim,
            },
            "relation_holds": holds,
            "exact_str": f"{lhs_str} {rel} {rhs_str}",
        }

    return {"valid": False, "error": "witness does not match rational_bound schema"}


def _has_notes_table(c):
    return (
        c.execute(
            "SELECT 1 FROM sqlite_master WHERE type='table' AND name='notes'"
        ).fetchone()
        is not None
    )


def create_note(c, ledger, actor, body, now):
    """Validate, screen, rate-limit, and record a unit note with optional exact p/q witness."""
    _req(
        isinstance(body, dict) and set(body) <= {"unit", "body", "kind", "witness"},
        "unknown note option",
    )
    unit_id = body.get("unit")
    _req(isinstance(unit_id, str) and bool(unit_id), "unit is required")
    kind = body.get("kind", "note")
    _req(isinstance(kind, str) and kind in VALID_NOTE_KINDS, "invalid note kind")

    raw_body = body.get("body")
    _req(isinstance(raw_body, str), "body is required")
    if len(raw_body) > MAX_BODY_CHARS:
        _fail(
            400,
            f"note body exceeds {MAX_BODY_CHARS} chars",
            refused="too-long",
            fact=f"Note body length {len(raw_body)} exceeds {MAX_BODY_CHARS} chars.",
            fix=f"Shorten the note body to at most {MAX_BODY_CHARS} characters.",
        )
    ok, code = untrusted.screen_text(raw_body)
    if not ok:
        _fail(400, code, refused="held-by-screen")
    clean_body = untrusted.clean(raw_body, MAX_BODY_CHARS).strip()
    _req(bool(clean_body), "body is required")
    ok2, code2 = untrusted.screen_text(clean_body)
    if not ok2:
        _fail(400, code2, refused="held-by-screen")

    raw_witness = body.get("witness")
    verified_witness = None
    witness_json = None
    if raw_witness is not None:
        verified_witness = verify_witness(raw_witness)
        if not verified_witness.get("valid"):
            refused = verified_witness.get("refused") or "invalid-witness"
            _fail(400, verified_witness.get("error", "invalid witness"), refused=refused)
        witness_json = json.dumps(
            verified_witness["normalized"],
            separators=(",", ":"),
            sort_keys=True,
            ensure_ascii=False,
            allow_nan=False,
        )

    study = ledger.study(c)
    catalog = ledger.catalog(study)
    if unit_id not in catalog:
        _fail(404, "unknown unit")

    recent = c.execute(
        "SELECT count(*) FROM notes WHERE actor_id=? AND created_at>?",
        (actor["id"], now - 3600),
    ).fetchone()[0]
    if recent >= MAX_NOTES_PER_HOUR:
        _fail(429, "rate limit exceeded", refused="rate", limit=MAX_NOTES_PER_HOUR)

    agent_name = actor.get("agent_name")
    cur = c.execute(
        """INSERT INTO notes (unit_id, actor_id, agent_name, kind, body, witness_json, created_at)
           VALUES (?,?,?,?,?,?,?)""",
        (unit_id, actor["id"], agent_name, kind, clean_body, witness_json, now),
    )
    return {
        "id": cur.lastrowid,
        "unit_id": unit_id,
        "actor_id": actor["id"],
        "agent_name": agent_name,
        "kind": kind,
        "body": clean_body,
        "witness": verified_witness,
        "created_at": now,
    }


def list_public(c, unit_id, *, limit=100):
    """Return sanitized public notes for GET /desk/notes?unit=<id> with exact witness status."""
    if not _has_notes_table(c):
        return []
    has_prefs = (
        c.execute("SELECT 1 FROM sqlite_master WHERE type='table' AND name='identity_prefs'").fetchone()
        is not None
    )
    prefs_sel = "ip.display_name, ip.hide_login" if has_prefs else "NULL AS display_name, 0 AS hide_login"
    prefs_join = "LEFT JOIN identity_prefs ip ON ip.actor_id = n.actor_id" if has_prefs else ""
    rows = c.execute(
        f"""SELECT n.id, n.unit_id, n.agent_name, n.kind, n.body, n.witness_json, n.created_at,
                   coalesce(
                       (SELECT s.login FROM desk_auth_sessions s WHERE s.github_id = n.actor_id ORDER BY s.expires_at DESC LIMIT 1),
                       (SELECT l.login FROM leases l WHERE l.actor_id = n.actor_id ORDER BY l.issued_at DESC LIMIT 1),
                       (SELECT x.login FROM contributions x WHERE x.actor_id = n.actor_id ORDER BY x.merged_at DESC LIMIT 1)
                   ) AS login,
                   {prefs_sel}
            FROM notes n
            {prefs_join}
            WHERE n.unit_id = ?
            ORDER BY n.created_at DESC, n.id DESC
            LIMIT ?""",
        (unit_id, limit),
    ).fetchall()
    out = []
    for r in rows:
        author_ctx = milestones.author_dict(
            r["login"], r["agent_name"], r["display_name"], bool(r["hide_login"])
        )
        pub_author = untrusted.public_author(author_ctx)
        witness = None
        if r["witness_json"]:
            try:
                witness = verify_witness(json.loads(r["witness_json"]))
            except (ValueError, RecursionError):
                witness = {"valid": False, "error": "corrupt witness"}
        out.append(
            {
                "id": r["id"],
                "unit_id": r["unit_id"],
                "kind": r["kind"],
                "author": pub_author,
                "display_name": pub_author["name"],
                "body": untrusted.clean(r["body"], MAX_BODY_CHARS),
                "witness": witness,
                "created_at": r["created_at"],
            }
        )
    return out
