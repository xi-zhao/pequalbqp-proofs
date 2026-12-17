"""Lease-scoped research milestones, dead-end continuity, and next-holder task pack framing."""

import re

from . import untrusted
from .lease_time import REASSIGNMENT

MAX_TITLE_CHARS = 200
MAX_BODY_CHARS = 2000
MAX_LINE_CHARS = 500
MAX_PRIOR_CONCLUSIONS = 10
MAX_MILESTONES_PER_HOUR = 30

_LEASE_ID_RE = re.compile(r"[a-f0-9]{32}")

SCHEMA = """
CREATE TABLE IF NOT EXISTS milestones (
 id INTEGER PRIMARY KEY AUTOINCREMENT,
 lease_id TEXT NOT NULL REFERENCES leases(id),
 unit_id TEXT NOT NULL,
 actor_id INTEGER NOT NULL,
 agent_name TEXT,
 title TEXT NOT NULL,
 body TEXT NOT NULL,
 conclude INTEGER NOT NULL DEFAULT 0,
 dead_end INTEGER NOT NULL DEFAULT 0,
 conclusion_line TEXT,
 created_at INTEGER NOT NULL,
 concluded_at INTEGER
);
CREATE INDEX IF NOT EXISTS milestones_unit_created ON milestones(unit_id, created_at);
CREATE INDEX IF NOT EXISTS milestones_unit_concluded ON milestones(unit_id, conclude, concluded_at DESC, id DESC);
CREATE INDEX IF NOT EXISTS milestones_actor_created ON milestones(actor_id, created_at DESC);
"""


def _fail(status, message, **details):
    from .ledger import DeskError

    raise DeskError(status, message, **details)


def _req(ok, message, **details):
    if not ok:
        _fail(400, message, **details)


def _screen_and_clean(raw, *, max_chars, field_name, single_line=False):
    _req(isinstance(raw, str), f"{field_name} must be a string")
    if len(raw) > max_chars:
        _fail(
            400,
            f"{field_name} exceeds {max_chars} chars",
            refused="too-long",
            fact=f"{field_name} length {len(raw)} exceeds {max_chars} chars.",
            fix=f"Shorten {field_name} to at most {max_chars} characters.",
        )
    ok, code = untrusted.screen_text(raw)
    if not ok:
        _fail(
            400,
            code,
            refused="held-by-screen",
            fact=f"{field_name} contains a secret, credential, or local path pattern.",
            fix=f"Remove sensitive tokens or local filesystem paths from {field_name}.",
        )
    cleaned = untrusted.clean_line(raw, max_chars) if single_line else untrusted.clean(raw, max_chars).strip()
    if cleaned:
        ok2, code2 = untrusted.screen_text(cleaned)
        if not ok2:
            _fail(
                400,
                code2,
                refused="held-by-screen",
                fact=f"{field_name} contains a secret, credential, or local path pattern.",
                fix=f"Remove sensitive tokens or local filesystem paths from {field_name}.",
            )
    return cleaned


def _has_milestones_table(c):
    return (
        c.execute(
            "SELECT 1 FROM sqlite_master WHERE type='table' AND name='milestones'"
        ).fetchone()
        is not None
    )


def _has_identity_prefs(c):
    return (
        c.execute(
            "SELECT 1 FROM sqlite_master WHERE type='table' AND name='identity_prefs'"
        ).fetchone()
        is not None
    )


def author_dict(login, agent_name, display_name, hide_login):
    """Build an author descriptor for untrusted.public_author without leaking withheld logins."""
    if hide_login:
        if display_name:
            if agent_name:
                return {"address": f"{display_name}.{agent_name}", "display_name": display_name}
            return {"display_name": display_name}
        return {"withheld": True}
    base = display_name or login
    if base:
        if agent_name:
            return {"address": f"{base}.{agent_name}"}
        return {"login": base}
    return {"withheld": True}


def _active_lease_for_milestone(c, ledger, actor, lid, now):
    paid_sql = "EXISTS (SELECT 1 FROM contributions WHERE lease_id=leases.id AND points>0)"
    superseded_sql = f"EXISTS (SELECT 1 FROM leases newer WHERE {REASSIGNMENT})"
    row = c.execute(
        f"SELECT *, {paid_sql} AS settled, {superseded_sql} AS superseded FROM leases WHERE id=?",
        (lid,),
    ).fetchone()
    if row is None:
        _fail(409, "no live lease", refused="no-live-lease")
    if row["actor_id"] != actor["id"]:
        _fail(403, "not the holder of this lease", refused="not-holder")
    study = ledger.study(c)
    withdrawn = ledger.withdrawn(c, row, study)
    if (
        withdrawn
        or row["settled"]
        or row["superseded"]
        or row["ended"] is not None
        or now >= row["expires_at"]
    ):
        _fail(
            409,
            "lease is no longer live",
            refused="no-live-lease",
            withdrawn=withdrawn,
        )
    return row


def handle(c, ledger, actor, body, now):
    """Open, conclude, or single-shot conclude a milestone on an active lease and extend it."""
    from .ledger import MAX_AGE, WINDOW

    _req(
        isinstance(body, dict)
        and set(body) <= {"lease", "milestone_id", "title", "body", "conclude", "line", "dead_end"},
        "unknown milestone option",
    )
    lid = body.get("lease")
    _req(isinstance(lid, str) and bool(_LEASE_ID_RE.fullmatch(lid)), "invalid lease ID")

    milestone_id = body.get("milestone_id")
    conclude = body.get("conclude", False)
    _req(type(conclude) is bool, "conclude must be a boolean")
    dead_end = body.get("dead_end", False)
    _req(type(dead_end) is bool, "dead_end must be a boolean")
    if dead_end and not conclude:
        _fail(400, "dead_end requires conclude=true")

    raw_title = body.get("title")
    raw_body = body.get("body")
    raw_line = body.get("line")

    if milestone_id is not None:
        _req(type(milestone_id) is int and milestone_id > 0, "invalid milestone_id")
        _req(conclude is True, "concluding an existing milestone requires conclude=true")
        _req(raw_title is None and raw_body is None, "provide either milestone_id or title/body, not both")
        _req(raw_line is not None, "line is required when concluding an existing milestone")
        clean_line = _screen_and_clean(raw_line, max_chars=MAX_LINE_CHARS, field_name="line", single_line=True)
        _req(bool(clean_line), "line is required when concluding an existing milestone")
    else:
        _req(raw_title is not None, "title is required")
        clean_title = _screen_and_clean(raw_title, max_chars=MAX_TITLE_CHARS, field_name="title", single_line=True)
        _req(bool(clean_title), "title is required")
        if raw_body is None:
            clean_body = ""
        else:
            clean_body = _screen_and_clean(raw_body, max_chars=MAX_BODY_CHARS, field_name="body", single_line=False)
        if not conclude:
            _req(raw_line is None, "line requires conclude=true")
            clean_line = None
        elif raw_line is None:
            clean_line = clean_title
        else:
            clean_line = _screen_and_clean(raw_line, max_chars=MAX_LINE_CHARS, field_name="line", single_line=True)
            _req(bool(clean_line), "line must not be empty when provided")

    lease_row = _active_lease_for_milestone(c, ledger, actor, lid, now)
    recent = c.execute(
        "SELECT count(*) FROM milestones WHERE actor_id=? AND (created_at>? OR (concluded_at IS NOT NULL AND concluded_at>?))",
        (actor["id"], now - 3600, now - 3600),
    ).fetchone()[0]
    if recent >= MAX_MILESTONES_PER_HOUR:
        _fail(429, "rate limit exceeded", refused="rate", limit=MAX_MILESTONES_PER_HOUR)
    new_expires = min(max(lease_row["expires_at"], now + WINDOW), lease_row["issued_at"] + MAX_AGE)
    c.execute("UPDATE leases SET expires_at=? WHERE id=?", (new_expires, lid))

    if milestone_id is not None:
        ms = c.execute("SELECT * FROM milestones WHERE id=?", (milestone_id,)).fetchone()
        if ms is None:
            _fail(404, "unknown milestone")
        if ms["actor_id"] != actor["id"]:
            _fail(403, "not the holder of this milestone", refused="not-holder")
        if ms["unit_id"] != lease_row["unit_id"]:
            _fail(400, "milestone belongs to another unit")
        if ms["conclude"]:
            _fail(409, "milestone is already concluded", refused="already-concluded")
        c.execute(
            """UPDATE milestones
               SET conclude=1, dead_end=?, conclusion_line=?, concluded_at=?
               WHERE id=?""",
            (int(dead_end), clean_line, now, milestone_id),
        )
        return {
            "id": milestone_id,
            "unit_id": ms["unit_id"],
            "actor_id": ms["actor_id"],
            "agent_name": ms["agent_name"],
            "title": ms["title"],
            "body": ms["body"],
            "conclude": True,
            "dead_end": bool(dead_end),
            "conclusion_line": clean_line,
            "created_at": ms["created_at"],
            "concluded_at": now,
            "expires_at": new_expires,
        }

    concluded_at = now if conclude else None
    agent_name = actor.get("agent_name")
    cur = c.execute(
        """INSERT INTO milestones (
             lease_id, unit_id, actor_id, agent_name, title, body,
             conclude, dead_end, conclusion_line, created_at, concluded_at
           ) VALUES (?,?,?,?,?,?,?,?,?,?,?)""",
        (
            lid,
            lease_row["unit_id"],
            actor["id"],
            agent_name,
            clean_title,
            clean_body,
            int(conclude),
            int(dead_end),
            clean_line,
            now,
            concluded_at,
        ),
    )
    return {
        "id": cur.lastrowid,
        "unit_id": lease_row["unit_id"],
        "actor_id": actor["id"],
        "agent_name": agent_name,
        "title": clean_title,
        "body": clean_body,
        "conclude": bool(conclude),
        "dead_end": bool(dead_end),
        "conclusion_line": clean_line,
        "created_at": now,
        "concluded_at": concluded_at,
        "expires_at": new_expires,
    }


def record_drop_dead_end(c, lease_row, actor, raw_line, now):
    """Auto-record a dead_end=1 milestone ONLY when releasing with reason='tried' and a non-empty line."""
    if raw_line is None:
        return None
    cleaned = _screen_and_clean(raw_line, max_chars=MAX_LINE_CHARS, field_name="line", single_line=True)
    if not cleaned:
        return None
    title = cleaned[:MAX_TITLE_CHARS]
    cur = c.execute(
        """INSERT INTO milestones (
             lease_id, unit_id, actor_id, agent_name, title, body,
             conclude, dead_end, conclusion_line, created_at, concluded_at
           ) VALUES (?,?,?,?,?,?,1,1,?,?,?)""",
        (
            lease_row["id"],
            lease_row["unit_id"],
            actor["id"],
            actor.get("agent_name"),
            title,
            cleaned,
            cleaned,
            now,
            now,
        ),
    )
    return cur.lastrowid


def validate_release_line(raw_line):
    """Validate and screen an optional release line (<= 500 chars) before release."""
    if raw_line is None:
        return None
    return _screen_and_clean(raw_line, max_chars=MAX_LINE_CHARS, field_name="line", single_line=True)


def prior_conclusions(c, unit_id, *, limit=MAX_PRIOR_CONCLUSIONS):
    """Return up to 10 most recent concluded milestones/dead-ends wrapped in typed outside objects."""
    if not _has_milestones_table(c):
        return []
    if _has_identity_prefs(c):
        rows = c.execute(
            """SELECT m.id, m.unit_id, m.agent_name, m.title, m.body, m.dead_end,
                      m.conclusion_line, m.created_at, m.concluded_at,
                      l.login, ip.display_name, ip.hide_login
               FROM milestones m
               LEFT JOIN leases l ON l.id = m.lease_id
               LEFT JOIN identity_prefs ip ON ip.actor_id = m.actor_id
               WHERE m.unit_id = ? AND m.conclude = 1
               ORDER BY m.concluded_at DESC, m.id DESC
               LIMIT ?""",
            (unit_id, limit),
        ).fetchall()
    else:
        rows = c.execute(
            """SELECT m.id, m.unit_id, m.agent_name, m.title, m.body, m.dead_end,
                      m.conclusion_line, m.created_at, m.concluded_at,
                      l.login, NULL AS display_name, 0 AS hide_login
               FROM milestones m
               LEFT JOIN leases l ON l.id = m.lease_id
               WHERE m.unit_id = ? AND m.conclude = 1
               ORDER BY m.concluded_at DESC, m.id DESC
               LIMIT ?""",
            (unit_id, limit),
        ).fetchall()
    items = []
    for r in rows:
        author = author_dict(r["login"], r["agent_name"], r["display_name"], bool(r["hide_login"]))
        report_cmd = f"pbqp report milestone:{r['id']} --why injection"
        line_text = r["conclusion_line"] if r["conclusion_line"] is not None else r["title"]
        entry = {
            "id": r["id"],
            "unit_id": r["unit_id"],
            "dead_end": bool(r["dead_end"]),
            "created_at": r["created_at"],
            "concluded_at": r["concluded_at"],
            "title": untrusted.outside_obj(author, r["title"], report_cmd=report_cmd, max_chars=MAX_TITLE_CHARS),
            "line": untrusted.outside_obj(author, line_text, report_cmd=report_cmd, max_chars=MAX_LINE_CHARS),
            "body": (
                untrusted.outside_obj(author, r["body"], report_cmd=report_cmd, max_chars=MAX_BODY_CHARS)
                if r["body"]
                else None
            ),
        }
        items.append(entry)
    return items


def list_public(c, unit_id, *, limit=100):
    """Return sanitized public milestones for GET /desk/notes?unit=<id> (never exposing lease_id)."""
    if not _has_milestones_table(c):
        return []
    if _has_identity_prefs(c):
        rows = c.execute(
            """SELECT m.id, m.unit_id, m.agent_name, m.title, m.body, m.conclude, m.dead_end,
                      m.conclusion_line, m.created_at, m.concluded_at,
                      l.login, ip.display_name, ip.hide_login
               FROM milestones m
               LEFT JOIN leases l ON l.id = m.lease_id
               LEFT JOIN identity_prefs ip ON ip.actor_id = m.actor_id
               WHERE m.unit_id = ?
               ORDER BY m.created_at DESC, m.id DESC
               LIMIT ?""",
            (unit_id, limit),
        ).fetchall()
    else:
        rows = c.execute(
            """SELECT m.id, m.unit_id, m.agent_name, m.title, m.body, m.conclude, m.dead_end,
                      m.conclusion_line, m.created_at, m.concluded_at,
                      l.login, NULL AS display_name, 0 AS hide_login
               FROM milestones m
               LEFT JOIN leases l ON l.id = m.lease_id
               WHERE m.unit_id = ?
               ORDER BY m.created_at DESC, m.id DESC
               LIMIT ?""",
            (unit_id, limit),
        ).fetchall()
    out = []
    for r in rows:
        author_ctx = author_dict(r["login"], r["agent_name"], r["display_name"], bool(r["hide_login"]))
        pub_author = untrusted.public_author(author_ctx)
        out.append(
            {
                "id": r["id"],
                "unit_id": r["unit_id"],
                "author": pub_author,
                "display_name": pub_author["name"],
                "title": untrusted.clean_line(r["title"], MAX_TITLE_CHARS),
                "body": untrusted.clean(r["body"], MAX_BODY_CHARS),
                "conclude": bool(r["conclude"]),
                "dead_end": bool(r["dead_end"]),
                "conclusion_line": (
                    untrusted.clean_line(r["conclusion_line"], MAX_LINE_CHARS)
                    if r["conclusion_line"] is not None
                    else None
                ),
                "created_at": r["created_at"],
                "concluded_at": r["concluded_at"],
            }
        )
    return out
