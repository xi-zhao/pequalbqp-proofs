"""Rate-limited, secret-screened CLI papercut submissions."""

import re
import secrets

from . import untrusted

MAX_PAPERCUTS_PER_HOUR = 10
_CLI_VERSION_RE = re.compile(r"[A-Za-z0-9._-]{1,40}")
_VERB_RE = re.compile(r"[A-Za-z0-9._:-]{1,40}")

SCHEMA = """
CREATE TABLE IF NOT EXISTS papercuts (
 id TEXT PRIMARY KEY,
 actor_id INTEGER NOT NULL,
 login TEXT NOT NULL,
 agent_name TEXT,
 cli_version TEXT NOT NULL,
 verb TEXT NOT NULL,
 summary TEXT NOT NULL,
 detail TEXT,
 created_at INTEGER NOT NULL
);
CREATE INDEX IF NOT EXISTS papercuts_actor_at ON papercuts(actor_id, created_at DESC);
"""


def _fail(status, message, **details):
    from .ledger import DeskError

    raise DeskError(status, message, **details)


def _req(ok, message):
    if not ok:
        _fail(400, message)


def create_papercut(c, actor, body, now):
    """Validate, screen for leaked secrets/paths, rate-limit, and record a CLI papercut."""
    _req(
        isinstance(body, dict) and set(body) <= {"cli_version", "verb", "summary", "detail"},
        "unknown papercut option",
    )
    cli_version = body.get("cli_version")
    _req(isinstance(cli_version, str) and bool(_CLI_VERSION_RE.fullmatch(cli_version)), "invalid cli_version")
    verb = body.get("verb")
    _req(isinstance(verb, str) and bool(_VERB_RE.fullmatch(verb)), "invalid verb")
    raw_summary = body.get("summary")
    _req(isinstance(raw_summary, str), "summary is required")
    summary = untrusted.clean_line(raw_summary, 200)
    _req(bool(summary), "summary is required")

    raw_detail = body.get("detail")
    detail = None
    if raw_detail is not None:
        _req(isinstance(raw_detail, str), "detail must be text")
        detail = untrusted.clean(raw_detail, 2000).strip() or None

    candidates = [cli_version, verb, raw_summary, summary]
    if raw_detail is not None:
        candidates.append(raw_detail)
    if detail is not None:
        candidates.append(detail)
    for candidate in candidates:
        ok, code = untrusted.screen_text(candidate)
        if not ok:
            _fail(400, code)

    recent = c.execute(
        "SELECT count(*) FROM papercuts WHERE actor_id=? AND created_at>?",
        (actor["id"], now - 3600),
    ).fetchone()[0]
    if recent >= MAX_PAPERCUTS_PER_HOUR:
        _fail(429, "papercut rate limit exceeded", limit=MAX_PAPERCUTS_PER_HOUR)

    pid = "pc_" + secrets.token_hex(8)
    agent_name = actor.get("agent_name")
    c.execute(
        """INSERT INTO papercuts(id, actor_id, login, agent_name, cli_version, verb, summary, detail, created_at)
           VALUES(?,?,?,?,?,?,?,?,?)""",
        (pid, actor["id"], actor["login"], agent_name, cli_version, verb, summary, detail, now),
    )
    return {
        "id": pid,
        "actor_id": actor["id"],
        "agent_name": agent_name,
        "cli_version": cli_version,
        "verb": verb,
        "summary": summary,
        "detail": detail,
        "created_at": now,
    }
