"""Abuse reports and single-use moderation appeals."""

import re
import secrets
import sqlite3

from . import untrusted

TARGET_KINDS = frozenset({"unit", "note", "milestone", "agent", "user"})
REPORT_REASONS = frozenset(
    {
        "injection",
        "scam",
        "impersonation",
        "spam",
        "abuse",
        "fraud",
        "copy",
        "off-topic",
        "bad-pack",
    }
)
REPORT_STATUSES = frozenset({"pending", "upheld", "false"})
MAX_REPORTS_PER_HOUR = 60
_TARGET_ID_RE = re.compile(r"[A-Za-z0-9._:@/-]{1,128}")
_ACTION_ID_RE = re.compile(r"[A-Za-z0-9._:-]{1,64}")

SCHEMA = """
CREATE TABLE IF NOT EXISTS abuse_reports (
 id TEXT PRIMARY KEY,
 reporter_actor_id INTEGER NOT NULL,
 target_kind TEXT NOT NULL CHECK(target_kind IN ('unit','note','milestone','agent','user')),
 target_id TEXT NOT NULL,
 reason TEXT NOT NULL CHECK(reason IN ('injection','scam','impersonation','spam','abuse','fraud','copy','off-topic','bad-pack')),
 detail TEXT,
 status TEXT NOT NULL DEFAULT 'pending' CHECK(status IN ('pending','upheld','false')),
 created_at INTEGER NOT NULL,
 UNIQUE(reporter_actor_id, target_kind, target_id, reason)
);
CREATE INDEX IF NOT EXISTS abuse_reports_reporter ON abuse_reports(reporter_actor_id, created_at DESC);
CREATE TABLE IF NOT EXISTS appeals (
 id TEXT PRIMARY KEY,
 actor_id INTEGER NOT NULL,
 action_id TEXT NOT NULL UNIQUE,
 reason TEXT NOT NULL,
 status TEXT NOT NULL DEFAULT 'pending' CHECK(status IN ('pending','upheld','denied')),
 created_at INTEGER NOT NULL
);
CREATE INDEX IF NOT EXISTS appeals_actor ON appeals(actor_id, created_at DESC);
"""


def _fail(status, message, **details):
    from .ledger import DeskError

    raise DeskError(status, message, **details)


def _req(ok, message):
    if not ok:
        _fail(400, message)


def _report_dict(row, *, duplicate=False):
    return {
        "id": row["id"],
        "target_kind": row["target_kind"],
        "target_id": row["target_id"],
        "reason": row["reason"],
        "detail": row["detail"],
        "status": row["status"],
        "created_at": row["created_at"],
        "duplicate": duplicate,
    }


def create_report(c, actor, body, now):
    """Record or deduplicate an abuse report for (reporter_actor_id, target_kind, target_id, reason)."""
    _req(isinstance(body, dict) and set(body) <= {"target_kind", "target_id", "reason", "detail"}, "unknown report option")
    target_kind = body.get("target_kind")
    _req(isinstance(target_kind, str) and target_kind in TARGET_KINDS, "invalid target_kind")
    reason = body.get("reason")
    if not isinstance(reason, str) or reason not in REPORT_REASONS:
        _fail(400, "unknown-kind")
    target_id = body.get("target_id")
    _req(isinstance(target_id, str) and bool(_TARGET_ID_RE.fullmatch(target_id)), "invalid target_id")
    raw_detail = body.get("detail")
    detail = None
    if raw_detail is not None:
        _req(isinstance(raw_detail, str), "detail must be text")
        detail = untrusted.clean(raw_detail, 1000).strip() or None

    existing = c.execute(
        """SELECT id, target_kind, target_id, reason, detail, status, created_at
           FROM abuse_reports
           WHERE reporter_actor_id=? AND target_kind=? AND target_id=? AND reason=?""",
        (actor["id"], target_kind, target_id, reason),
    ).fetchone()
    if existing is not None:
        return _report_dict(existing, duplicate=True)

    recent = c.execute(
        "SELECT count(*) FROM abuse_reports WHERE reporter_actor_id=? AND created_at>?",
        (actor["id"], now - 3600),
    ).fetchone()[0]
    if recent >= MAX_REPORTS_PER_HOUR:
        _fail(429, "report-rate")

    rid = "r_" + secrets.token_hex(8)
    c.execute(
        """INSERT INTO abuse_reports(id, reporter_actor_id, target_kind, target_id, reason, detail, status, created_at)
           VALUES(?,?,?,?,?,?, 'pending', ?)""",
        (rid, actor["id"], target_kind, target_id, reason, detail, now),
    )
    return {
        "id": rid,
        "target_kind": target_kind,
        "target_id": target_id,
        "reason": reason,
        "detail": detail,
        "status": "pending",
        "created_at": now,
        "duplicate": False,
    }


def list_my_reports(c, actor_id):
    """List reports submitted by actor_id (newest first)."""
    rows = c.execute(
        """SELECT id, target_kind, target_id, reason, detail, status, created_at
           FROM abuse_reports
           WHERE reporter_actor_id=?
           ORDER BY created_at DESC, id DESC""",
        (actor_id,),
    ).fetchall()
    return {
        "reports": [
            {
                "id": r["id"],
                "target_kind": r["target_kind"],
                "target_id": r["target_id"],
                "reason": r["reason"],
                "detail": r["detail"],
                "status": r["status"],
                "created_at": r["created_at"],
            }
            for r in rows
        ]
    }


def create_appeal(c, actor, body, now):
    """Record a single moderation appeal per action_id; reject duplicates with 409 appeal-used."""
    _req(isinstance(body, dict) and set(body) <= {"action_id", "reason"}, "unknown appeal option")
    action_id = body.get("action_id")
    _req(isinstance(action_id, str) and bool(_ACTION_ID_RE.fullmatch(action_id)), "invalid action_id")
    raw_reason = body.get("reason")
    _req(isinstance(raw_reason, str), "appeal reason is required")
    reason = untrusted.clean(raw_reason, 2000).strip()
    _req(bool(reason), "appeal reason is required")

    if c.execute("SELECT 1 FROM appeals WHERE action_id=?", (action_id,)).fetchone() is not None:
        _fail(409, "appeal-used")

    aid = "ap_" + secrets.token_hex(8)
    try:
        c.execute(
            """INSERT INTO appeals(id, actor_id, action_id, reason, status, created_at)
               VALUES(?,?,?,?, 'pending', ?)""",
            (aid, actor["id"], action_id, reason, now),
        )
    except sqlite3.IntegrityError:
        _fail(409, "appeal-used")
    return {
        "id": aid,
        "action_id": action_id,
        "reason": reason,
        "status": "pending",
        "created_at": now,
    }
