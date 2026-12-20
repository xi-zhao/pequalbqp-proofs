"""Opt-in attribution and pseudonym preferences by authenticated GitHub ID."""

import hashlib
import hmac
import os
import re
import secrets
import time

SCHEMA = """CREATE TABLE IF NOT EXISTS public_attribution (
 actor_id INTEGER NOT NULL, service TEXT NOT NULL CHECK(service IN ('x','linkedin')),
 slug TEXT NOT NULL, PRIMARY KEY(actor_id,service)
);
CREATE TABLE IF NOT EXISTS identity_prefs (
 actor_id INTEGER PRIMARY KEY,
 display_name TEXT,
 hide_login INTEGER NOT NULL DEFAULT 0,
 updated_at INTEGER NOT NULL
);
CREATE TABLE IF NOT EXISTS desk_meta (
 key TEXT PRIMARY KEY,
 value TEXT NOT NULL
);"""
_EPHEMERAL_PRIVACY_SALT = secrets.token_bytes(32)
BASE = {"x": "https://x.com/", "linkedin": "https://www.linkedin.com/in/"}
SLUG = {
    "x": r"[a-zA-Z0-9_]{1,15}",
    "linkedin": r"[a-zA-Z0-9][a-zA-Z0-9-]{1,98}[a-zA-Z0-9]",
}
DISPLAY_NAME_RE = re.compile(r"[A-Za-z0-9][A-Za-z0-9._-]{1,31}")


class DisplayNameConflictError(ValueError):
    """Raised when a display_name matches another actor's login or existing display_name."""


def _table_exists(conn, name):
    return (
        conn.execute(
            "SELECT 1 FROM sqlite_master WHERE type='table' AND name=?",
            (name,),
        ).fetchone()
        is not None
    )


def _check_display_name_unique(conn, actor_id, candidate):
    """Reject display_name matching another actor's login or display_name (case-insensitive, stripped)."""
    norm = candidate.strip().lower()
    if _table_exists(conn, "identity_prefs"):
        conflict = conn.execute(
            "SELECT 1 FROM identity_prefs "
            "WHERE actor_id <> ? AND display_name IS NOT NULL AND lower(trim(display_name)) = ? LIMIT 1",
            (actor_id, norm),
        ).fetchone()
        if conflict is not None:
            raise DisplayNameConflictError("display_name is already in use by another contributor")

    login_sources = (
        ("desk_auth_sessions", "github_id"),
        ("leases", "actor_id"),
        ("contributions", "actor_id"),
        ("forecasts", "actor_id"),
        ("handins", "actor_id"),
        ("papercuts", "actor_id"),
    )
    for table, id_col in login_sources:
        if _table_exists(conn, table):
            hit = conn.execute(
                f"SELECT 1 FROM {table} WHERE {id_col} <> ? AND lower(trim(login)) = ? LIMIT 1",
                (actor_id, norm),
            ).fetchone()
            if hit is not None:
                raise DisplayNameConflictError("display_name cannot match another contributor's GitHub login")

    if _table_exists(conn, "receipts"):
        hit = conn.execute(
            "SELECT 1 FROM receipts "
            "WHERE json_extract(payload, '$.actor_id') IS NOT NULL "
            "AND CAST(json_extract(payload, '$.actor_id') AS INTEGER) <> ? "
            "AND lower(trim(coalesce(json_extract(payload, '$.login'), ''))) = ? LIMIT 1",
            (actor_id, norm),
        ).fetchone()
        if hit is not None:
            raise DisplayNameConflictError("display_name cannot match another contributor's GitHub login")
X_ROUTES = {
    "about",
    "account",
    "compose",
    "download",
    "explore",
    "following",
    "hashtag",
    "home",
    "i",
    "intent",
    "jobs",
    "login",
    "logout",
    "messages",
    "notifications",
    "privacy",
    "search",
    "settings",
    "share",
    "signup",
    "tos",
}


def _ensure_prefs(conn):
    conn.execute(
        """CREATE TABLE IF NOT EXISTS identity_prefs (
            actor_id INTEGER PRIMARY KEY,
            display_name TEXT,
            hide_login INTEGER NOT NULL DEFAULT 0,
            updated_at INTEGER NOT NULL
        )"""
    )


def ensure_privacy_salt(conn):
    """Ensure a persistent 256-bit random salt exists in SQLite for hide_login actor_id pseudonymization."""
    conn.execute(
        """CREATE TABLE IF NOT EXISTS desk_meta (
            key TEXT PRIMARY KEY,
            value TEXT NOT NULL
        )"""
    )
    conn.execute(
        "INSERT OR IGNORE INTO desk_meta(key, value) VALUES ('privacy_salt', ?)",
        (secrets.token_hex(32),),
    )
    row = conn.execute("SELECT value FROM desk_meta WHERE key='privacy_salt'").fetchone()
    return bytes.fromhex(row[0]) if row and row[0] else _EPHEMERAL_PRIVACY_SALT


def privacy_salt(conn=None):
    """Return the 256-bit HMAC key used to pseudonymize actor_id for hide_login accounts."""
    if conn is not None and _table_exists(conn, "desk_meta"):
        row = conn.execute("SELECT value FROM desk_meta WHERE key='privacy_salt'").fetchone()
        if row and isinstance(row[0], str) and len(row[0]) >= 32:
            try:
                return bytes.fromhex(row[0])
            except ValueError:
                return hashlib.sha256(row[0].encode("utf-8")).digest()
    env_secret = os.environ.get("PBQP_PRIVACY_SALT") or os.environ.get("PBQP_DESK_RECEIPT_KEY")
    if env_secret:
        return hashlib.sha256(b"pbqp-privacy-salt/v1:" + env_secret.encode("utf-8")).digest()
    return _EPHEMERAL_PRIVACY_SALT


def public_actor_id(actor_id, *, hide_login, conn=None, salt=None):
    """Return a stable keyed negative 52-bit integer when hide_login is enabled.

    - Disjoint from real GitHub numeric user IDs (always > 0).
    - Valid strict int and exact within JS Number.MIN_SAFE_INTEGER (-(2^53 - 1)).
    - Idempotent: an already-pseudonymized negative ID is returned unchanged.
    """
    if actor_id is None or not hide_login or actor_id < 0:
        return actor_id
    key = salt if salt is not None else privacy_salt(conn)
    digest = hmac.new(
        key,
        f"pbqp-hidden-actor/v1:{int(actor_id)}".encode("utf-8"),
        hashlib.sha256,
    ).digest()
    return -(1 + (int.from_bytes(digest[:7], "big") & ((1 << 52) - 1)))


def hidden_actor_id_map(conn, *, salt=None):
    """Internal server-side mapping {public_actor_id: raw_actor_id} for hide_login accounts."""
    if conn is None or not _table_exists(conn, "identity_prefs"):
        return {}
    key = salt if salt is not None else privacy_salt(conn)
    out = {}
    for (raw_aid,) in conn.execute("SELECT actor_id FROM identity_prefs WHERE hide_login != 0"):
        pub_aid = public_actor_id(raw_aid, hide_login=True, salt=key)
        out[pub_aid] = int(raw_aid)
    return out


def slug(service, value):
    if not isinstance(value, str):
        raise ValueError("expected a profile handle or HTTPS profile URL")
    if value.startswith(BASE[service]):
        value = value.removeprefix(BASE[service]).removesuffix("/")
    elif service == "x":
        value = value.removeprefix("@")
    if not re.fullmatch(SLUG[service], value) or (
        service == "x" and value.lower() in X_ROUTES
    ):
        raise ValueError("invalid profile handle or URL for " + service)
    return value.lower()


def display_name(value):
    if value is None:
        return None
    if not isinstance(value, str):
        raise ValueError("invalid display_name: expected 2-32 chars matching ^[A-Za-z0-9][A-Za-z0-9._-]{1,31}$ or null")
    cleaned = value.strip()
    if not DISPLAY_NAME_RE.fullmatch(cleaned):
        raise ValueError("invalid display_name: expected 2-32 chars matching ^[A-Za-z0-9][A-Za-z0-9._-]{1,31}$ or null")
    return cleaned


def profile_of(conn, actor_id):
    links = {
        k: BASE[k] + v
        for k, v in conn.execute(
            "SELECT service,slug FROM public_attribution WHERE actor_id=? ORDER BY service",
            (actor_id,),
        )
    }
    row = None
    if _table_exists(conn, "identity_prefs"):
        row = conn.execute(
            "SELECT display_name, hide_login FROM identity_prefs WHERE actor_id=?",
            (actor_id,),
        ).fetchone()
    return {
        "links": links,
        "display_name": row[0] if row else None,
        "hide_login": bool(row[1]) if row else False,
    }


def update(conn, actor_id, fields, *, now=None):
    allowed = BASE.keys() | {"display_name", "hide_login"}
    if not fields or not fields.keys() <= allowed:
        raise ValueError("supply x, linkedin, display_name, or hide_login; use null to clear")
    values = {k: None if fields[k] is None else slug(k, fields[k]) for k in fields.keys() & BASE.keys()}
    has_dn = "display_name" in fields
    has_hl = "hide_login" in fields
    new_dn = display_name(fields["display_name"]) if has_dn else None
    if has_hl and type(fields["hide_login"]) is not bool:
        raise ValueError("hide_login must be a boolean")
    if has_dn and new_dn is not None:
        _check_display_name_unique(conn, actor_id, new_dn)

    for service, value in values.items():
        if value is None:
            conn.execute(
                "DELETE FROM public_attribution WHERE actor_id=? AND service=?",
                (actor_id, service),
            )
        else:
            conn.execute(
                "INSERT INTO public_attribution VALUES(?,?,?) ON CONFLICT(actor_id,service) "
                "DO UPDATE SET slug=excluded.slug",
                (actor_id, service, value),
            )

    if has_dn or has_hl:
        _ensure_prefs(conn)
        cur = conn.execute(
            "SELECT display_name, hide_login FROM identity_prefs WHERE actor_id=?",
            (actor_id,),
        ).fetchone()
        dn = new_dn if has_dn else (cur[0] if cur else None)
        hl = int(fields["hide_login"]) if has_hl else (cur[1] if cur else 0)
        ts = int(time.time()) if now is None else int(now)
        conn.execute(
            """INSERT INTO identity_prefs(actor_id, display_name, hide_login, updated_at)
               VALUES(?,?,?,?)
               ON CONFLICT(actor_id) DO UPDATE SET
                 display_name=excluded.display_name,
                 hide_login=excluded.hide_login,
                 updated_at=excluded.updated_at""",
            (actor_id, dn, hl, ts),
        )
    return profile_of(conn, actor_id)


def attach(conn, contributors):
    # Settings alone, a session, a lease or a pending PR must never create a public identity.
    for (
        actor,
        service,
        value,
    ) in conn.execute("""SELECT actor_id,service,slug FROM public_attribution
            WHERE actor_id IN (SELECT actor_id FROM contributions UNION SELECT actor_id FROM forecasts)
            ORDER BY actor_id,service"""):
        if actor in contributors:
            contributors[actor].setdefault("links", {})[service] = BASE[service] + slug(
                service, value
            )
    if conn.execute(
        "SELECT 1 FROM sqlite_master WHERE type='table' AND name='identity_prefs'"
    ).fetchone():
        for actor, dn, hl in conn.execute("""SELECT actor_id, display_name, hide_login FROM identity_prefs
                WHERE actor_id IN (SELECT actor_id FROM contributions UNION SELECT actor_id FROM forecasts)
                ORDER BY actor_id"""):
            if actor in contributors:
                if dn is not None:
                    contributors[actor]["display_name"] = dn
                if hl:
                    contributors[actor]["hide_login"] = True
