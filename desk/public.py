"""Discovery without side effects: these reads never allocate or extend a lease."""

import bisect
from collections import OrderedDict
from contextlib import closing
from datetime import datetime, timezone
import json
import os
from pathlib import Path
from statistics import median
import sys
import threading
from urllib.parse import quote
from xml.sax.saxutils import escape as xml_escape

from . import attribution, cli_dist, content, export_static, extended_views, fairness, fleet, handins, milestones, pages, quantum_claim, site_views, witnesses
from .doctrine_keys import DOCTRINE_KEYS
from .forecasts import POINTS as FORECAST_POINTS
from .ledger import ACTIVE, CURRENT_ENV, PREFIX, DeskError, digest, required
from .pending import WAIT as PENDING_WAIT, wait_until


def _load_verified_doctrine():
    root = Path(__file__).resolve().parents[1]
    if str(root) not in sys.path:
        sys.path.insert(0, str(root))
    try:
        from tools import ed25519_verify
    except ImportError:
        import importlib.util

        spec = importlib.util.spec_from_file_location(
            "ed25519_verify", root / "tools" / "ed25519_verify.py"
        )
        ed25519_verify = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(ed25519_verify)
    raw = Path(__file__).with_name("doctrine.json").read_bytes()
    doc = json.loads(raw.decode("utf-8"))
    ok, reason = ed25519_verify.verify_doctrine_reason(doc, DOCTRINE_KEYS)
    if not ok:
        raise RuntimeError(f"desk/doctrine.json failed Ed25519 verification: {reason}")
    return raw, doc


_DOCTRINE_BYTES, _DOCTRINE_DOC = _load_verified_doctrine()

_SHARD_CACHE_LIMIT = 512
_BUNDLE_CACHE_LIMIT = 8
_LEADERBOARD_CACHE_LIMIT = 8
_SHARD_CACHE_LOCK = threading.Lock()
_SHARD_CACHE: OrderedDict[tuple[str, str], bytes] = OrderedDict()
_BUNDLE_CACHE: OrderedDict[tuple[str, tuple], dict] = OrderedDict()
_LEADERBOARD_CACHE: OrderedDict[tuple[str, tuple], bytes] = OrderedDict()
_BUNDLE_BUILD_LOCKS_GUARD = threading.Lock()
_BUNDLE_BUILD_LOCKS: dict[str, threading.Lock] = {}


def _bundle_lock(namespace: str) -> threading.Lock:
    with _BUNDLE_BUILD_LOCKS_GUARD:
        lock = _BUNDLE_BUILD_LOCKS.get(namespace)
        if lock is None:
            lock = threading.Lock()
            _BUNDLE_BUILD_LOCKS[namespace] = lock
        return lock


def _remember_shards(namespace: str, objects: dict[str, bytes]) -> None:
    with _SHARD_CACHE_LOCK:
        for rel, blob in objects.items():
            key = (namespace, rel)
            _SHARD_CACHE[key] = blob
            _SHARD_CACHE.move_to_end(key)
        while len(_SHARD_CACHE) > _SHARD_CACHE_LIMIT:
            _SHARD_CACHE.popitem(last=False)


def _lookup_cached_shard(namespace: str, rel: str) -> bytes | None:
    with _SHARD_CACHE_LOCK:
        key = (namespace, rel)
        blob = _SHARD_CACHE.get(key)
        if blob is not None:
            _SHARD_CACHE.move_to_end(key)
        return blob


def _bundle_state_version(ledger, c, now, *, fleet_enabled: bool, open_intake: bool) -> tuple:
    """Cheap fingerprint of every public-facing SQLite state mutation or TTL boundary."""
    day_start = int(
        datetime.fromtimestamp(now, timezone.utc)
        .replace(hour=0, minute=0, second=0, microsecond=0)
        .timestamp()
    )
    r_cnt, r_max, r_len, r_prove, r_refute, r_reduce, r_modes_n = c.execute(
        "SELECT count(*), coalesce(max(rowid), 0), coalesce(sum(length(payload)), 0), "
        "coalesce(sum(CASE WHEN json_extract(payload,'$.verdict_mode')='prove' THEN 1 ELSE 0 END), 0), "
        "coalesce(sum(CASE WHEN json_extract(payload,'$.verdict_mode')='refute' THEN 1 ELSE 0 END), 0), "
        "coalesce(sum(CASE WHEN json_extract(payload,'$.verdict_mode')='reduce' THEN 1 ELSE 0 END), 0), "
        "coalesce(sum(CASE WHEN json_extract(payload,'$.verdict_mode') IS NOT NULL THEN 1 ELSE 0 END), 0) "
        "FROM receipts"
    ).fetchone()
    d_cnt, d_max = c.execute("SELECT count(*), coalesce(max(rowid), 0) FROM receipt_disputes").fetchone()
    c_cnt, c_max, c_pts, c_1h, c_24h = c.execute(
        "SELECT count(*), coalesce(max(rowid), 0), coalesce(sum(points), 0), "
        "coalesce(sum(CASE WHEN merged_at > ? THEN 1 ELSE 0 END), 0), "
        "coalesce(sum(CASE WHEN merged_at > ? THEN 1 ELSE 0 END), 0) "
        "FROM contributions",
        (now - 3600, now - 86400),
    ).fetchone()
    comp_cnt, comp_max = c.execute("SELECT count(*), coalesce(max(rowid), 0) FROM compositions").fetchone()
    f_cnt, f_max = c.execute("SELECT count(*), coalesce(max(rowid), 0) FROM forecasts").fetchone()
    a_sig = c.execute(
        "SELECT coalesce(group_concat(actor_id || ':' || service || ':' || slug, ','), '') "
        "FROM (SELECT actor_id, service, slug FROM public_attribution ORDER BY actor_id, service)"
    ).fetchone()[0]
    ip_sig = ""
    if c.execute(
        "SELECT 1 FROM sqlite_master WHERE type='table' AND name='identity_prefs'"
    ).fetchone():
        ip_sig = c.execute(
            "SELECT coalesce(group_concat(actor_id || ':' || coalesce(display_name, '') || ':' || hide_login || ':' || updated_at, ','), '') "
            "FROM (SELECT actor_id, display_name, hide_login, updated_at FROM identity_prefs ORDER BY actor_id)"
        ).fetchone()[0]
    l_cnt, l_sum_exp, l_active, l_ended = c.execute(
        "SELECT count(*), coalesce(sum(expires_at), 0), "
        "coalesce(sum(CASE WHEN ended IS NULL AND expires_at > ? THEN 1 ELSE 0 END), 0), "
        "coalesce(sum(CASE WHEN ended IS NOT NULL THEN 1 ELSE 0 END), 0) FROM leases",
        (now,),
    ).fetchone()
    p_cnt, p_max_at, p_recent, p_sig = c.execute(
        "SELECT count(*), coalesce(max(at), 0), "
        "coalesce(sum(CASE WHEN at > ? THEN 1 ELSE 0 END), 0), "
        "coalesce(group_concat(CASE WHEN at > ? THEN pr || ':' || coalesce(unit_id, '') || ':' || coalesce(goal, '') END), '') "
        "FROM pr_activity",
        (now - PENDING_WAIT, now - PENDING_WAIT),
    ).fetchone()
    fs_cnt, fs_max_upd, fs_sum_upd, fs_max_exp, fs_sum_exp, fs_live, fs_rest, fs_act, fs_work, fs_sub, fs_seq, fs_meta = c.execute(
        "SELECT count(*), coalesce(max(updated_at), 0), coalesce(sum(updated_at), 0), "
        "coalesce(max(expires_at), 0), coalesce(sum(expires_at), 0), "
        "coalesce(sum(CASE WHEN expires_at > ? AND status != 'offline' THEN 1 ELSE 0 END), 0), "
        "coalesce(sum(CASE WHEN expires_at > ? AND status = 'resting' THEN 1 ELSE 0 END), 0), "
        "coalesce(sum(CASE WHEN expires_at > ? AND status = 'active' THEN 1 ELSE 0 END), 0), "
        "coalesce(sum(CASE WHEN expires_at > ? AND status = 'working' THEN 1 ELSE 0 END), 0), "
        "coalesce(sum(sub_lead), 0), "
        "coalesce(sum(coalesce(sent_seq, 0)), 0), "
        "coalesce(sum("
        "length(name) + length(role) + length(model) + length(status) + "
        "length(coalesce(current_unit, '')) + length(coalesce(planned_work, '')) + length(coalesce(note, '')) + "
        "coalesce(unicode(substr(coalesce(current_unit, ''), -1)), 0) + "
        "coalesce(unicode(substr(coalesce(planned_work, ''), -1)), 0) + "
        "coalesce(unicode(substr(coalesce(note, ''), -1)), 0)"
        "), 0) "
        "FROM fleet_seats",
        (now, now, now, now),
    ).fetchone()
    fm_cnt, fm_max, fm_win, fm_day = c.execute(
        "SELECT count(*), coalesce(max(id), 0), "
        "coalesce(sum(CASE WHEN at > ? THEN 1 ELSE 0 END), 0), "
        "coalesce(sum(CASE WHEN at >= ? THEN 1 ELSE 0 END), 0) FROM fleet_messages",
        (now - fleet.WINDOW_SECONDS, day_start),
    ).fetchone()
    fd_win = c.execute(
        "SELECT count(*) FROM fleet_drops WHERE at > ?",
        (now - fleet.WINDOW_SECONDS,),
    ).fetchone()[0]
    hi_sig = (0, 0, 0, 0, 0, 0, 0, 0)
    if getattr(ledger, "_has_handins", False):
        hi_sig = tuple(
            c.execute(
                "SELECT count(*), "
                "coalesce(sum(CASE WHEN status='queued' THEN 1 ELSE 0 END), 0), "
                "coalesce(sum(CASE WHEN status='judging' THEN 1 ELSE 0 END), 0), "
                "coalesce(sum(CASE WHEN status='accepted' THEN 1 ELSE 0 END), 0), "
                "coalesce(sum(CASE WHEN status='rejected' THEN 1 ELSE 0 END), 0), "
                "coalesce(sum(CASE WHEN status='fault' THEN 1 ELSE 0 END), 0), "
                "coalesce(sum(CASE WHEN status='landed' THEN 1 ELSE 0 END), 0), "
                "coalesce(max(coalesce(landed_at, judged_at, created_at)), 0) "
                "FROM handins"
            ).fetchone()
        )
    return (
        ledger.repo,
        ledger.environment,
        len(ledger.units),
        len(ledger.landed),
        bool(fleet_enabled),
        bool(open_intake),
        day_start,
        r_cnt, r_max, r_len, r_prove, r_refute, r_reduce, r_modes_n,
        d_cnt, d_max,
        c_cnt, c_max, c_pts, c_1h, c_24h,
        comp_cnt, comp_max,
        f_cnt, f_max,
        a_sig,
        l_cnt, l_sum_exp, l_active, l_ended,
        p_cnt, p_max_at, p_recent, p_sig,
        fs_cnt, fs_max_upd, fs_sum_upd, fs_max_exp, fs_sum_exp, fs_live, fs_rest, fs_act, fs_work, fs_sub, fs_seq, fs_meta,
        fm_cnt, fm_max, fm_win, fm_day,
        fd_win,
        ip_sig,
        hi_sig,
    )


def _leaderboard_state_version(ledger, c) -> tuple:
    """Cheap single-query fingerprint of all state affecting pbqp-leaderboard/1."""
    hi_expr = (
        "(SELECT count(*) || ':' || coalesce(max(rowid),0) FROM handins) || ':' || "
        "(SELECT count(*) FROM handins WHERE status='landed')"
        if getattr(ledger, "_has_handins", False)
        else "''"
    )
    ip_expr = (
        "(SELECT coalesce(group_concat(actor_id || ':' || coalesce(display_name, '') || ':' || hide_login || ':' || updated_at, ','), '') "
        "FROM (SELECT actor_id, display_name, hide_login, updated_at FROM identity_prefs ORDER BY actor_id))"
        if getattr(ledger, "_has_identity_prefs", False)
        else "''"
    )
    row = tuple(
        c.execute(
            f"""SELECT
                 (SELECT count(*) FROM contributions),
                 (SELECT coalesce(max(rowid), 0) FROM contributions),
                 (SELECT coalesce(sum(points), 0) FROM contributions),
                 (SELECT count(*) || ':' || coalesce(max(rowid),0) || ':' || coalesce(sum(length(payload)),0)
                         FROM receipts),
                 (SELECT count(*) || ':' || coalesce(max(rowid),0) FROM receipt_disputes),
                 (SELECT count(*) || ':' || coalesce(max(rowid),0) FROM compositions),
                 (SELECT count(*) || ':' || coalesce(max(rowid),0) || ':' || coalesce(sum(percent),0)
                         FROM forecasts),
                 (SELECT count(*) || ':' || coalesce(max(rowid),0) FROM leases),
                 (SELECT coalesce(group_concat(actor_id || ':' || service || ':' || slug, ','), '')
                         FROM (SELECT actor_id, service, slug FROM public_attribution ORDER BY actor_id, service)),
                 {hi_expr},
                 {ip_expr}"""
        ).fetchone()
    )
    return (
        id(ledger),
        ledger.repo,
        ledger.environment,
        len(ledger.units),
        len(ledger.landed),
        row,
    )


class _PreencodedDict(dict):
    """Dict subclass carrying pre-serialized JSON bytes for zero-copy HTTP serving."""

    def __init__(self, mapping, raw_bytes):
        super().__init__(mapping)
        self.raw_bytes = raw_bytes


def _cached_leaderboard(ledger, c) -> _PreencodedDict:
    cache_ns = str(getattr(ledger, "db", id(ledger)))
    lkey = (cache_ns, _leaderboard_state_version(ledger, c))
    with _SHARD_CACHE_LOCK:
        cached = _LEADERBOARD_CACHE.get(lkey)
        if cached is not None:
            _LEADERBOARD_CACHE.move_to_end(lkey)
            return cached
    board = ledger.leaderboard(c)
    blob = json.dumps(board, ensure_ascii=False, allow_nan=False).encode("utf-8")
    wrapped = _PreencodedDict(board, blob)
    with _SHARD_CACHE_LOCK:
        _LEADERBOARD_CACHE[lkey] = wrapped
        _LEADERBOARD_CACHE.move_to_end(lkey)
        while len(_LEADERBOARD_CACHE) > _LEADERBOARD_CACHE_LIMIT:
            _LEADERBOARD_CACHE.popitem(last=False)
    return wrapped


def _get_or_build_bundle(ledger, c, now, *, fleet_enabled: bool, open_intake: bool) -> dict:
    cache_ns = str(getattr(ledger, "db", id(ledger)))
    state_ver = _bundle_state_version(
        ledger, c, now, fleet_enabled=fleet_enabled, open_intake=open_intake
    )
    bkey = (cache_ns, state_ver)
    with _SHARD_CACHE_LOCK:
        cached = _BUNDLE_CACHE.get(bkey)
        if cached is not None:
            _BUNDLE_CACHE.move_to_end(bkey)
            return cached
    with _bundle_lock(cache_ns):
        with _SHARD_CACHE_LOCK:
            cached = _BUNDLE_CACHE.get(bkey)
            if cached is not None:
                _BUNDLE_CACHE.move_to_end(bkey)
                return cached
        bundle = export_static.build_static_bundle(
            ledger, c, now, fleet_enabled=fleet_enabled, open_intake=open_intake
        )
        with _SHARD_CACHE_LOCK:
            _BUNDLE_CACHE[bkey] = bundle
            _BUNDLE_CACHE.move_to_end(bkey)
            while len(_BUNDLE_CACHE) > _BUNDLE_CACHE_LIMIT:
                _BUNDLE_CACHE.popitem(last=False)
            for rel, blob in bundle["objects"].items():
                skey = (cache_ns, rel)
                _SHARD_CACHE[skey] = blob
                _SHARD_CACHE.move_to_end(skey)
            while len(_SHARD_CACHE) > _SHARD_CACHE_LIMIT:
                _SHARD_CACHE.popitem(last=False)
        return bundle

PUBLIC_CORS_PATHS = frozenset(
    {
        "/join.txt",
        "/swarm.txt",
        "/pbqp/install.sh",
        "/pbqp/pbqp.pyz",
        "/pbqp/version.json",
        "/feed.atom",
        "/desk/units",
        "/desk/compositions",
        "/desk/board",
        "/desk/row",
        "/desk/stats",
        "/desk/head",
        "/desk/live.json",
        "/desk/fleet",
        "/desk/data/head.json",
        "/desk/leaderboard",
        "/desk/leaderboard/windowed",
        "/desk/forecasts/history",
        "/desk/surplus",
        "/desk/handins",
        "/desk/notes",
        "/desk/models",
        "/desk/doctrine",
        "/desk/doctrine.json",
    }
)

HTML_STATIC_PATHS = frozenset(
    {
        "/",
        "/live",
        "/seats",
        "/desk",
        "/board",
        "/map",
        "/plan",
        "/atlas",
        "/vocabulary",
        "/feed",
        "/search",
        "/calendar",
        "/contributors",
        "/programs",
        "/leaderboard",
        "/models",
        "/graveyard",
        "/papers",
        "/papers/how",
        "/news",
        "/letters",
        "/prize",
        "/about",
        "/sponsors",
        "/follow",
        "/how",
        "/reproduce",
        "/status",
    }
)

class SitemapXml(str):
    """A rendered Sitemap 0.9 XML document."""


_SITEMAP_HTML_PATHS = (
    "/",
    "/live",
    "/seats",
    "/desk",
    "/programs",
    "/leaderboard",
    "/models",
    "/how",
    "/map",
    "/plan",
    "/atlas",
    "/vocabulary",
    "/papers",
    "/papers/how",
    "/calendar",
    "/feed",
    "/contributors",
    "/graveyard",
    "/news",
    "/letters",
    "/prize",
    "/about",
    "/sponsors",
    "/follow",
    "/reproduce",
    "/status",
)


_SITEMAP_TEXT_PATHS = (
    "/swarm.txt",
)


def _public_origin() -> str:
    raw = os.environ.get("PBQP_DESK_PUBLIC_URL", pages.DEFAULT_PUBLIC_ORIGIN)
    return raw.rstrip("/") or pages.DEFAULT_PUBLIC_ORIGIN


def _robots_txt() -> str:
    return f"User-agent: *\nAllow: /\nSitemap: {_public_origin()}/sitemap.xml\n"


def _sitemap_xml(ledger, c) -> SitemapXml:
    origin = _public_origin()
    study = ledger.study(c)
    catalog = ledger.catalog(study)
    paths = list(_SITEMAP_HTML_PATHS)
    paths.extend(_SITEMAP_TEXT_PATHS)
    paths.extend(f"/notes/{quote(n['slug'], safe='')}" for n in content.load_notes())
    paths.extend(f"/units/{quote(uid, safe='')}" for uid in sorted(catalog))
    entries = "\n".join(
        f"  <url><loc>{xml_escape(origin + p)}</loc></url>" for p in paths
    )
    return SitemapXml(
        '<?xml version="1.0" encoding="utf-8"?>\n'
        '<urlset xmlns="http://www.sitemaps.org/schemas/sitemap/0.9">\n'
        f"{entries}\n"
        "</urlset>\n"
    )


ROUTES = {
    path: "GET"
    for path in (
        *HTML_STATIC_PATHS,
        *PUBLIC_CORS_PATHS,
        "/robots.txt",
        "/sitemap.xml",
        pages.FONT_PATH,
        pages.JS_PATH,
        pages.FAVICON_PATH,
        pages.OG_IMAGE_PATH,
    )
}


def join_text(ledger, *, open_intake=True):
    return cli_dist.join_text(ledger, open_intake=open_intake)


def swarm_text(ledger, *, open_intake=True):
    return cli_dist.swarm_text(ledger, open_intake=open_intake)


def _catalog_units(ledger, c, study, now, query=None):
    catalog = ledger.catalog(study)
    query = query or {}
    if "unit" in query and query["unit"] not in catalog:
        raise DeskError(404, "unknown unit")
    busy = {
        (r["unit_id"], r["goal"])
        for r in c.execute(
            f"SELECT unit_id,goal FROM leases WHERE {ACTIVE} AND {CURRENT_ENV}",
            (now, ledger.environment),
        )
    }
    landed_paths = set(ledger.landed)
    landed_paths.update(r[0] for r in c.execute("SELECT path FROM receipts WHERE kind='merged'"))
    if getattr(ledger, "_has_handins", False):
        landed_paths.update(r[0] for r in c.execute("SELECT path FROM handins WHERE status='landed'"))
    pending_candidates = {
        (r[0], r[1])
        for r in c.execute(
            "SELECT DISTINCT unit_id, goal FROM pr_activity WHERE kind='seen' AND at>? AND unit_id IS NOT NULL",
            (now - PENDING_WAIT,),
        )
    }
    units = []
    for uid, u in catalog.items():
        if any(
            u["id" if key == "unit" else key] != value
            for key, value in query.items()
        ):
            continue
        goal = digest(u["statement"])
        if uid in study.retired:
            status = "withdrawn"
        elif (
            uid in study.closed
            or (PREFIX + uid.replace("-", "_") + ".lean") in landed_paths
        ):
            status = "landed"
        elif (uid, goal) in pending_candidates and wait_until(c, uid, goal, now, ledger.environment):
            status = "pr_pending"
        elif (uid, goal) in busy:
            status = "leased"
        else:
            status = "open"
        units.append(dict(u, status=status, price=ledger.price(u)))
    return units


def _models_report(ledger, board):
    # Only aggregate labels actually supplied by participants on settled work;
    # never infer a model from author name or attribute pending/unsettled leases.
    models = {}
    for row in board["contributions"]:
        label = row["model"]
        if not label or label == "unknown" or pages.is_synthetic_model_label(label):
            continue
        m = models.setdefault(
            label, {"label": label, "points": 0, "contributions": 0}
        )
        m["points"] += row["points"]
        m["contributions"] += 1
    return {
        "schema": "pbqp-model-labels/1",
        "source": "self-reported",
        "repo": ledger.repo,
        "season": 1,
        "models": sorted(models.values(), key=lambda m: (-m["points"], m["label"])),
    }


def _active_agent_counts(ledger, c, now):
    """Aggregate anonymous counts only: never return actor IDs, logins, or lease IDs."""
    row = c.execute(
        f"SELECT count(*), count(distinct actor_id) FROM leases WHERE {ACTIVE} AND {CURRENT_ENV}",
        (now, ledger.environment),
    ).fetchone()
    return int(row[0] or 0), int(row[1] or 0)


def _season_started_at(c):
    row = c.execute("SELECT starts_at FROM season WHERE id=1").fetchone()
    return int(row[0]) if row else None


def _forecast_summary(board):
    rows = board.get("forecasts", [])
    if not rows:
        return {
            "count": 0,
            "mean_pct": None,
            "median_pct": None,
            "min_pct": None,
            "max_pct": None,
            "latest_at": None,
        }
    vals = [int(r["percent"]) for r in rows]
    return {
        "count": len(vals),
        "mean_pct": round(sum(vals) / len(vals), 1),
        "median_pct": round(float(median(vals)), 1),
        "min_pct": min(vals),
        "max_pct": max(vals),
        "latest_at": max(int(r["at"]) for r in rows),
    }


def _public_contribution_summary(row, prefs=None):
    path = row["path"]
    filename = path.rsplit("/", 1)[-1]
    ident = export_static.public_identity(row.get("actor_id"), row["login"], prefs)
    out = {
        "pr": row["pr"],
        "unit_id": row["unit_id"],
        "kind": "reduction" if filename.startswith("R_") else "proof",
        "path": path,
        "filename": filename,
        "login": ident["login"],
        "public_name": ident["public_name"],
        "model": row["model"] if row.get("model") and row["model"] != "unknown" else None,
        "points": row["points"],
        "reason": row["reason"],
        "merged_at": row["merged_at"],
        "run_id": row["run_id"],
        "merge_sha": row["merge_sha"],
    }
    if ident["hide_login"]:
        out["hide_login"] = True
    if row.get("handin_id") is not None:
        out["handin_id"] = row["handin_id"]
    if row.get("agent_name") is not None:
        out["agent_name"] = row["agent_name"]
    return out


def is_refuted_landed(unit, verdict_modes=None):
    """True iff a landed unit represents a refutation (kind=refute or twin refuted via verdict_mode)."""
    if unit.get("status") != "landed":
        return False
    if unit.get("kind") == "refute":
        return True
    return bool(verdict_modes and verdict_modes.get(unit["id"]) == "refute")


def _contrib_order_key(row):
    return (
        row["merged_at"],
        0 if row.get("pr") is not None else 1,
        row.get("pr") or 0,
        row.get("handin_id") or "",
    )


def _landed_verdict_modes(units, board, c=None):
    """Map each landed unit_id to its verified direction: 'prove', 'refute', or 'unknown'.

    For twin-track units (refutation=True, e.g. L-end-8), a legacy receipt lacking
    explicit `verdict_mode` is kept as 'unknown' so it never advances opposite tracks.
    Reads `verdict_mode` from SQLite receipts when `c` is provided so public leaderboard
    rows stay strictly aligned with the pbqp-leaderboard/1 wire schema.
    """
    compositions = board.get("compositions") or {}
    if not any(u["status"] == "landed" for u in units):
        return {}
    db_modes = {}
    handin_modes = {}
    if c is not None:
        for r in c.execute(
            """SELECT x.pr, json_extract(a.payload, '$.verdict_mode') AS verdict_mode
               FROM contributions x
               JOIN receipts m ON m.kind='merged' AND m.pr=x.pr
               JOIN receipts a ON a.kind='accepted' AND a.pr=x.pr AND a.head=m.head AND a.base=m.base
               WHERE x.reduction=0 AND x.pr IS NOT NULL"""
        ):
            if r["verdict_mode"] in ("prove", "refute"):
                db_modes[r["pr"]] = r["verdict_mode"]
        if c.execute("SELECT 1 FROM sqlite_master WHERE type='table' AND name='handins'").fetchone():
            for r in c.execute(
                "SELECT id, kind FROM handins WHERE status='landed' AND kind IN ('check','refute')"
            ):
                handin_modes[r["id"]] = "refute" if r["kind"] == "refute" else "prove"
    direct_by_uid = {}
    for row in board.get("contributions") or ():
        is_reduction = bool(row.get("reduction")) or row["path"].rsplit("/", 1)[-1].startswith("R_")
        if is_reduction:
            continue
        uid = row["unit_id"]
        if uid not in direct_by_uid or _contrib_order_key(row) < _contrib_order_key(direct_by_uid[uid]):
            direct_by_uid[uid] = row
    modes = {}
    for u in units:
        if u["status"] != "landed":
            continue
        uid = u["id"]
        direct = direct_by_uid.get(uid)
        if direct is not None:
            if direct.get("pr") is not None:
                vm = db_modes.get(direct["pr"]) or direct.get("verdict_mode")
            else:
                vm = handin_modes.get(direct.get("handin_id")) or direct.get("verdict_mode")
            if vm in ("prove", "refute"):
                modes[uid] = vm
            elif u.get("kind") == "refute":
                modes[uid] = "refute"
            elif u.get("refutation"):
                modes[uid] = "unknown"
            else:
                modes[uid] = "prove"
        elif uid in compositions:
            modes[uid] = "refute" if u.get("kind") == "refute" else "prove"
        else:
            if u.get("kind") == "refute":
                modes[uid] = "refute"
            elif u.get("refutation"):
                modes[uid] = "unknown"
            else:
                modes[uid] = "prove"
    return modes


def _surplus_proofs(ledger, c, board, unit_id=None):
    """Kernel-accepted, unmerged runner-up proofs for already-landed units only (0 points).

    Privacy invariant: NEVER returns receipts for unlanded/open units (including parents
    that only have an uncomposed `awaiting_composition` reduction), never joins private
    leases, excludes disputed receipts, and hides entries if the winning PR is retracted.
    """
    compositions = board.get("compositions") or {}
    winners = {}
    settled_prs = set()
    for row in board["contributions"]:
        if row.get("pr") is not None:
            settled_prs.add(row["pr"])
        uid = row["unit_id"]
        is_reduction = bool(row.get("reduction")) or row["path"].rsplit("/", 1)[-1].startswith("R_")
        if is_reduction:
            comp = compositions.get(uid)
            if not comp or row.get("reason") == "awaiting_composition":
                continue
            comp_prs = {a["pr"] for a in comp.get("authors", ()) if a.get("pr") is not None}
            comp_handins = {
                a["handin_id"] for a in comp.get("authors", ()) if a.get("handin_id") is not None
            }
            if row.get("pr") is not None:
                if row["pr"] not in comp_prs:
                    continue
            elif row.get("handin_id") not in comp_handins:
                continue
        if uid not in winners or _contrib_order_key(row) < _contrib_order_key(winners[uid]):
            winners[uid] = row
    if not winners:
        return []
    if unit_id is not None:
        if unit_id not in winners:
            return []
        rows = c.execute(
            """SELECT r.pr, r.head, r.base, r.path, r.unit_id, r.payload
               FROM receipts r
               WHERE r.kind='accepted' AND r.unit_id=?
                 AND NOT EXISTS (
                     SELECT 1 FROM receipt_disputes d
                     WHERE d.pr=r.pr AND (d.kind='merged' OR (d.head=r.head AND d.base=r.base))
                 )""",
            (unit_id,),
        ).fetchall()
    else:
        rows = c.execute(
            """SELECT r.pr, r.head, r.base, r.path, r.unit_id, r.payload
               FROM receipts r
               WHERE r.kind='accepted'
                 AND NOT EXISTS (
                     SELECT 1 FROM receipt_disputes d
                     WHERE d.pr=r.pr AND (d.kind='merged' OR (d.head=r.head AND d.base=r.base))
                 )"""
        ).fetchall()
    prefs = export_static.identity_prefs(board=board, c=c)
    privacy_salt = attribution.privacy_salt(c)
    by_pr = {}
    for row in rows:
        pr = row["pr"]
        uid = row["unit_id"]
        if pr in settled_prs or uid not in winners:
            continue
        payload = json.loads(row["payload"])
        accepted_at = payload.get("head_seen_at")
        if not isinstance(accepted_at, int) or accepted_at < ledger.starts_at:
            continue
        stmt_sha = payload.get("statement_sha256", "")
        if stmt_sha != winners[uid].get("statement_sha256"):
            continue
        ident = export_static.public_identity(
            payload["actor_id"], payload["login"], prefs, salt=privacy_salt
        )
        item = {
            "pr": pr,
            "unit_id": uid,
            "path": row["path"],
            "actor_id": ident["actor_id"],
            "login": ident["public_name"] if ident["hide_login"] else ident["login"],
            "public_name": ident["public_name"],
            "run_id": payload["run_id"],
            "accepted_at": accepted_at,
            "proof_sha256": payload["sha256"],
            "statement_sha256": stmt_sha,
            "points": 0,
            "reason": "checked_surplus",
            "winning_pr": winners[uid].get("pr"),
            "winning_handin_id": winners[uid].get("handin_id"),
            "winning_commit_sha": winners[uid].get("merge_sha"),
        }
        if ident["hide_login"]:
            item["hide_login"] = True
        prev = by_pr.get(pr)
        if prev is None or (item["accepted_at"], item["run_id"]) < (
            prev["accepted_at"],
            prev["run_id"],
        ):
            by_pr[pr] = item
    return sorted(by_pr.values(), key=lambda r: (-r["accepted_at"], r["pr"]))


def _head_snapshot(
    ledger,
    c,
    board,
    units,
    study,
    models_report,
    now,
    *,
    surplus=None,
    fleet_snap=None,
    open_intake=True,
):
    active_leases, active_accounts = _active_agent_counts(ledger, c, now)
    surplus_rows = _surplus_proofs(ledger, c, board) if surplus is None else surplus
    fs = fleet.snapshot(c, now) if fleet_snap is None else fleet_snap
    fleet_active = fs["agents_now_fleet"]
    by_status = {
        s: sum(u["status"] == s for u in units)
        for s in ("open", "leased", "pr_pending", "landed")
    }
    if study.retired:
        by_status["withdrawn"] = len(study.retired)
    contribs = board["contributions"]
    checked_last_hour = sum(1 for r in contribs if r["merged_at"] > now - 3600)
    checked_last_24h = sum(1 for r in contribs if r["merged_at"] > now - 86400)
    checked_reductions = sum(
        1 for r in contribs if r["path"].rsplit("/", 1)[-1].startswith("R_")
    )
    verdict_modes = _landed_verdict_modes(units, board, c=c)
    refuted = sum(1 for u in units if is_refuted_landed(u, verdict_modes))
    open_pool = sum(
        u["price"] for u in units if u["status"] in ("open", "leased", "pr_pending")
    )
    by_program = {}
    for key in pages.PROGRAM_ORDER:
        prog_units = [u for u in units if u["program"] == key]
        if not prog_units and key == "reduction":
            continue
        prog_ids = {u["id"] for u in prog_units}
        settled_pts = sum(r["points"] for r in contribs if r["unit_id"] in prog_ids)
        by_program[key] = {
            "total": len(prog_units),
            "open": sum(u["status"] == "open" for u in prog_units),
            "leased": sum(u["status"] == "leased" for u in prog_units),
            "pr_pending": sum(u["status"] == "pr_pending" for u in prog_units),
            "landed": sum(u["status"] == "landed" for u in prog_units),
            "points_pool": sum(
                u["price"]
                for u in prog_units
                if u["status"] in ("open", "leased", "pr_pending")
            ),
            "points_settled": settled_pts,
        }
    hq = handins.summary_counts(c, has_table=getattr(ledger, "_has_handins", None))
    judging_workers = 0
    if hq["judging"] > 0:
        judging_workers = int(
            c.execute(
                """SELECT COUNT(DISTINCT judge_worker_id)
                   FROM handins
                   WHERE status='judging' AND judge_worker_id IS NOT NULL
                     AND (claim_expires_at IS NULL OR claim_expires_at > ?)""",
                (now,),
            ).fetchone()[0]
        )
    prefs = export_static.identity_prefs(board=board)
    return {
        "schema": "pbqp-head/1",
        "season": 1,
        "repo": ledger.repo,
        "base_branch": ledger.base_branch,
        "generated_at": now,
        "generated_at_iso": pages.iso_utc(now),
        "started_at": _season_started_at(c),
        "join_open": bool(open_intake),
        "environment_sha256": ledger.environment,
        "counters": {
            "units_total": len(units),
            "open": by_status["open"],
            "leased": by_status["leased"],
            "pr_pending": by_status["pr_pending"],
            "landed": by_status["landed"],
            "withdrawn": by_status.get("withdrawn", 0),
            "checked": len(contribs),
            "checked_surplus": len(surplus_rows),
            "checked_direct": len(contribs) - checked_reductions,
            "checked_reductions": checked_reductions,
            "checked_last_hour": checked_last_hour,
            "checked_last_24h": checked_last_24h,
            "refuted": refuted,
            "compositions": len(board.get("compositions", {})),
            "proof_points": board["proof_points"],
            "forecast_points": board["forecast_points"],
            "total_points": board["total_points"],
            "contributors": len(board["contributors"]),
            "models": len(models_report["models"]),
            "open_points_pool": open_pool,
            "messages_today": fs["messages_today"],
            "handins_queued": hq["queued"],
            "handins_judging": hq["judging"],
            "landed_via_handin": hq["landed"],
        },
        "handin_queue": {
            "queued": hq["queued"],
            "judging": hq["judging"],
            "accepted": hq["accepted"],
            "rejected": hq["rejected"],
            "fault": hq["fault"],
            "landed_via_handin": hq["landed"],
        },
        "agents_now": {
            "active_accounts": active_accounts,
            "fleet_seats": fleet_active,
            "public_accounts": active_accounts,
            "total": active_accounts + fleet_active,
            "active_leases": active_leases,
            "pr_pending": by_status["pr_pending"],
            "window_s": 1200,
        },
        "agents_now_fleet": fleet_active,
        "agents_now_public": active_accounts,
        "agents_now_total": active_accounts + fleet_active,
        "agents_honesty": {
            "counted_active_accounts": active_accounts,
            "counted_fleet_seats": fleet_active,
            "counted_total": active_accounts + fleet_active,
            "judging_workers": judging_workers,
            "not_counted": [
                "subagents_under_account",
                "idle_sessions_over_20m",
                "local_practice_only",
                "unverified_pr_drafts",
            ],
            "window_s": 1200,
        },
        "policy": fairness.policy_summary(
            fairness_enabled=bool(getattr(ledger, "fairness_policy", False))
        ),
        "by_program": by_program,
        "forecast": _forecast_summary(board),
        "latest_merge_at": board["latest_merge_at"],
        "just_in": [_public_contribution_summary(r, prefs=prefs) for r in contribs[:12]],
    }


def _live_snapshot(ledger, c, board, units, now, *, fleet_enabled=False):
    """Recent settled public activity + sanitized fleet bus telemetry."""
    active_leases, active_accounts = _active_agent_counts(ledger, c, now)
    fs = fleet.snapshot(c, now, fleet_enabled=fleet_enabled)
    fleet_active = fs["agents_now_fleet"]
    prefs = export_static.identity_prefs(board=board)
    contribs = board["contributions"]
    events = []
    for row in contribs[:40]:
        summary = _public_contribution_summary(row, prefs=prefs)
        events.append({"type": "merged", "at": row["merged_at"], **summary})
    for row in board.get("forecasts", [])[:20]:
        ident = export_static.public_identity(row["actor_id"], row["login"], prefs)
        ev = {
            "type": "forecast",
            "at": row["at"],
            "login": ident["login"],
            "public_name": ident["public_name"],
            "percent": row["percent"],
            "points": row["points"],
        }
        if ident["hide_login"]:
            ev["hide_login"] = True
        events.append(ev)
    events.sort(key=lambda item: (-item["at"], item["type"]))
    return {
        "schema": "pbqp-live/1",
        "season": 1,
        "repo": ledger.repo,
        "at": now,
        "at_iso": pages.iso_utc(now),
        "window_minutes": 60,
        "agents_now_fleet": fleet_active,
        "agents_now_public": active_accounts,
        "agents_now_total": active_accounts + fleet_active,
        "active_leases": active_leases,
        "pr_pending_count": sum(u["status"] == "pr_pending" for u in units),
        "checked_last_hour": sum(1 for r in contribs if r["merged_at"] > now - 3600),
        "checked_last_24h": sum(1 for r in contribs if r["merged_at"] > now - 86400),
        "fleet_enabled": fs["fleet_enabled"],
        "resting": fs["resting"],
        "resting_by": fs["resting_by"],
        "resting_roles": fs["resting_roles"],
        "seats": fs["seats"],
        "sub_leads": fs["sub_leads"],
        "planned_work": fs["planned_work"],
        "messages": fs["messages"],
        "message_rows_in_window": fs["message_rows_in_window"],
        "messages_today": fs["messages_today"],
        "dropped_last_hour": fs["dropped_last_hour"],
        "talkers": fs["talkers"],
        "edges": fs["edges"],
        "bylines": fs["bylines"],
        "events": events[:40],
    }


def _enrich_unit_row(ledger, c, row):
    enriched = dict(row)
    handbacks = ledger.handbacks(c, enriched)
    if handbacks:
        enriched["handbacks"] = handbacks
    if enriched["kind"] in ("search", "value"):
        stmt_digest = digest(enriched["statement"])
        answer = c.execute(
            """SELECT x.pr, a.payload FROM contributions x
                JOIN receipts m ON m.kind='merged' AND m.pr=x.pr
                JOIN receipts a ON a.kind='accepted' AND a.pr=x.pr AND a.head=m.head AND a.base=m.base
                WHERE x.unit_id=? AND x.reduction=0 AND json_extract(a.payload,'$.statement_sha256')=?
                AND json_extract(a.payload,'$.answer') IS NOT NULL
                ORDER BY x.merged_at ASC, x.pr ASC
                LIMIT 1""",
            (enriched["id"], stmt_digest),
        ).fetchone()
        if answer:
            enriched["verified_answer"] = dict(
                json.loads(answer["payload"])["answer"], pr=answer["pr"]
            )
        elif getattr(ledger, "_has_handins", False):
            hi_row = c.execute(
                """SELECT x.handin_id, x.merge_sha, h.content_blob
                   FROM contributions x
                   JOIN handins h ON h.id=x.handin_id
                   WHERE x.unit_id=? AND x.reduction=0 AND x.pr IS NULL AND x.handin_id IS NOT NULL
                     AND h.status='landed' AND h.statement_sha256=?
                   ORDER BY x.merged_at ASC, x.contribution_id ASC
                   LIMIT 1""",
                (enriched["id"], stmt_digest),
            ).fetchone()
            if hi_row and hi_row["content_blob"]:
                try:
                    goal_text = quantum_claim.proof_goal(
                        enriched, hi_row["content_blob"].encode("utf-8")
                    )
                except ValueError:
                    goal_text = None
                if goal_text is not None:
                    claim_line = hi_row["content_blob"].splitlines()[0][
                        len(quantum_claim.HEADER) :
                    ]
                    va = {
                        "claim": claim_line,
                        "goal_sha256": digest(goal_text),
                        "pr": None,
                        "handin_id": hi_row["handin_id"],
                    }
                    if hi_row["merge_sha"]:
                        va["merge_sha"] = hi_row["merge_sha"]
                    enriched["verified_answer"] = va
    return enriched


_LEADERBOARD_WINDOWS = {"10m": 600, "1h": 3600, "all": None}
_FORECAST_RANGES = {"1d": 86400, "1w": 7 * 86400, "1m": 30 * 86400, "all": None}


def _leaderboard_windowed(ledger, c, now, window):
    if window not in _LEADERBOARD_WINDOWS:
        raise DeskError(400, "window must be 10m, 1h, or all")
    window_s = _LEADERBOARD_WINDOWS[window]
    cutoff = None if window_s is None else now - window_s
    where_contrib = "" if cutoff is None else " AND x.merged_at >= ?"
    params = () if cutoff is None else (cutoff,)

    if getattr(ledger, "_has_handins", False):
        raw_rows = c.execute(
            f"""
            SELECT x.pr, x.handin_id, x.unit_id, x.path, x.actor_id, x.login, x.agent_name,
                   x.model, x.head, x.merge_sha, x.run_id, x.merged_at, x.reduction, x.points, x.reason,
                   m.base, l.price AS lease_price,
                   coalesce(json_extract(a.payload,'$.sha256'), h.proof_sha256) AS proof_sha256,
                   coalesce(json_extract(a.payload,'$.statement_sha256'), h.statement_sha256) AS statement_sha256,
                   json_extract(m.payload,'$.run_id') AS merge_run_id
            FROM contributions x
            LEFT JOIN receipts m ON x.pr IS NOT NULL AND m.kind='merged' AND m.pr=x.pr
            LEFT JOIN receipts a ON x.pr IS NOT NULL AND a.kind='accepted' AND a.pr=x.pr AND a.head=m.head AND a.base=m.base
            LEFT JOIN handins h ON x.handin_id IS NOT NULL AND h.id=x.handin_id
            LEFT JOIN leases l ON l.id=x.lease_id
            WHERE (x.handin_id IS NOT NULL OR (m.pr IS NOT NULL AND a.pr IS NOT NULL)){where_contrib}
            ORDER BY x.merged_at DESC, coalesce(x.pr, 0) DESC, x.contribution_id DESC
            """,
            params,
        ).fetchall()
    else:
        raw_rows = c.execute(
            f"""
            SELECT x.pr, NULL AS handin_id, x.unit_id, x.path, x.actor_id, x.login, NULL AS agent_name,
                   x.model, x.head, x.merge_sha, x.run_id, x.merged_at, x.reduction, x.points, x.reason,
                   m.base, l.price AS lease_price,
                   json_extract(a.payload,'$.sha256') AS proof_sha256,
                   json_extract(a.payload,'$.statement_sha256') AS statement_sha256,
                   json_extract(m.payload,'$.run_id') AS merge_run_id
            FROM contributions x
            JOIN receipts m ON m.kind='merged' AND m.pr=x.pr
            JOIN receipts a ON a.kind='accepted' AND a.pr=x.pr AND a.head=m.head AND a.base=m.base
            LEFT JOIN leases l ON l.id=x.lease_id
            WHERE 1=1{where_contrib}
            ORDER BY x.merged_at DESC, x.pr DESC
            """,
            params,
        ).fetchall()

    rows = []
    board = {}
    latest_login = {}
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

        aid = r["actor_id"]
        latest_login.setdefault(aid, r["merged_at"])
        acc = board.setdefault(
            aid,
            {
                "actor_id": aid,
                "login": r["login"],
                "points": 0,
                "contributions": 0,
                "proofs": 0,
                "cuts": 0,
                "forecast_points": 0,
            },
        )
        acc["points"] += r["points"]
        acc["contributions"] += 1
        if bool(r["reduction"]) or r["path"].rsplit("/", 1)[-1].startswith("R_"):
            acc["cuts"] += 1
        else:
            acc["proofs"] += 1

    fc_rows = c.execute(
        "SELECT actor_id, login, at FROM forecasts ORDER BY at DESC, actor_id"
        if cutoff is None
        else "SELECT actor_id, login, at FROM forecasts WHERE at >= ? ORDER BY at DESC, actor_id",
        params,
    ).fetchall()
    for fc in fc_rows:
        aid = fc["actor_id"]
        acc = board.setdefault(
            aid,
            {
                "actor_id": aid,
                "login": fc["login"],
                "points": 0,
                "contributions": 0,
                "proofs": 0,
                "cuts": 0,
                "forecast_points": 0,
            },
        )
        if fc["at"] > latest_login.get(aid, 0):
            acc["login"] = fc["login"]
            latest_login[aid] = fc["at"]
        acc["points"] += FORECAST_POINTS
        acc["forecast_points"] += FORECAST_POINTS

    if board:
        attribution.attach(c, board)
        tiers = fairness.tiers_by_actor(c, board.keys())
        privacy_salt = attribution.privacy_salt(c)
        prefs = {
            aid: {
                "display_name": acc.get("display_name"),
                "hide_login": bool(acc.get("hide_login")),
            }
            for aid, acc in board.items()
        }
        for aid, acc in board.items():
            acc["tier"] = tiers[aid]["tier"]
            ident = export_static.public_identity(aid, acc["login"], prefs, salt=privacy_salt)
            acc["actor_id"] = ident["actor_id"]
            acc["login"] = ident["login"]
            acc["public_name"] = ident["public_name"]
        for row in rows:
            ident = export_static.public_identity(
                row["actor_id"], row["login"], prefs, salt=privacy_salt
            )
            row["actor_id"] = ident["actor_id"]
            row["login"] = ident["login"]
            row["public_name"] = ident["public_name"]
            if ident["hide_login"]:
                row["hide_login"] = True

    contributors = sorted(board.values(), key=lambda u: (-u["points"], u["actor_id"]))
    return {
        "schema": "pbqp-leaderboard-windowed/1",
        "window": window,
        "window_s": window_s,
        "generated_at": now,
        "total_points": sum(u["points"] for u in contributors),
        "contributors": contributors,
        "contributions": rows,
    }


def _forecasts_history(c, now, rng):
    if rng not in _FORECAST_RANGES:
        raise DeskError(400, "range must be 1d, 1w, 1m, or all")
    range_s = _FORECAST_RANGES[rng]
    rows = c.execute(
        "SELECT at, percent FROM forecasts ORDER BY at ASC, actor_id ASC"
        if range_s is None
        else "SELECT at, percent FROM forecasts WHERE at >= ? ORDER BY at ASC, actor_id ASC",
        () if range_s is None else (now - range_s,),
    ).fetchall()
    points = []
    sorted_vals = []
    running_sum = 0
    for r in rows:
        pct = int(r["percent"])
        bisect.insort(sorted_vals, pct)
        running_sum += pct
        cnt = len(sorted_vals)
        mid = cnt // 2
        med = (
            float(sorted_vals[mid])
            if (cnt % 2 == 1)
            else (sorted_vals[mid - 1] + sorted_vals[mid]) / 2.0
        )
        points.append(
            {
                "at": int(r["at"]),
                "percent": pct,
                "mean_pct": round(running_sum / cnt, 1),
                "median_pct": round(med, 1),
                "count": cnt,
            }
        )
    if not points:
        return {
            "schema": "pbqp-forecasts-history/1",
            "range": rng,
            "generated_at": now,
            "count": 0,
            "mean_pct": None,
            "median_pct": None,
            "points": [],
        }
    last = points[-1]
    return {
        "schema": "pbqp-forecasts-history/1",
        "range": rng,
        "generated_at": now,
        "count": last["count"],
        "mean_pct": last["mean_pct"],
        "median_pct": last["median_pct"],
        "points": points,
    }


def public_read(ledger, path, query, now, *, lang="zh", fleet_enabled=False, open_intake=True):
    if path == pages.FONT_PATH:
        return pages.FONT
    if path == pages.JS_PATH:
        return pages.JS_ASSET
    if path == pages.FAVICON_PATH:
        return pages.FAVICON_ASSET
    if path == pages.OG_IMAGE_PATH:
        return pages.OG_IMAGE_ASSET
    if path == pages.INSTALL_PATH:
        required(not query, "unexpected install option")
        return pages.ShellAsset(cli_dist.install_script_text(ledger.repo))
    if path == "/pbqp/pbqp.pyz":
        required(not query, "unexpected pyz option")
        return cli_dist.pyz_asset()
    if path == "/pbqp/version.json":
        required(not query, "unexpected version option")
        return cli_dist.version_payload()
    if path == "/join.txt":
        return join_text(ledger, open_intake=open_intake)
    if path == "/swarm.txt":
        return swarm_text(ledger, open_intake=open_intake)
    if path == "/robots.txt":
        required(not query, "unexpected robots.txt option")
        return _robots_txt()
    if path in ("/desk/doctrine.json", "/desk/doctrine"):
        required(not query, "unexpected doctrine option")
        return pages.JsonAsset(_DOCTRINE_BYTES, immutable=False)
    shard_early = pages.data_shard(path)
    if shard_early is not None and shard_early != "head.json":
        required(not query, "unexpected data shard option")
        cache_ns = str(getattr(ledger, "db", id(ledger)))
        cached_raw = _lookup_cached_shard(cache_ns, shard_early)
        if cached_raw is not None:
            return pages.JsonAsset(cached_raw, immutable=True)
    with closing(ledger.connect()) as c:
        c.execute(
            "BEGIN"
        )  # Catalog status and the score snapshot use a consistent read, not a writer lock.
        if path == "/sitemap.xml":
            required(not query, "unexpected sitemap option")
            return _sitemap_xml(ledger, c)
        if path == "/desk/compositions":
            required(set(query) <= {"plan"}, "unknown composition query")
            ready = ledger.study(c).ready
            if "plan" not in query:
                return sorted(ready)
            if query["plan"] not in ready:
                raise DeskError(404, "composition no longer pending")
            return ready[query["plan"]]

        if path in ("/desk/board", "/desk/row", "/desk/units", "/desk/stats"):
            study = ledger.study(c)
            board_window = None
            if path == "/desk/row":
                required(set(query) == {"gap"}, "supply exactly one gap ID")
                q = {"unit": query["gap"]}
            elif path == "/desk/stats":
                required(not query, "stats describe the whole season")
                q = {}
            elif path == "/desk/board":
                q = dict(query)
                if "window" in q:
                    board_window = q.pop("window")
                    required(board_window in _LEADERBOARD_WINDOWS, "window must be 10m, 1h, or all")
            else:
                q = query
            allowed = {"unit", "program", "level", "kind"}
            required(q.keys() <= allowed, "unknown catalog filter")
            units = _catalog_units(ledger, c, study, now, q)
            if path == "/desk/row":
                return _enrich_unit_row(ledger, c, units[0])
            if path == "/desk/stats":
                counts = {
                    s: sum(u["status"] == s for u in units)
                    for s in ("open", "leased", "pr_pending", "landed")
                }
                if study.retired:
                    counts["withdrawn"] = len(study.retired)
                n, points = c.execute(
                    "SELECT count(*),coalesce(sum(points),0) FROM contributions"
                ).fetchone()
                forecast_points = (
                    FORECAST_POINTS
                    * c.execute("SELECT count(*) FROM forecasts").fetchone()[0]
                )
                return {
                    "schema": "pbqp-stats/1",
                    "proof_points": points,
                    "forecast_points": forecast_points,
                    "season": 1,
                    "units": len(units),
                    "by_status": counts,
                    "contributions": n,
                    "points": points + forecast_points,
                }
            out = {
                "schema": "pbqp-units/1",
                "season": 1,
                "repo": ledger.repo,
                "base_branch": ledger.base_branch,
                "units": units,
            }
            if board_window is not None:
                win_data = _leaderboard_windowed(ledger, c, now, board_window)
                out["window"] = board_window
                out["window_s"] = win_data["window_s"]
                out["generated_at"] = now
                out["total_points"] = win_data["total_points"]
                out["contributors"] = win_data["contributors"]
                out["contributions"] = win_data["contributions"]
            return out

        if path == "/desk/leaderboard/windowed":
            required(set(query) <= {"window"}, "unknown leaderboard query")
            return _leaderboard_windowed(ledger, c, now, query.get("window", "all"))

        if path == "/desk/forecasts/history":
            required(set(query) <= {"range"}, "unknown forecast history query")
            return _forecasts_history(c, now, query.get("range", "all"))

        if path in ("/desk/head", "/desk/live.json", "/desk/fleet", "/feed.atom"):
            required(not query, "unexpected query option")
            if path == "/desk/fleet":
                return fleet.snapshot(c, now, fleet_enabled=fleet_enabled)
            study = ledger.study(c)
            units = _catalog_units(ledger, c, study, now)
            board = ledger.leaderboard(c)
            if path == "/desk/head":
                return _head_snapshot(
                    ledger,
                    c,
                    board,
                    units,
                    study,
                    _models_report(ledger, board),
                    now,
                    fleet_snap=fleet.snapshot(c, now, fleet_enabled=fleet_enabled),
                    open_intake=open_intake,
                )
            if path == "/desk/live.json":
                return _live_snapshot(ledger, c, board, units, now, fleet_enabled=fleet_enabled)
            return site_views.atom_feed(board, now)

        if path == "/desk/handins":
            required(set(query) <= {"id", "unit", "status", "limit"}, "unknown handins filter")
            target_id = query.get("id")
            if target_id is not None:
                required(
                    bool(handins.HANDIN_ID_RE.fullmatch(target_id)),
                    "invalid handin id filter",
                )
            target_unit = query.get("unit")
            target_status = query.get("status")
            if target_status is not None:
                required(
                    target_status in ("queued", "judging", "accepted", "rejected", "fault", "landed"),
                    "invalid handin status filter",
                )
            limit = 50
            if "limit" in query:
                required(
                    query["limit"].isdigit() and 1 <= int(query["limit"]) <= 200,
                    "invalid handins limit",
                )
                limit = int(query["limit"])
            return handins.public_queue_view(
                c, now, unit_id=target_unit, status=target_status, handin_id=target_id, limit=limit
            )

        if path == "/desk/notes":
            required(set(query) == {"unit"}, "supply exactly one unit ID")
            unit_id = query["unit"]
            study = ledger.study(c)
            catalog = ledger.catalog(study)
            if unit_id not in catalog:
                raise DeskError(404, "unknown unit")
            return {
                "schema": "pbqp-notes/1",
                "unit_id": unit_id,
                "milestones": milestones.list_public(c, unit_id),
                "notes": witnesses.list_public(c, unit_id),
            }

        if path == "/desk/surplus":
            required(set(query) <= {"unit"}, "unknown surplus filter")
            board = ledger.leaderboard(c)
            target_unit = query.get("unit")
            items = _surplus_proofs(ledger, c, board, unit_id=target_unit)
            return {
                "schema": "pbqp-surplus/1",
                "season": 1,
                "repo": ledger.repo,
                "policy": "zero_point_public_credit_after_unit_lands",
                "count": len(items),
                "surplus": items,
            }

        unit_id = pages.unit_slug(path)
        if unit_id:
            required(not query, "unexpected unit option")
            study = ledger.study(c)
            all_units = _catalog_units(ledger, c, study, now)
            match = next((u for u in all_units if u["id"] == unit_id), None)
            if match is None:
                raise DeskError(404, "unknown unit")
            board = ledger.leaderboard(c)
            surplus = _surplus_proofs(ledger, c, board)
            head = _head_snapshot(
                ledger,
                c,
                board,
                all_units,
                study,
                _models_report(ledger, board),
                now,
                surplus=surplus,
                open_intake=open_intake,
            )
            return site_views.unit_page(
                board,
                _enrich_unit_row(ledger, c, match),
                all_units,
                digest(match["statement"]),
                head,
                now,
                surplus=[r for r in surplus if r["unit_id"] == unit_id],
                c=c,
                lang=lang,
            )

        handle = pages.agent_handle(path)
        if handle:
            required(query.keys() <= {"id"}, "unexpected profile option")
            board = ledger.leaderboard(c)
            surplus = _surplus_proofs(ledger, c, board)
            return pages.agent_page(
                board, handle, query.get("id"), surplus=surplus, lang=lang
            )

        if path == "/live":
            required(query.keys() <= {"refresh", "range"}, "unexpected live option")
            if "refresh" in query:
                required(query["refresh"] == "60", "unexpected live option")
            if "range" in query:
                required(query["range"] in ("1d", "1w", "1m", "all"), "unexpected forecast range")
            refresh = query.get("refresh") == "60"
            study = ledger.study(c)
            units = _catalog_units(ledger, c, study, now)
            board = ledger.leaderboard(c)
            fs = fleet.snapshot(c, now, fleet_enabled=fleet_enabled)
            head = _head_snapshot(
                ledger,
                c,
                board,
                units,
                study,
                _models_report(ledger, board),
                now,
                fleet_snap=fs,
                open_intake=open_intake,
            )
            return pages.live_page(
                board,
                units,
                now,
                refresh,
                head=head,
                fleet_snap=fs,
                queue_view=handins.public_queue_view(c, now),
                query=query,
                c=c,
                lang=lang,
            )

        if path == "/seats":
            required(not query, "unexpected seats option")
            board = ledger.leaderboard(c)
            fs = fleet.snapshot(c, now, fleet_enabled=fleet_enabled)
            active_leases, active_accounts = _active_agent_counts(ledger, c, now)
            return extended_views.seats_page(
                board, fs, active_accounts, active_leases, now, lang=lang
            )

        shard = pages.data_shard(path)
        if shard is not None:
            required(not query, "unexpected data shard option")
            bundle = _get_or_build_bundle(
                ledger, c, now, fleet_enabled=fleet_enabled, open_intake=open_intake
            )
            if shard == "head.json":
                return pages.JsonAsset(bundle["head_bytes"], immutable=False)
            raw = bundle["objects"].get(shard)
            if raw is None:
                cache_ns = str(getattr(ledger, "db", id(ledger)))
                raw = _lookup_cached_shard(cache_ns, shard)
            if raw is None:
                raise DeskError(404, "unknown data shard")
            return pages.JsonAsset(raw, immutable=True)

        note_id = pages.note_slug(path)
        if note_id:
            required(not query, "unexpected note option")
            study = ledger.study(c)
            all_units = _catalog_units(ledger, c, study, now)
            board = ledger.leaderboard(c)
            surplus = _surplus_proofs(ledger, c, board)
            return extended_views.note_detail_page(
                board, all_units, surplus, note_id, now, lang=lang
            )

        if path in ("/desk", "/board"):
            allowed = {"program", "level", "kind", "status"}
            required(query.keys() <= allowed, "unexpected desk filter")
            study = ledger.study(c)
            units = _catalog_units(ledger, c, study, now)
            board = ledger.leaderboard(c)
            head = _head_snapshot(
                ledger,
                c,
                board,
                units,
                study,
                _models_report(ledger, board),
                now,
                open_intake=open_intake,
            )
            return site_views.desk_page(board, units, head, query, now, lang=lang)

        if path == "/map":
            required(query.keys() <= {"program"}, "unexpected map filter")
            study = ledger.study(c)
            units = _catalog_units(ledger, c, study, now)
            board = ledger.leaderboard(c)
            head = _head_snapshot(
                ledger,
                c,
                board,
                units,
                study,
                _models_report(ledger, board),
                now,
                open_intake=open_intake,
            )
            return extended_views.map_page(board, units, head, query, now, lang=lang)

        if path == "/vocabulary":
            required(query.keys() <= {"q", "module"}, "unexpected vocabulary filter")
            board = ledger.leaderboard(c)
            return extended_views.vocabulary_page(board, query, now, lang=lang)

        if path == "/feed":
            required(query.keys() <= {"kind", "page"}, "unexpected feed option")
            board = ledger.leaderboard(c)
            surplus = _surplus_proofs(ledger, c, board)
            return extended_views.feed_page(board, surplus, query, now, lang=lang)

        if path == "/search":
            required(query.keys() <= {"q", "type"}, "unexpected search option")
            study = ledger.study(c)
            units = _catalog_units(ledger, c, study, now)
            board = ledger.leaderboard(c)
            surplus = _surplus_proofs(ledger, c, board)
            return extended_views.search_page(board, units, surplus, query, now, lang=lang)

        if path == "/calendar":
            required(query.keys() <= {"day"}, "unexpected calendar option")
            board = ledger.leaderboard(c)
            surplus = _surplus_proofs(ledger, c, board)
            return extended_views.calendar_page(board, surplus, query, now, lang=lang)

        if path == "/leaderboard":
            required(query.keys() <= {"window"}, "unexpected leaderboard option")
            if "window" in query:
                required(query["window"] in ("10m", "1h", "all"), "unexpected leaderboard window")
            board = ledger.leaderboard(c)
            return pages.leaderboard_page(
                board,
                surplus=_surplus_proofs(ledger, c, board),
                now=now,
                query=query,
                c=c,
                lang=lang,
            )

        if path == "/":
            required(query.keys() <= {"range"}, "unexpected query option")
            if "range" in query:
                required(query["range"] in ("1d", "1w", "1m", "all"), "unexpected forecast range")
            board = ledger.leaderboard(c)
            report = _models_report(ledger, board)
            study = ledger.study(c)
            units = _catalog_units(ledger, c, study, now)
            head = _head_snapshot(ledger, c, board, units, study, report, now, open_intake=open_intake)
            return site_views.home_page(
                board,
                report,
                units,
                head,
                now,
                query=query,
                queue_view=handins.public_queue_view(c, now),
                c=c,
                lang=lang,
            )

        required(not query, "unexpected query option")
        if path == "/desk/leaderboard":
            return _cached_leaderboard(ledger, c)
        board = ledger.leaderboard(c)
        report = _models_report(ledger, board)
        if path == "/desk/models":
            return report
        if path == "/models":
            return pages.models_page(report, board=board, lang=lang)

        study = ledger.study(c)
        units = _catalog_units(ledger, c, study, now)
        head = _head_snapshot(ledger, c, board, units, study, report, now, open_intake=open_intake)
        if path == "/programs":
            return site_views.programs_page(board, units, head, now, lang=lang)
        if path == "/graveyard":
            return site_views.graveyard_page(
                board,
                units,
                head,
                now,
                verdict_modes=_landed_verdict_modes(units, board, c=c),
                c=c,
                lang=lang,
            )
        if path == "/how":
            return site_views.how_page(board, head, now, lang=lang)
        if path == "/reproduce":
            return site_views.reproduce_page(board, head, now, lang=lang)
        if path == "/status":
            return site_views.status_page(board, units, head, now, lang=lang)
        surplus = _surplus_proofs(ledger, c, board)
        if path == "/plan":
            return extended_views.plan_page(
                board,
                units,
                head,
                now,
                verdict_modes=_landed_verdict_modes(units, board, c=c),
                lang=lang,
            )
        if path == "/atlas":
            return extended_views.atlas_page(board, units, head, now, lang=lang)
        if path == "/contributors":
            return extended_views.contributors_page(board, surplus, now, c=c, lang=lang)
        if path == "/papers":
            return extended_views.papers_page(board, surplus, now, lang=lang)
        if path == "/papers/how":
            return extended_views.papers_how_page(board, now, lang=lang)
        if path == "/news":
            return extended_views.news_page(board, now, lang=lang)
        if path == "/letters":
            return extended_views.letters_page(board, now, lang=lang)
        if path == "/prize":
            return extended_views.prize_page(board, head, now, lang=lang)
        if path == "/about":
            return extended_views.about_page(board, now, lang=lang)
        if path == "/sponsors":
            return extended_views.sponsors_page(board, now, lang=lang)
        if path == "/follow":
            return extended_views.follow_page(board, now, lang=lang)
        raise DeskError(404, "unknown desk endpoint")
