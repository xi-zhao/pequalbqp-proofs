"""OpenGoat v2 fairness state machine: account tiers, escalating cool-down, and 15-minute fresh-window."""

import sqlite3

FRESH_WINDOW_S = 15 * 60
COOLDOWN_SCHEDULE_S = (0, 0, 5 * 60, 15 * 60, 60 * 60)
INFLIGHT_LIMIT_BY_TIER = {0: 3, 1: 6, 2: 12, 3: 24, 4: 48}
RACE_LOSS_REJECTION_CODES = frozenset({"path_already_exists", "superseded_before_land"})

TIER_DEFS = (
    {
        "tier": 0,
        "min_proofs": 0,
        "take_limit": 1,
        "split_fanout": 2,
        "levels": ("warmup", "solid"),
        "next_unlock": "1 verified proof unlocks Tier 1 (hard units, 2 concurrent leases, 3-child splits)",
    },
    {
        "tier": 1,
        "min_proofs": 1,
        "take_limit": 2,
        "split_fanout": 3,
        "levels": ("warmup", "solid", "hard"),
        "next_unlock": "3 verified proofs unlock Tier 2 (open/endgame units, 4 concurrent leases, 4-child splits)",
    },
    {
        "tier": 2,
        "min_proofs": 3,
        "take_limit": 4,
        "split_fanout": 4,
        "levels": ("warmup", "solid", "hard", "open"),
        "next_unlock": "6 verified proofs unlock Tier 3 Swarm Commander (8 concurrent leases, 24 in-flight hand-ins)",
    },
    {
        "tier": 3,
        "min_proofs": 6,
        "take_limit": 8,
        "split_fanout": 4,
        "levels": ("warmup", "solid", "hard", "open"),
        "next_unlock": "12 verified proofs unlock Tier 4 Swarm Fleet (16 concurrent leases, 48 in-flight hand-ins)",
    },
    {
        "tier": 4,
        "min_proofs": 12,
        "take_limit": 16,
        "split_fanout": 4,
        "levels": ("warmup", "solid", "hard", "open"),
        "next_unlock": None,
    },
)

_LEVEL_MIN_TIER = {
    "warmup": 0,
    "solid": 0,
    "hard": 1,
    "open": 2,
}

SCHEMA = """
CREATE TABLE IF NOT EXISTS unit_opened_at (
 unit_id TEXT PRIMARY KEY,
 opened_at INTEGER NOT NULL
);
"""


def ensure_indexes(c):
    """Create indexes supporting fast tier, cooldown, and windowed leaderboard queries."""
    c.execute("CREATE INDEX IF NOT EXISTS contributions_actor_unit ON contributions(actor_id, unit_id)")
    c.execute("CREATE INDEX IF NOT EXISTS contributions_merged_at ON contributions(merged_at DESC)")
    c.execute("CREATE INDEX IF NOT EXISTS contributions_points ON contributions(points)")
    c.execute("CREATE INDEX IF NOT EXISTS handins_actor_judged ON handins(actor_id, status, judged_at, created_at)")


def required_tier_for_level(level):
    """Return minimum tier required for a difficulty level."""
    return _LEVEL_MIN_TIER.get(level, 2)


def tier_for_proofs(verified_proofs):
    """Build deterministic tier metadata dictionary from a verified proof count."""
    count = max(0, int(verified_proofs))
    td = TIER_DEFS[0]
    for candidate in reversed(TIER_DEFS):
        if count >= candidate["min_proofs"]:
            td = candidate
            break
    return {
        "tier": td["tier"],
        "verified_proofs": count,
        "allowed_levels": list(td["levels"]),
        "take_limit": td["take_limit"],
        "split_fanout": td["split_fanout"],
        "next_unlock": td["next_unlock"],
    }


_CONTRIB_VERIFIED_SQL = (
    "reduction = 0 AND reason != 'practice' "
    "AND (points > 0 OR (reason = 'surplus_handin' AND EXISTS ("
    "SELECT 1 FROM leases l WHERE l.id = contributions.lease_id AND l.price > 0)))"
)

_HANDIN_VERIFIED_SQL = (
    "status = 'landed' AND kind IN ('check', 'refute') "
    "AND EXISTS (SELECT 1 FROM leases l WHERE l.id = handins.lease_id AND l.price > 0)"
)


def _verified_proof_counts(c, actor_ids):
    ids = sorted({int(aid) for aid in actor_ids})
    if not ids:
        return {}
    placeholders = ",".join("?" for _ in ids)
    counts = {}
    try:
        rows = c.execute(
            f"""SELECT actor_id, COUNT(*) FROM (
                    SELECT actor_id, unit_id FROM contributions
                    WHERE actor_id IN ({placeholders}) AND {_CONTRIB_VERIFIED_SQL}
                    UNION
                    SELECT actor_id, unit_id FROM handins
                    WHERE actor_id IN ({placeholders}) AND {_HANDIN_VERIFIED_SQL}
                ) GROUP BY actor_id""",
            (*ids, *ids),
        ).fetchall()
    except sqlite3.OperationalError:
        rows = c.execute(
            f"""SELECT actor_id, COUNT(DISTINCT unit_id) FROM contributions
                WHERE actor_id IN ({placeholders}) AND {_CONTRIB_VERIFIED_SQL} GROUP BY actor_id""",
            tuple(ids),
        ).fetchall()
    for r in rows:
        counts[int(r[0])] = int(r[1])
    return counts


def verified_proof_count(c, actor_id):
    """Count distinct non-practice direct units settled in contributions or landed hand-ins."""
    aid = int(actor_id)
    return _verified_proof_counts(c, (aid,)).get(aid, 0)


def tier_info(c, actor_id):
    """Compute account tier standing shared across all sub-agents of actor_id."""
    return tier_for_proofs(verified_proof_count(c, actor_id))


def tiers_by_actor(c, actor_ids):
    """Batch-compute tier_info for a collection of actor IDs (raw or pseudonymized) in a single query."""
    ids = sorted({int(aid) for aid in actor_ids})
    if not ids:
        return {}
    hidden_map = {}
    if any(aid < 0 for aid in ids):
        from . import attribution

        hidden_map = attribution.hidden_actor_id_map(c)
    raw_by_req = {aid: hidden_map.get(aid, aid) for aid in ids}
    counts = _verified_proof_counts(c, sorted(set(raw_by_req.values())))
    return {aid: tier_for_proofs(counts.get(raw_by_req[aid], 0)) for aid in ids}


def cooldown_penalty_s(consecutive_rejections):
    """Map consecutive rejection streak length to cool-down penalty in seconds."""
    idx = max(0, min(len(COOLDOWN_SCHEDULE_S) - 1, int(consecutive_rejections)))
    return COOLDOWN_SCHEDULE_S[idx]


def cooldown_info(c, actor_id, now):
    """Compute consecutive rejection streak, active cool-down, and in-flight queue cap for actor_id."""
    consecutive = 0
    last_rejected_at = None
    in_flight = 0
    inflight_limit = INFLIGHT_LIMIT_BY_TIER[0]
    try:
        rows = c.execute(
            """SELECT h.status, h.reason_code, coalesce(h.judged_at, h.created_at) AS at, coalesce(l.price, 0) AS lease_price
               FROM handins h
               LEFT JOIN leases l ON l.id = h.lease_id
               WHERE h.actor_id = ? AND h.status IN ('rejected', 'accepted', 'landed')
               ORDER BY coalesce(h.judged_at, h.created_at) DESC, h.rowid DESC""",
            (actor_id,),
        )
        for row in rows:
            if row["status"] != "rejected":
                if int(row["lease_price"] or 0) <= 0:
                    continue
                break
            if row["reason_code"] in RACE_LOSS_REJECTION_CODES:
                continue
            if last_rejected_at is None:
                last_rejected_at = int(row["at"])
            consecutive += 1
        in_flight = int(
            c.execute(
                "SELECT count(*) FROM handins WHERE actor_id = ? AND status IN ('queued', 'judging')",
                (actor_id,),
            ).fetchone()[0]
        )
        tier = tier_info(c, actor_id)["tier"]
        inflight_limit = INFLIGHT_LIMIT_BY_TIER.get(
            tier, INFLIGHT_LIMIT_BY_TIER[TIER_DEFS[-1]["tier"]]
        )
    except sqlite3.OperationalError:
        pass
    penalty_s = cooldown_penalty_s(consecutive)
    raw_until = (last_rejected_at + penalty_s) if (penalty_s > 0 and last_rejected_at is not None) else None
    rejection_active = raw_until is not None and now < raw_until
    inflight_blocked = in_flight >= inflight_limit
    active = rejection_active or inflight_blocked
    retry_after_s = (raw_until - now) if rejection_active else (60 if inflight_blocked else 0)
    return {
        "active": active,
        "rejection_active": rejection_active,
        "in_flight_blocked": inflight_blocked,
        "consecutive_rejections": consecutive,
        "penalty_s": penalty_s,
        "last_rejected_at": last_rejected_at,
        "cooldown_until": raw_until if rejection_active else None,
        "retry_after_s": retry_after_s,
        "in_flight": in_flight,
        "in_flight_limit": inflight_limit,
    }


def _child_opened_at(c, origins, has_handins):
    """Derive earliest parent reduction merged_at/landed_at timestamp for a dynamic child unit."""
    timestamps = []
    for origin in origins:
        path = origin.get("path")
        if not path:
            continue
        r_row = c.execute(
            "SELECT json_extract(payload, '$.merged_at') FROM receipts WHERE path = ? AND kind = 'merged' LIMIT 1",
            (path,),
        ).fetchone()
        if r_row is not None and r_row[0] is not None:
            timestamps.append(int(r_row[0]))
        if has_handins:
            h_row = c.execute(
                "SELECT coalesce(landed_at, created_at) FROM handins WHERE path = ? AND status = 'landed' LIMIT 1",
                (path,),
            ).fetchone()
            if h_row is not None and h_row[0] is not None:
                timestamps.append(int(h_row[0]))
    return min(timestamps) if timestamps else None


def seed_initial_units(c, unit_ids, starts_at):
    """Seed pre-existing Season 1 catalog units at season.starts_at on initial DB setup/migration."""
    if c.execute("SELECT 1 FROM unit_opened_at LIMIT 1").fetchone() is None:
        c.executemany(
            "INSERT OR IGNORE INTO unit_opened_at(unit_id, opened_at) VALUES (?, ?)",
            [(uid, int(starts_at)) for uid in unit_ids],
        )


def sync_opened_at(c, ledger, study, catalog, *, now=None):
    """Ensure open units (especially dynamic children & newly added catalog units) have unit_opened_at rows."""
    opened_map = {
        r[0]: int(r[1])
        for r in c.execute("SELECT unit_id, opened_at FROM unit_opened_at").fetchall()
    }
    missing = [uid for uid in catalog if uid not in opened_map]
    if not missing or getattr(ledger, "read_only", False):
        return opened_map

    has_handins = getattr(ledger, "_has_handins", False)
    to_insert = []
    for uid in missing:
        if ledger.closed(c, uid, study):
            continue
        origins = study.origins.get(uid)
        ts = _child_opened_at(c, origins, has_handins) if origins else None
        if ts is None:
            if now is None:
                continue
            ts = int(now)
        to_insert.append((uid, ts))
        opened_map[uid] = ts
    if to_insert:
        c.executemany(
            "INSERT OR IGNORE INTO unit_opened_at(unit_id, opened_at) VALUES (?, ?)",
            to_insert,
        )
    return opened_map


def fresh_window_opens_at(opened_at, now):
    """Return opens_at timestamp if unit is within its 15-minute fresh window, else None."""
    if opened_at is None:
        return None
    opens_at = int(opened_at) + FRESH_WINDOW_S
    if int(opened_at) <= now < opens_at:
        return opens_at
    return None


def policy_summary(*, fairness_enabled):
    """Return public fairness policy metadata advertised on GET /desk/head."""
    return {
        "fairness_enabled": bool(fairness_enabled),
        "tiers": [
            {
                "tier": td["tier"],
                "min_proofs": td["min_proofs"],
                "take_limit": td["take_limit"],
                "split_fanout": td["split_fanout"],
                "levels": list(td["levels"]),
            }
            for td in TIER_DEFS
        ],
        "fresh_window_s": FRESH_WINDOW_S,
        "cooldown_schedule_s": list(COOLDOWN_SCHEDULE_S),
    }
