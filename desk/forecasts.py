"""Optional hourly forecasts attached to releases/handins or cast standalone."""

from decimal import Decimal, ROUND_HALF_UP
import math

SCHEMA = """
CREATE TABLE IF NOT EXISTS forecasts (
 actor_id INTEGER NOT NULL, login TEXT NOT NULL, at INTEGER NOT NULL,
 percent INTEGER NOT NULL CHECK(percent BETWEEN 0 AND 100),
 PRIMARY KEY(actor_id, at)
);
"""
POINTS = 2


def _fail(status, message):
    from .ledger import DeskError

    raise DeskError(status, message)


def _req(ok, message):
    if not ok:
        _fail(400, message)


def parse_percent(body):
    """Parse standalone forecast body accepting {probability: 0..1} or {percent: 0..100}."""
    _req(isinstance(body, dict) and set(body) <= {"probability", "percent"}, "unknown forecast option")
    has_prob = "probability" in body
    has_pct = "percent" in body
    _req(has_prob ^ has_pct, "supply exactly one of probability (0..1) or percent (0..100)")
    if has_prob:
        prob = body["probability"]
        _req(
            type(prob) in (int, float) and math.isfinite(prob) and 0.0 <= prob <= 1.0,
            "probability must be a finite number between 0.0 and 1.0",
        )
        pct = int((Decimal(str(prob)) * 100).quantize(Decimal("1"), rounding=ROUND_HALF_UP))
        return max(0, min(100, pct))
    pct = body["percent"]
    _req(type(pct) is int and 0 <= pct <= 100, "percent must be an integer between 0 and 100")
    return pct


def cast(c, actor, body, now):
    """Record or update standalone hourly forecast (MINDSET 11: 1 cast counts/hour, updates in-hour without duplicate points)."""
    percent = parse_percent(body)
    latest = c.execute(
        "SELECT at, percent FROM forecasts WHERE actor_id=? ORDER BY at DESC LIMIT 1",
        (actor["id"],),
    ).fetchone()
    if latest is not None and now < latest["at"] + 3600:
        c.execute(
            "UPDATE forecasts SET percent=?, login=? WHERE actor_id=? AND at=?",
            (percent, actor["login"], actor["id"], latest["at"]),
        )
        return {
            "forecast_recorded": True,
            "updated": True,
            "percent": percent,
            "probability": percent / 100.0,
            "points_awarded": 0,
            "forecast_points": 0,
            "at": latest["at"],
        }
    c.execute(
        "INSERT INTO forecasts VALUES(?,?,?,?)",
        (actor["id"], actor["login"], now, percent),
    )
    return {
        "forecast_recorded": True,
        "updated": False,
        "percent": percent,
        "probability": percent / 100.0,
        "points_awarded": POINTS,
        "forecast_points": POINTS,
        "at": now,
    }


def record(c, actor, now, percent):
    # The caller already owns the writer lock. The limit is a rolling hour per
    # numeric identity, including across login changes, concurrent releases and restarts.
    latest = c.execute(
        "SELECT max(at) FROM forecasts WHERE actor_id=?", (actor["id"],)
    ).fetchone()[0]
    if latest is not None and now < latest + 3600:
        return {
            "forecast_recorded": False,
            "forecast_retry_after_s": latest + 3600 - now,
        }
    c.execute(
        "INSERT INTO forecasts VALUES(?,?,?,?)",
        (actor["id"], actor["login"], now, percent),
    )
    return {"forecast_recorded": True, "forecast_points": POINTS}


def history(c):
    return [
        dict(r, points=POINTS)
        for r in c.execute(
            "SELECT actor_id,login,at,percent FROM forecasts ORDER BY at DESC,actor_id"
        )
    ]
