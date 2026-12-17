"""Exact rational p/q witness validation using fractions.Fraction only."""

from __future__ import annotations

from fractions import Fraction
import json
from pathlib import Path
import re

from .core import Refusal, clean_line, screen_text

VALID_RELATIONS = frozenset({"<=", "<", "=", ">", ">="})
MAX_METRIC_CHARS = 80
MAX_CLAIM_CHARS = 300
MAX_DIGITS = 64
_INT_STR_RE = re.compile(r"-?[0-9]+")


def _parse_int(value, *, positive: bool = False, name: str = "integer") -> tuple[int | None, str | None]:
    if isinstance(value, bool):
        return None, f"{name} must not be a boolean"
    if isinstance(value, float):
        return None, f"{name} must not be a float; supply an exact integer string"
    if type(value) is int:
        if len(str(abs(value))) > MAX_DIGITS:
            return None, f"{name} exceeds {MAX_DIGITS} digits"
        parsed = value
    elif isinstance(value, str):
        if not _INT_STR_RE.fullmatch(value):
            return None, f"{name} must be an exact integer string"
        if len(value.lstrip("-")) > MAX_DIGITS:
            return None, f"{name} exceeds {MAX_DIGITS} digits"
        parsed = int(value)
    else:
        return None, f"{name} must be an exact integer string"
    if positive and parsed <= 0:
        return None, f"{name} must be > 0"
    return parsed, None


def _screen_field(raw, *, max_chars: int, name: str) -> tuple[str | None, str | None]:
    if not isinstance(raw, str):
        return None, f"{name} must be a string"
    if len(raw) > max_chars:
        return None, f"{name} exceeds {max_chars} chars"
    ok, code = screen_text(raw)
    if not ok:
        return None, code
    cleaned = clean_line(raw, max_chars)
    if not cleaned:
        return None, f"{name} is required"
    ok2, code2 = screen_text(cleaned)
    if not ok2:
        return None, code2
    return cleaned, None


def verify_witness(witness_obj) -> dict:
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
            "exact_str": f"{frac.numerator}/{frac.denominator}",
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


def parse_witness_arg(raw: str) -> tuple[dict, dict]:
    """Parse --witness JSON string or file path and verify it before network submission."""
    stripped = raw.strip()
    if stripped.startswith("{"):
        text = stripped
    else:
        p = Path(raw).expanduser()
        if not p.is_file():
            raise Refusal("invalid-witness", fact=f"Witness must be inline JSON or an existing file: {raw}")
        try:
            text = p.read_text(encoding="utf-8")
        except (OSError, UnicodeDecodeError) as exc:
            raise Refusal("invalid-witness", fact=f"Failed to read witness file: {exc}") from None
    try:
        obj = json.loads(text)
    except ValueError as exc:
        raise Refusal("invalid-witness", fact=f"Malformed witness JSON: {exc}") from None
    verified = verify_witness(obj)
    if not verified.get("valid"):
        refused = verified.get("refused") or "invalid-witness"
        raise Refusal(refused, fact=str(verified.get("error", "invalid witness")))
    return obj, verified
