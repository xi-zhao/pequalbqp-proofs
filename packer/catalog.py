"""Catalog loading, live Desk cut-slot inspection, and candidate ranking."""

from __future__ import annotations

from collections import defaultdict
import ipaddress
import json
from pathlib import Path
import re
from urllib.parse import urlsplit
from urllib.request import ProxyHandler, Request, build_opener

from .models import MAX_CUTS_PER_PARENT, UnitCandidate

OUTSIDE_DIR = Path("lean/PEqualBQP/Outside")
_SLOT_RE_TEMPLATE = r"^R_{slug}_([1-9][0-9]{{0,2}})\.lean$"
_PROGRAM_PRIORITY = {"end": 0, "sim": 1, "deq": 2, "sep": 3, "fnd": 4, "bar": 5}
_LEVEL_DEFAULT_PRICE = {"warmup": 20, "solid": 45, "hard": 140, "open": 420}


def unit_slug(unit_id: str) -> str:
    if not unit_id.startswith("L-"):
        raise ValueError(f"expected catalog unit id starting with 'L-', got {unit_id!r}")
    return unit_id[2:].replace("-", "_")


def reduction_paths(unit_id: str, slot: int) -> tuple[str, str]:
    if type(slot) is not int or not (1 <= slot <= 999):
        raise ValueError(f"reduction slot must be an integer in 1..999, got {slot!r}")
    stem = f"R_{unit_slug(unit_id)}_{slot}"
    module = f"PEqualBQP.Outside.{stem}"
    rel_path = (OUTSIDE_DIR / f"{stem}.lean").as_posix()
    return module, rel_path


def load_catalog(repo_root: Path) -> list[dict]:
    path = Path(repo_root) / "units" / "season-1.json"
    data = json.loads(path.read_text(encoding="utf-8"))
    units = data.get("units")
    if not isinstance(units, list):
        raise ValueError(f"invalid catalog at {path}: missing 'units' list")
    return units


def fetch_live_board(desk_url: str, *, timeout_s: float = 15.0) -> dict:
    """Read-only GET /desk/board from a configured Proof Desk service."""
    base = desk_url.rstrip("/")
    url = base + ("/board" if base.endswith("/desk") else "/desk/board")
    parsed = urlsplit(url)
    host = parsed.hostname or ""
    loopback = host == "localhost"
    try:
        loopback = loopback or ipaddress.ip_address(host).is_loopback
    except ValueError:
        pass
    handlers = [ProxyHandler({})] if loopback else []
    opener = build_opener(*handlers)
    req = Request(url, headers={"Accept": "application/json", "User-Agent": "PEqualBQP-Packer/1"})
    with opener.open(req, timeout=timeout_s) as resp:
        data = json.loads(resp.read().decode("utf-8"))
    if not isinstance(data, dict) or not isinstance(data.get("units"), list):
        raise ValueError(f"unexpected Desk /board payload from {url}")
    return data


def _local_slots_by_slug(repo_root: Path) -> dict[str, set[int]]:
    outside = Path(repo_root) / OUTSIDE_DIR
    slots: dict[str, set[int]] = defaultdict(set)
    if not outside.is_dir():
        return slots
    for path in outside.iterdir():
        if not path.is_file() or not path.name.startswith("R_") or not path.name.endswith(".lean"):
            continue
        match = re.fullmatch(r"R_([a-z0-9_]+)_([1-9][0-9]{0,2})\.lean", path.name)
        if match:
            slots[match.group(1)].add(int(match.group(2)))
    return slots


def _board_reduction_index(board: dict | None) -> tuple[dict[str, dict], dict[str, set[str]], dict[str, set[int]]]:
    by_id: dict[str, dict] = {}
    cut_paths: dict[str, set[str]] = defaultdict(set)
    cut_slots: dict[str, set[int]] = defaultdict(set)
    if not board:
        return by_id, cut_paths, cut_slots
    for row in board.get("units", ()):
        if not isinstance(row, dict) or not isinstance(row.get("id"), str):
            continue
        by_id[row["id"]] = row
        if row.get("program") == "reduction":
            for origin in row.get("origins") or ():
                if not isinstance(origin, dict):
                    continue
                parent = origin.get("parent")
                path = origin.get("path")
                if isinstance(parent, str) and isinstance(path, str):
                    cut_paths[parent].add(path)
                    m = re.search(r"_([1-9][0-9]{0,2})\.lean$", path)
                    if m:
                        cut_slots[parent].add(int(m.group(1)))
    return by_id, cut_paths, cut_slots


def _staged_slots_for_unit(out_dir: Path | None, unit_id: str) -> set[int]:
    if out_dir is None:
        return set()
    root = Path(out_dir)
    if not root.is_dir():
        return set()
    prefix = f"{unit_id}_slot"
    slots: set[int] = set()
    for entry in root.iterdir():
        if entry.is_dir() and entry.name.startswith(prefix):
            suffix = entry.name[len(prefix):]
            if suffix.isdigit():
                val = int(suffix)
                if 1 <= val <= 999:
                    slots.add(val)
    return slots


def next_free_slot(
    repo_root: Path,
    unit_id: str,
    *,
    board: dict | None = None,
    out_dir: Path | None = None,
) -> int:
    slug = unit_slug(unit_id)
    local = _local_slots_by_slug(repo_root).get(slug, set())
    _, _, remote_slots = _board_reduction_index(board)
    staged = _staged_slots_for_unit(out_dir, unit_id)
    used = local | remote_slots.get(unit_id, set()) | staged
    for n in range(1, 1000):
        if n not in used:
            return n
    raise RuntimeError(f"all 999 reduction slots for {unit_id} are occupied")


def list_reducible_candidates(
    repo_root: Path,
    *,
    desk_url: str | None = None,
    board: dict | None = None,
    offline: bool = False,
    program: str | None = None,
    include_landed: bool = False,
    hard_only: bool = False,
) -> list[UnitCandidate]:
    """List catalog units eligible for `--kind cut` reductions, ranked by impact."""
    catalog = load_catalog(repo_root)
    if board is None and not offline and desk_url:
        board = fetch_live_board(desk_url)
    by_id, remote_cut_paths, remote_slots = _board_reduction_index(board)
    local_slots = _local_slots_by_slug(repo_root)

    candidates: list[UnitCandidate] = []
    for raw in catalog:
        if raw.get("reductions") is not True or raw.get("kind") != "prove":
            continue
        if program and raw.get("program") != program:
            continue
        if hard_only and raw.get("level") not in ("hard", "open"):
            continue
        uid = raw["id"]
        slug = unit_slug(uid)
        live = by_id.get(uid, {})
        direct_local = (Path(repo_root) / OUTSIDE_DIR / f"L_{slug}.lean").is_file()
        status = str(live.get("status") or ("landed" if direct_local else "open"))
        if not include_landed and status == "landed":
            continue
        used_local = local_slots.get(slug, set())
        used_remote_slots = remote_slots.get(uid, set())
        existing_cuts = max(len(remote_cut_paths.get(uid, set())), len(used_remote_slots | used_local))
        slots_remaining = max(0, MAX_CUTS_PER_PARENT - existing_cuts)
        default_price = 0 if raw.get("practice_only") else _LEVEL_DEFAULT_PRICE.get(raw.get("level", "solid"), 45)
        price = int(live.get("price", default_price))
        candidates.append(
            UnitCandidate(
                id=uid,
                program=str(raw["program"]),
                level=str(raw["level"]),
                kind=str(raw["kind"]),
                statement=str(raw["statement"]),
                imports=tuple(raw.get("imports") or ("PEqualBQP.Defs",)),
                context=str(raw.get("context") or ""),
                sketch=str(raw.get("sketch") or ""),
                status=status,
                price=price,
                practice_only=bool(raw.get("practice_only", False)),
                existing_cuts=existing_cuts,
                slots_remaining=slots_remaining,
                local_slots_used=tuple(sorted(used_local | remote_slots.get(uid, set()))),
            )
        )

    candidates.sort(
        key=lambda c: (
            0 if c.slots_remaining > 0 else 1,
            _PROGRAM_PRIORITY.get(c.program, 99),
            -c.price,
            c.id,
        )
    )
    return candidates


def get_unit_candidate(
    repo_root: Path,
    unit_id: str,
    *,
    desk_url: str | None = None,
    board: dict | None = None,
    offline: bool = False,
) -> UnitCandidate:
    all_units = list_reducible_candidates(
        repo_root, desk_url=desk_url, board=board, offline=offline, include_landed=True
    )
    for item in all_units:
        if item.id == unit_id:
            return item
    raise ValueError(f"unit {unit_id!r} is not a reducible prove unit in units/season-1.json")
