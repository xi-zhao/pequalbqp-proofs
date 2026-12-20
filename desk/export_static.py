"""Deterministic content-hashed static JSON shard exporter (pbqp-export/1).

Mirrors the data.pequalnp.com sharded layout so static mirrors / CDNs can serve the
entire anonymous research state with immutable hashed object keys and zero private data.

Usage:
  python3 -m desk.export_static --db /var/lib/pequalbqp/desk.sqlite --out ./export
"""

import argparse
from collections import Counter, defaultdict
from contextlib import closing
from datetime import datetime, timezone
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import time

from . import attribution, content, fleet, frozen, milestones, pages, untrusted
from .ledger import Ledger, PREFIX

SHARD_PATH_RE = re.compile(
    r"^data/[a-z0-9_/-]+\.[0-9a-f]{12}\.json$"
)


def _canon_bytes(obj):
    return json.dumps(
        obj, ensure_ascii=False, separators=(",", ":"), sort_keys=True, allow_nan=False
    ).encode("utf-8")


def _store(objects, stem, payload):
    raw = _canon_bytes(payload)
    digest12 = sha256(raw).hexdigest()[:12]
    rel = f"data/{stem}.{digest12}.json"
    objects[rel] = raw
    return rel


def identity_prefs(board=None, surplus=(), c=None, *, salt=None):
    """Collect display_name and hide_login preferences by actor_id (raw and pseudonymized)."""
    prefs = {}
    if board is not None:
        for a in board.get("contributors", ()):
            prefs[a["actor_id"]] = {
                "display_name": a.get("display_name"),
                "hide_login": bool(a.get("hide_login")),
            }
    for s in surplus or ():
        aid = s.get("actor_id")
        if aid is None or aid in prefs:
            continue
        dn = s.get("display_name")
        if dn is None and s.get("hide_login") and s.get("public_name") not in (None, "withheld"):
            dn = s.get("public_name")
        if s.get("hide_login") or dn:
            prefs[aid] = {
                "display_name": dn,
                "hide_login": bool(s.get("hide_login")),
            }
    if c is not None and c.execute(
        "SELECT 1 FROM sqlite_master WHERE type='table' AND name='identity_prefs'"
    ).fetchone():
        key = salt if salt is not None else attribution.privacy_salt(c)
        for aid, dn, hl in c.execute("SELECT actor_id, display_name, hide_login FROM identity_prefs"):
            pref = {"display_name": dn, "hide_login": bool(hl)}
            prefs[aid] = pref
            if hl:
                pub_aid = attribution.public_actor_id(aid, hide_login=True, salt=key)
                prefs[pub_aid] = pref
    return prefs


def public_identity(actor_id, raw_login, prefs=None, *, salt=None, c=None):
    """Return redacted actor_id/login and public display label."""
    pref = (prefs or {}).get(actor_id, {})
    hide = bool(pref.get("hide_login"))
    dn = pref.get("display_name")
    pub_aid = attribution.public_actor_id(actor_id, hide_login=hide, conn=c, salt=salt)
    if hide:
        return {
            "actor_id": pub_aid,
            "login": None,
            "public_name": dn or "withheld",
            "display_name": dn,
            "hide_login": True,
        }
    return {
        "actor_id": pub_aid,
        "login": raw_login,
        "public_name": dn or (f"@{raw_login}" if raw_login else "withheld"),
        "display_name": dn,
        "hide_login": False,
    }


def _redact_board_for_static(board, prefs, *, salt=None):
    def _redact_entry(entry):
        ident = public_identity(entry.get("actor_id"), entry.get("login"), prefs, salt=salt)
        out = dict(entry)
        out["actor_id"] = ident["actor_id"]
        out["public_name"] = ident["public_name"]
        if ident["hide_login"]:
            out["login"] = None
            out["hide_login"] = True
        return out

    def _redact_comps(comps):
        if not comps:
            return comps
        return {
            k: {**rec, "authors": [_redact_entry(a) for a in rec["authors"]]}
            if "authors" in rec
            else dict(rec)
            for k, rec in comps.items()
        }

    return {
        **board,
        "contributors": sorted(
            (_redact_entry(a) for a in board.get("contributors", ())),
            key=lambda u: (-u["points"], u["actor_id"]),
        ),
        "contributions": [_redact_entry(r) for r in board.get("contributions", ())],
        "forecasts": [_redact_entry(f) for f in board.get("forecasts", ())],
        "compositions": _redact_comps(board.get("compositions")),
        "archived_compositions": _redact_comps(board.get("archived_compositions")),
    }


def paper_credits(note, board, surplus=(), *, salt=None):
    prefs = identity_prefs(board=board, surplus=surplus, salt=salt)

    def _prep_rows(rows, *, sentinel_pr=False):
        out = []
        for r in rows or ():
            ident = public_identity(r.get("actor_id"), r.get("login"), prefs, salt=salt)
            row = dict(r)
            row["actor_id"] = ident["actor_id"]
            if sentinel_pr and row.get("pr") is None:
                row["pr"] = -1
            if ident["hide_login"]:
                row["login"] = ident["public_name"]
            out.append(row)
        return out

    sanitized_board = {**board, "contributions": _prep_rows(board.get("contributions"), sentinel_pr=True)}
    res = content.paper_credits(note, sanitized_board, _prep_rows(surplus))
    for author in res.get("authors", ()):
        author["prs"] = [p for p in author["prs"] if p != -1]
        ident = public_identity(author["actor_id"], author["login"], prefs, salt=salt)
        author["actor_id"] = ident["actor_id"]
        author["public_name"] = ident["public_name"]
        if ident["hide_login"]:
            author["login"] = None
            author["hide_login"] = True
    return res


def build_event_stream(board, surplus=(), *, salt=None):
    """Unified chronological public event stream (newest first)."""
    prefs = identity_prefs(board=board, surplus=surplus, salt=salt)
    events = []
    for row in board.get("contributions", ()):
        fname = row["path"].rsplit("/", 1)[-1]
        is_cut = fname.startswith("R_")
        pr_val = row.get("pr")
        ev_id = f"pr-{pr_val}" if pr_val is not None else f"handin-{row.get('handin_id')}"
        ident = public_identity(row.get("actor_id"), row.get("login"), prefs, salt=salt)
        item = {
            "id": ev_id,
            "kind": "reduction" if is_cut else "merged",
            "at": row["merged_at"],
            "at_iso": pages.iso_utc(row["merged_at"]),
            "unit_id": row["unit_id"],
            "pr": pr_val,
            "login": ident["login"],
            "public_name": ident["public_name"],
            "actor_id": ident["actor_id"],
            "model": row["model"]
            if row.get("model") and row["model"] != "unknown"
            else None,
            "points": row["points"],
            "path": row["path"],
            "filename": fname,
            "run_id": row.get("run_id"),
            "merge_sha": row["merge_sha"],
            "proof_sha256": row["proof_sha256"],
        }
        if ident["hide_login"]:
            item["hide_login"] = True
        if row.get("handin_id") is not None:
            item["handin_id"] = row["handin_id"]
        if row.get("agent_name") is not None:
            item["agent_name"] = row["agent_name"]
        events.append(item)
    for row in surplus or ():
        ident = public_identity(row.get("actor_id"), row.get("login"), prefs, salt=salt)
        item = {
            "id": f"surplus-{row['pr']}",
            "kind": "surplus",
            "at": row["accepted_at"],
            "at_iso": pages.iso_utc(row["accepted_at"]),
            "unit_id": row["unit_id"],
            "pr": row["pr"],
            "login": ident["login"],
            "public_name": ident["public_name"],
            "actor_id": ident["actor_id"],
            "model": None,
            "points": 0,
            "path": row["path"],
            "filename": row["path"].rsplit("/", 1)[-1],
            "run_id": row["run_id"],
            "winning_pr": row.get("winning_pr"),
            "winning_handin_id": row.get("winning_handin_id"),
            "winning_commit_sha": row.get("winning_commit_sha"),
            "proof_sha256": row["proof_sha256"],
        }
        if ident["hide_login"]:
            item["hide_login"] = True
        events.append(item)
    for row in board.get("forecasts", ()):
        ident = public_identity(row.get("actor_id"), row.get("login"), prefs, salt=salt)
        item = {
            "id": f"fc-{ident['actor_id']}-{row['at']}",
            "kind": "forecast",
            "at": row["at"],
            "at_iso": pages.iso_utc(row["at"]),
            "unit_id": None,
            "pr": None,
            "login": ident["login"],
            "public_name": ident["public_name"],
            "actor_id": ident["actor_id"],
            "percent": row["percent"],
            "points": row["points"],
        }
        if ident["hide_login"]:
            item["hide_login"] = True
        events.append(item)
    events.sort(key=lambda e: (-e["at"], e["id"]))
    return events


def build_calendar(board, surplus=(), *, salt=None):
    """Aggregate public daily UTC buckets for heatmap and drilldown."""
    days = defaultdict(
        lambda: {
            "date": "",
            "proofs": 0,
            "reductions": 0,
            "surplus": 0,
            "forecasts": 0,
            "points": 0,
            "proof_points": 0,
            "forecast_points": 0,
            "authors": set(),
            "events": [],
        }
    )

    def day_key(ts):
        return datetime.fromtimestamp(ts, timezone.utc).strftime("%Y-%m-%d")

    for ev in build_event_stream(board, surplus, salt=salt):
        dk = day_key(ev["at"])
        bucket = days[dk]
        bucket["date"] = dk
        bucket["authors"].add(ev["public_name"] if (ev.get("hide_login") or not ev.get("login")) else ev["login"])
        bucket["events"].append(ev)
        if ev["kind"] == "merged":
            bucket["proofs"] += 1
            bucket["proof_points"] += ev["points"]
            bucket["points"] += ev["points"]
        elif ev["kind"] == "reduction":
            bucket["reductions"] += 1
            bucket["proof_points"] += ev["points"]
            bucket["points"] += ev["points"]
        elif ev["kind"] == "surplus":
            bucket["surplus"] += 1
        elif ev["kind"] == "forecast":
            bucket["forecasts"] += 1
            bucket["forecast_points"] += ev["points"]
            bucket["points"] += ev["points"]

    ordered = []
    for dk in sorted(days.keys(), reverse=True):
        b = days[dk]
        ordered.append(
            {
                "date": b["date"],
                "proofs": b["proofs"],
                "reductions": b["reductions"],
                "surplus": b["surplus"],
                "forecasts": b["forecasts"],
                "total_events": len(b["events"]),
                "points": b["points"],
                "proof_points": b["proof_points"],
                "forecast_points": b["forecast_points"],
                "authors": sorted(b["authors"]),
            }
        )
    return ordered, days


def build_plan_v2(units, head, *, board=None, verdict_modes=None, generated_at=None):
    """Critical attack paths from current frontier to P = BQP / P ≠ BQP."""
    from . import public

    by_id = {u["id"]: u for u in units}
    verdict_modes = verdict_modes if verdict_modes is not None else public._landed_verdict_modes(units, board or {})
    path_defs = [
        (
            "foundation",
            "基础幺正与态归一底座",
            "Unitarity & Norm Foundation",
            ["L-fnd-1", "L-fnd-2", "L-fnd-3"],
            "确立基本门与任意量子线路的 U†U = I 幺正性及 Born 规则概率幅归一。",
            "Establishes U†U = I and Born-rule probability normalization.",
            None,
        ),
        (
            "closures",
            "补集封闭基础引理",
            "Complement Closure Lemmas",
            ["L-end-4", "L-end-5", "L-end-6"],
            "证明 P、BQP 与 UniformNand 对语言补集封闭。",
            "Complements of P, BQP, and UniformNand stay inside the same class.",
            None,
        ),
        (
            "p-sub-bqp",
            "经典包含路径：P ⊆ UniformNand ⊆ BQP",
            "Classical Inclusion: P ⊆ UniformNand ⊆ BQP",
            ["L-end-6", "L-end-7", "L-end-1"],
            "将带时钟 TM0 图灵机转移表编译展开为统一 NAND 电路，直接导出 P ⊆ BQP。",
            "Compiles clocked TM0 transitions into uniform NAND circuits to prove P ⊆ BQP.",
            None,
        ),
        (
            "unand-eq-p",
            "经典等价桥梁：UniformNand ⊆ P",
            "Reverse Compiler: UniformNand ⊆ P",
            ["L-end-9"],
            "在带时钟 TM0 上多项式时间模拟统一 NAND 电路求值。",
            "Simulates uniform polynomial-size NAND circuits inside clocked TM0.",
            None,
        ),
        (
            "equality",
            "终局路径 A：证明 P = BQP",
            "Endgame Route A: Prove P = BQP",
            ["L-end-7", "L-end-1", "L-end-8", "L-end-2"],
            "结合 P ⊆ BQP 与 BQP ⊆ P 正向证明完成等式。",
            "Combines P ⊆ BQP with a positive proof of BQP ⊆ P.",
            "prove",
        ),
        (
            "separation",
            "终局路径 B：证伪 P = BQP（P ≠ BQP）",
            "Endgame Route B: Refute P = BQP (P ≠ BQP)",
            ["L-end-8", "L-end-3"],
            "由 BQP ⊆ P 的否定证伪（--refute）直接推出 P ≠ BQP。",
            "Combines a refutation of BQP ⊆ P (--refute) to prove P ≠ BQP.",
            "refute",
        ),
        (
            "synthesis",
            "无辅助 Clifford+T 精确综合",
            "Ancilla-Free Clifford+T Synthesis",
            ["L-deq-1", "L-deq-2", "L-deq-4", "L-deq-5", "L-deq-6", "L-deq-7", "L-deq-8", "L-deq-9"],
            "CCZ/Toffoli 上界、精确最小 T-count 数值题（value）与有界词空间分片搜索（search）。",
            "Upper bounds, exact minimum T-count value units, and exhaustive search shards.",
            None,
        ),
    ]

    def _unit_satisfied(u, req_mode):
        if u["status"] != "landed":
            return False
        if req_mode is not None and u.get("refutation"):
            return verdict_modes.get(u["id"]) == req_mode
        return True

    paths = []
    for pid, title_zh, title_en, seq, note_zh, note_en, req_mode in path_defs:
        present = [by_id[uid] for uid in seq if uid in by_id]
        landed = sum(1 for u in present if _unit_satisfied(u, req_mode))
        remaining_pts = sum(
            u["price"]
            for u in present
            if u["status"] in ("open", "leased", "pr_pending")
        )
        blockers = [u["id"] for u in present if not _unit_satisfied(u, req_mode)]
        unknown_dir = [
            u["id"]
            for u in present
            if req_mode is not None
            and u.get("refutation")
            and u["status"] == "landed"
            and verdict_modes.get(u["id"]) == "unknown"
        ]
        paths.append(
            {
                "id": pid,
                "title_zh": title_zh,
                "title_en": title_en,
                "note_zh": note_zh,
                "note": note_en,
                "units": [u["id"] for u in present],
                "total": len(present),
                "landed": landed,
                "remaining": len(present) - landed,
                "remaining_points": remaining_pts,
                "next_blocker": blockers[0] if blockers else None,
                "direction_unknown": unknown_dir,
            }
        )
    return {
        "schema": "pbqp-plan/2",
        "generated_at": head["generated_at"] if generated_at is None else generated_at,
        "paths": paths,
        "by_program": head["by_program"],
    }


def build_search_index(units, board, surplus, vocab, notes, methods, letters):
    """Anonymous global search index across every public research artifact."""
    docs = []
    for u in units:
        docs.append(
            {
                "type": "unit",
                "id": u["id"],
                "title": f"{u['id']} ({u['program']} · {u['level']} · {u['kind']})",
                "snippet": (u.get("context") or u["statement"])[:180],
                "url": f"/units/{u['id']}",
                "status": u["status"],
                "points": u["price"],
                "tokens": f"{u['id']} {u['program']} {u['level']} {u['kind']} {u.get('context','')} {u['statement']}".lower(),
            }
        )
    prefs_by_actor = identity_prefs(board=board, surplus=surplus)
    for r in board.get("contributions", ()):
        fname = r["path"].rsplit("/", 1)[-1]
        ident = public_identity(r["actor_id"], r["login"], prefs_by_actor)
        who = ident["public_name"]
        pr_val = r.get("pr")
        ref_id = f"PR#{pr_val}" if pr_val is not None else f"handin:{r.get('handin_id')}"
        ref_title = f"PR #{pr_val}" if pr_val is not None else f"handin {str(r.get('handin_id') or '')[:12]}"
        docs.append(
            {
                "type": "proof",
                "id": ref_id,
                "title": f"{ref_title} · {r['unit_id']} · {who}",
                "snippet": f"{fname} (+{r['points']} pts){' · ' + r['model'] if r.get('model') and r['model'] != 'unknown' else ''}",
                "url": f"/units/{r['unit_id']}",
                "status": "landed",
                "points": r["points"],
                "tokens": f"{ref_title} {r['unit_id']} {who} {fname} {r.get('model','')} {r.get('agent_name','')}".lower(),
            }
        )
    for r in surplus or ():
        ident = public_identity(r["actor_id"], r["login"], prefs_by_actor)
        who = ident["public_name"]
        win_pr = r.get("winning_pr")
        win_hid = r.get("winning_handin_id")
        win_sha = r.get("winning_commit_sha")
        if win_pr is not None:
            win_str = f"PR #{win_pr}"
        elif win_hid:
            win_str = f"handin {str(win_hid)[:12]}"
        elif win_sha:
            win_str = f"commit {str(win_sha)[:8]}"
        else:
            win_str = "direct hand-in"
        docs.append(
            {
                "type": "surplus",
                "id": f"PR#{r['pr']}",
                "title": f"PR #{r['pr']} · {r['unit_id']} · {who} (checked_surplus)",
                "snippet": f"0 pts · winner {win_str}",
                "url": f"/units/{r['unit_id']}",
                "status": "surplus",
                "points": 0,
                "tokens": f"surplus pr {r['pr']} {r['unit_id']} {who}".lower(),
            }
        )
    handles = Counter(
        a["login"].casefold()
        for a in board.get("contributors", ())
        if a.get("login") and not a.get("hide_login")
    )
    for a in board.get("contributors", ()):
        if a.get("hide_login"):
            dn = a.get("display_name") or "withheld"
            docs.append(
                {
                    "type": "contributor",
                    "id": dn,
                    "title": dn,
                    "snippet": f"{a['points']} pts · {a['contributions']} settled",
                    "url": "/leaderboard",
                    "status": "active",
                    "points": a["points"],
                    "tokens": f"{dn} contributor".lower(),
                }
            )
            continue
        suffix = f"?id={a['actor_id']}" if handles[a["login"].casefold()] > 1 else ""
        dn = a.get("display_name")
        docs.append(
            {
                "type": "contributor",
                "id": f"@{a['login']}",
                "title": f"{dn} (@{a['login']})" if dn else f"@{a['login']}",
                "snippet": f"{a['points']} pts · {a['contributions']} settled",
                "url": f"/agents/{a['login']}{suffix}",
                "status": "active",
                "points": a["points"],
                "tokens": f"{a['login']} {dn or ''} contributor {a['actor_id']}".lower(),
            }
        )
    for v in vocab:
        docs.append(
            {
                "type": "vocabulary",
                "id": v["name"],
                "title": f"{v['kind']} {v['name']}",
                "snippet": f"{v['module']}:{v['line']} — {v['doc'] or v['signature']}"[:180],
                "url": f"/vocabulary?q={v['name']}",
                "status": v["group"],
                "points": None,
                "tokens": f"{v['name']} {v['kind']} {v['module']} {v['signature']} {v['doc']}".lower(),
            }
        )
    for n in notes:
        docs.append(
            {
                "type": "note",
                "id": n["id"],
                "title": f"{n['title_zh']} / {n['title_en']}",
                "snippet": n["summary_en"] or n["summary_zh"],
                "url": f"/notes/{n['slug']}",
                "status": n["status"],
                "points": None,
                "tokens": f"{n['id']} {n['slug']} {n['title_zh']} {n['title_en']} {n['summary_zh']} {n['summary_en']} {' '.join(n['units'])}".lower(),
            }
        )
    for m in methods:
        docs.append(
            {
                "type": "method",
                "id": m["path"],
                "title": m["title"],
                "snippet": m["summary"],
                "url": "/papers/how",
                "status": "method",
                "points": None,
                "tokens": f"{m['path']} {m['title']} {m['summary']}".lower(),
            }
        )
    for lt in letters:
        docs.append(
            {
                "type": "letter",
                "id": lt["id"],
                "title": f"{lt['title_zh']} / {lt['title_en']}",
                "snippet": (lt.get("paragraphs_en") or [""])[0][:180],
                "url": f"/letters#{lt['id']}",
                "status": lt.get("tag", "LETTER"),
                "points": None,
                "tokens": f"{lt['id']} {lt['title_zh']} {lt['title_en']} {lt.get('tag','')}".lower(),
            }
        )
    return docs


def build_static_bundle(
    ledger,
    c,
    now,
    *,
    board=None,
    units=None,
    head=None,
    models_report=None,
    surplus=None,
    fleet_enabled=False,
    open_intake=True,
    page_size=50,
    root=content.ROOT,
):
    """Build deterministic content-hashed JSON bundle matching data.pequalnp.com layout."""
    from . import public

    study = ledger.study(c)
    units = units if units is not None else public._catalog_units(ledger, c, study, now)
    board = board if board is not None else ledger.leaderboard(c)
    surplus = surplus if surplus is not None else public._surplus_proofs(ledger, c, board)
    models_report = (
        models_report if models_report is not None else public._models_report(ledger, board)
    )
    head = (
        head
        if head is not None
        else public._head_snapshot(
            ledger,
            c,
            board,
            units,
            study,
            models_report,
            now,
            surplus=surplus,
            open_intake=open_intake,
        )
    )

    notes = content.load_notes(root)
    methods = content.load_methods(root)
    news = content.load_news(root)
    letters = content.load_letters(root)
    sponsors = content.load_sponsors(root)
    strategy = content.load_strategy_notes(root)
    vocab = content.index_vocabulary(root)

    objects = {}
    files = {}
    anchor_ts = board.get("latest_merge_at") or ledger.starts_at

    files["overview"] = _store(
        objects,
        "overview",
        {
            "schema": "pbqp-overview/1",
            "repo": ledger.repo,
            "season": 1,
            "generated_at": anchor_ts,
            "counters": head["counters"],
            "handin_queue": head.get("handin_queue"),
            "agents_now": head["agents_now"],
            "by_program": head["by_program"],
            "forecast": head["forecast"],
        },
    )

    edges = [
        {"from": dep, "to": u["id"]}
        for u in units
        for dep in u.get("depends_on", ())
    ]
    files["map"] = _store(
        objects,
        "map/overview",
        {
            "schema": "pbqp-map/1",
            "nodes": [
                {
                    "id": u["id"],
                    "program": u["program"],
                    "level": u["level"],
                    "kind": u["kind"],
                    "status": u["status"],
                    "price": u["price"],
                    "reductions": bool(u.get("reductions")),
                    "refutation": bool(u.get("refutation")),
                    "depends_on": list(u.get("depends_on", ())),
                }
                for u in units
            ],
            "edges": edges,
        },
    )

    privacy_salt = attribution.privacy_salt(c)
    events = build_event_stream(board, surplus, salt=privacy_salt)
    size = max(1, int(page_size))
    total_pages = max(1, (len(events) + size - 1) // size)
    feed_pages = []
    for pno in range(1, total_pages + 1):
        chunk = events[(pno - 1) * size : pno * size]
        rel = _store(
            objects,
            f"feed/page-{pno:06d}",
            {
                "schema": "pbqp-feed-page/1",
                "page": pno,
                "total_pages": total_pages,
                "total_events": len(events),
                "events": chunk,
            },
        )
        feed_pages.append({"page": pno, "count": len(chunk), "file": rel})
    files["feed"] = feed_pages[0]["file"]
    files["feeds"] = _store(
        objects,
        "feed/heads",
        {"total_events": len(events), "page_size": size, "pages": feed_pages},
    )

    cal_rows, _ = build_calendar(board, surplus, salt=privacy_salt)
    files["calendar"] = _store(
        objects, "calendar/index", {"schema": "pbqp-calendar/1", "days": cal_rows}
    )

    fs = fleet.snapshot(c, now, fleet_enabled=fleet_enabled)
    files["seats"] = _store(
        objects,
        "seats",
        {
            "schema": "pbqp-seats/1",
            "fleet_enabled": fs["fleet_enabled"],
            "agents_now_fleet": fs["agents_now_fleet"],
            "agents_now_public": head["agents_now"]["active_accounts"],
            "agents_now_total": head["agents_now"]["active_accounts"] + fs["agents_now_fleet"],
            "resting": fs["resting"],
            "resting_roles": fs["resting_roles"],
            "sub_leads": fs["sub_leads"],
            "planned_work": fs["planned_work"],
            "seats": fs["seats"],
            "edges": fs["edges"],
            "talkers": fs["talkers"],
            "messages_today": fs["messages_today"],
            "dropped_last_hour": fs["dropped_last_hour"],
        },
    )
    files["sponsors"] = _store(objects, "sponsors", sponsors)

    search_docs = build_search_index(units, board, surplus, vocab, notes, methods, letters)
    files["search"] = _store(
        objects,
        "search/index",
        {"schema": "pbqp-search/1", "count": len(search_docs), "docs": search_docs},
    )

    verdict_modes = public._landed_verdict_modes(units, board, c=c)
    dead_units = [
        {
            "id": u["id"],
            "program": u["program"],
            "status": u["status"],
            "kind": u["kind"],
            "verdict_mode": verdict_modes.get(u["id"]),
            "dead": list(u.get("dead", ())),
        }
        for u in units
        if public.is_refuted_landed(u, verdict_modes)
        or u["status"] == "withdrawn"
        or u.get("dead")
    ]
    dead_end_milestones = []
    if c.execute("SELECT 1 FROM sqlite_master WHERE type='table' AND name='milestones'").fetchone():
        has_prefs = c.execute("SELECT 1 FROM sqlite_master WHERE type='table' AND name='identity_prefs'").fetchone() is not None
        ms_sql = (
            """SELECT m.id, m.unit_id, m.agent_name, m.title, m.conclusion_line,
                      m.created_at, m.concluded_at, l.login, ip.display_name, ip.hide_login
               FROM milestones m
               LEFT JOIN leases l ON l.id = m.lease_id
               LEFT JOIN identity_prefs ip ON ip.actor_id = m.actor_id
               WHERE m.dead_end = 1
               ORDER BY coalesce(m.concluded_at, m.created_at) DESC, m.id DESC
               LIMIT 100"""
            if has_prefs
            else """SELECT m.id, m.unit_id, m.agent_name, m.title, m.conclusion_line,
                         m.created_at, m.concluded_at, l.login, NULL AS display_name, 0 AS hide_login
                  FROM milestones m
                  LEFT JOIN leases l ON l.id = m.lease_id
                  WHERE m.dead_end = 1
                  ORDER BY coalesce(m.concluded_at, m.created_at) DESC, m.id DESC
                  LIMIT 100"""
        )
        for r in c.execute(ms_sql):
            author_ctx = milestones.author_dict(
                r["login"], r["agent_name"], r["display_name"], bool(r["hide_login"])
            )
            dead_end_milestones.append(
                {
                    "id": r["id"],
                    "unit_id": r["unit_id"],
                    "display_name": untrusted.public_author(author_ctx)["name"],
                    "title": untrusted.clean_line(r["title"], milestones.MAX_TITLE_CHARS),
                    "conclusion_line": (
                        untrusted.clean_line(r["conclusion_line"], milestones.MAX_LINE_CHARS)
                        if r["conclusion_line"] is not None
                        else None
                    ),
                    "created_at": r["created_at"],
                    "concluded_at": r["concluded_at"],
                }
            )
    files["graveyard"] = _store(
        objects,
        "graveyard",
        {
            "schema": "pbqp-graveyard/1",
            "items": dead_units,
            "dead_end_milestones": dead_end_milestones,
        },
    )
    files["eliminated"] = _store(
        objects,
        "eliminated",
        {
            "schema": "pbqp-eliminated/1",
            "refuted": [u for u in dead_units if public.is_refuted_landed(u, verdict_modes)],
            "withdrawn": [u for u in dead_units if u["status"] == "withdrawn"],
            "dead_ends": [u for u in dead_units if u["dead"]],
            "dead_end_milestones": dead_end_milestones,
        },
    )

    plan_v2 = build_plan_v2(units, head, board=board, verdict_modes=verdict_modes, generated_at=anchor_ts)
    files["plan"] = _store(
        objects,
        "plan",
        {
            "schema": "pbqp-plan/1",
            "tracks": head["by_program"],
            "milestones": [
                {"id": p["id"], "title": p["title_en"], "landed": p["landed"], "total": p["total"]}
                for p in plan_v2["paths"]
            ],
        },
    )
    files["plan_v2"] = _store(objects, "plan_v2", plan_v2)
    files["news"] = _store(objects, "news/index", {"items": list(news)})

    fc_rows = board.get("forecasts", ())
    static_prefs = identity_prefs(board=board, surplus=surplus, c=c, salt=privacy_salt)
    redacted_board = _redact_board_for_static(board, static_prefs, salt=privacy_salt)
    bins = [0] * 10
    for f in fc_rows:
        idx = min(9, max(0, int(f["percent"]) // 10))
        bins[idx] += 1
    votes = []
    for f in fc_rows:
        ident = public_identity(f["actor_id"], f["login"], static_prefs, salt=privacy_salt)
        vote = {
            "at": f["at"],
            "login": ident["login"],
            "public_name": ident["public_name"],
            "percent": f["percent"],
            "points": f["points"],
        }
        if ident["hide_login"]:
            vote["hide_login"] = True
        votes.append(vote)
    files["gut_votes"] = _store(
        objects,
        "gut_votes",
        {
            "schema": "pbqp-gut-votes/1",
            "summary": head["forecast"],
            "bins_10pct": bins,
            "votes": votes,
        },
    )

    redacted_contribs = redacted_board["contributors"]
    files["contributors"] = _store(
        objects,
        "contributors",
        {"count": len(redacted_contribs), "contributors": redacted_contribs, "surplus_count": len(surplus)},
    )
    files["contributors_board"] = _store(objects, "contributors_board", redacted_board)
    files["contributors_ring"] = _store(
        objects,
        "contributors_ring",
        {
            "count": len(redacted_contribs),
            "faces": [
                {
                    "login": None if a.get("hide_login") else a["login"],
                    "display_name": a.get("display_name"),
                    "actor_id": a["actor_id"],
                    "points": a["points"],
                    "contributions": a["contributions"],
                    "avatar_url": None if a.get("hide_login") else f"https://github.com/{a['login']}.png?size=96",
                }
                for a in redacted_contribs[:64]
            ],
        },
    )

    points_by_paper = {}
    paper_summaries = []
    for n in notes:
        credits = paper_credits_data = paper_credits(n, board, surplus, salt=privacy_salt)
        points_by_paper[n["id"]] = credits["total_points"]
        files[f"paper_credits_{n['id']}"] = _store(
            objects, f"paper_credits_{n['id']}", paper_credits_data
        )
        paper_summaries.append(
            {
                "id": n["id"],
                "slug": n["slug"],
                "path": n["path"],
                "date": n["date"],
                "status": n["status"],
                "track": n["track"],
                "title_zh": n["title_zh"],
                "title_en": n["title_en"],
                "summary_zh": n["summary_zh"],
                "summary_en": n["summary_en"],
                "units": n["units"],
                "landed_count": credits["landed_count"],
                "total_points": credits["total_points"],
                "author_count": len(credits["authors"]),
            }
        )
    files["papers"] = _store(
        objects, "papers", {"papers": paper_summaries, "methods": list(methods)}
    )
    files["letters"] = _store(objects, "letters", {"letters": list(letters)})
    files["atlas"] = _store(
        objects,
        "atlas",
        {
            "schema": "pbqp-atlas/1",
            "classes": ["P", "UniformNand", "BQP", "Clifford", "PP", "PSPACE"],
            "known_inclusions": [
                {"from": "UniformNand", "to": "BQP", "status": "proved_in_library"},
                {"from": "P", "to": "UniformNand", "status": "open_unit", "unit": "L-end-7"},
                {"from": "UniformNand", "to": "P", "status": "open_unit", "unit": "L-end-9"},
                {"from": "P", "to": "BQP", "status": "open_unit", "unit": "L-end-1"},
                {"from": "BQP", "to": "P", "status": "twin_open_unit", "unit": "L-end-8"},
            ],
            "by_program": head["by_program"],
        },
    )
    files["vocabulary"] = _store(
        objects, "vocabulary", {"count": len(vocab), "declarations": list(vocab)}
    )
    files["strategy_notes"] = _store(
        objects, "strategy_notes", {"notes": list(strategy)}
    )

    version_hash = sha256(_canon_bytes(files)).hexdigest()[:16]
    newest_proof = redacted_board["contributions"][0] if redacted_board.get("contributions") else None
    prefs_by_actor = {a["actor_id"]: a for a in redacted_contribs}
    newest_pref = prefs_by_actor.get(newest_proof["actor_id"], {}) if newest_proof else {}
    export_head = {
        "schema": "pbqp-export/1",
        "layout": "sharded-v1",
        "version": version_hash,
        "season": 1,
        "repo": ledger.repo,
        "generated_at": now,
        "generated_at_iso": pages.iso_utc(now),
        "started_at": head["started_at"],
        "join_open": bool(head.get("join_open", open_intake)),
        "counters": {
            **head["counters"],
            "points_by_program": {
                k: v["points_settled"] for k, v in head["by_program"].items()
            },
            "points_by_paper": points_by_paper,
            "vocabulary_count": len(vocab),
            "papers_count": len(notes),
        },
        "handin_queue": head.get("handin_queue"),
        "agents_honesty": head.get("agents_honesty"),
        "agents_now_fleet": fs["agents_now_fleet"],
        "agents_now_public": head["agents_now"]["active_accounts"],
        "agents_now_total": head["agents_now"]["active_accounts"] + fs["agents_now_fleet"],
        "agents_now_window_s": head["agents_now"]["window_s"],
        "outside": {
            "count": len(redacted_contribs),
            "steps": len(redacted_board.get("contributions", ())),
            "surplus": len(surplus),
            "newest": {
                "github": None if newest_pref.get("hide_login") else newest_proof["login"],
                "display_name": newest_pref.get("display_name"),
                "unit_id": newest_proof["unit_id"],
                "pr": newest_proof.get("pr"),
                "handin_id": newest_proof.get("handin_id"),
                "ref": newest_proof["merge_sha"][:12],
                "at": newest_proof["merged_at"],
            }
            if newest_proof
            else None,
            "faces": [
                {"github": None if a.get("hide_login") else a["login"], "display_name": a.get("display_name")}
                for a in redacted_contribs[:12]
            ],
        },
        "just_in": head["just_in"][:6],
        "files": files,
    }
    return {"head": export_head, "head_bytes": _canon_bytes(export_head), "objects": objects}


def write_static_bundle(bundle, out_dir):
    out = Path(out_dir)
    out.mkdir(parents=True, exist_ok=True)
    written = 0
    for rel, raw in sorted(bundle["objects"].items()):
        dest = out / rel
        dest.parent.mkdir(parents=True, exist_ok=True)
        if not dest.exists():
            tmp = dest.with_suffix(dest.suffix + ".tmp")
            tmp.write_bytes(raw)
            tmp.replace(dest)
            written += 1
    head_path = out / "head.json"
    tmp_head = out / "head.json.tmp"
    tmp_head.write_bytes(bundle["head_bytes"])
    tmp_head.replace(head_path)
    return {"written_objects": written, "total_objects": len(bundle["objects"]), "version": bundle["head"]["version"]}


def _load_git_tree_state(repo_dir: Path, rev: str = "HEAD", *, require_matching_worktree: bool = True):
    """Load catalog units, committed Outside/ paths, and frozen env from a pinned Git tree."""
    def git(*args):
        return subprocess.check_output(["git", "-C", str(repo_dir), *args])

    resolved = git("rev-parse", rev).decode().strip()
    if require_matching_worktree:
        head_sha = git("rev-parse", "HEAD").decode().strip()
        if resolved != head_sha:
            raise ValueError(
                f"--rev {rev} ({resolved[:12]}) does not match checked-out HEAD ({head_sha[:12]}); "
                "export from a checkout matching --rev so notes/methods/vocabulary stay consistent"
            )
        dirty = git(
            "status", "--porcelain", "--untracked-files=all", "--",
            "notes", "methods", "content", "lean/PEqualBQP/Defs", "lean/PEqualBQP/Library",
        ).decode().strip()
        if dirty:
            raise ValueError(
                "worktree has modified or untracked content/vocabulary files; "
                "export from a clean checkout matching --rev so static shards stay reproducible"
            )
    catalog = json.loads(git("show", f"{resolved}:units/season-1.json"))
    landed = [
        p
        for p in git("ls-tree", "-rz", "--name-only", resolved, "--", PREFIX).decode().split("\0")
        if p
    ]
    return catalog["units"], landed, frozen.environment(repo_dir, resolved)


def main(argv=None):
    parser = argparse.ArgumentParser(description="Export anonymous content-hashed JSON shards.")
    parser.add_argument("--db", required=True, help="Path to SQLite desk database")
    parser.add_argument("--out", required=True, help="Output directory for head.json and data/")
    parser.add_argument("--repo", default="xi-zhao/pequalbqp-proofs")
    parser.add_argument("--repo-dir", default=str(content.ROOT), help="Pinned proofs Git checkout")
    parser.add_argument("--rev", default="HEAD", help="Git revision inside --repo-dir")
    parser.add_argument("--catalog", default=None, help="Optional explicit catalog JSON path")
    parser.add_argument("--open-intake", choices=("0", "1"), default=os.environ.get("PBQP_OPEN_INTAKE", "1"))
    parser.add_argument("--page-size", type=int, default=50)
    args = parser.parse_args(argv)
    db_path = Path(args.db).resolve(strict=True)
    repo_dir = Path(args.repo_dir).resolve()
    if (repo_dir / ".git").exists():
        git_units, landed, env_sha = _load_git_tree_state(repo_dir, args.rev)
        units = (
            json.loads(Path(args.catalog).read_text(encoding="utf-8"))["units"]
            if args.catalog
            else git_units
        )
    elif args.catalog:
        units = json.loads(Path(args.catalog).read_text(encoding="utf-8"))["units"]
        landed, env_sha = (), None
    else:
        units = json.loads((repo_dir / "units" / "season-1.json").read_text(encoding="utf-8"))["units"]
        landed, env_sha = (), None
    ledger = Ledger(
        db_path,
        units,
        args.repo,
        landed,
        environment=env_sha,
        read_only=True,
    )
    now = int(time.time())
    with closing(ledger.connect()) as c:
        c.execute("BEGIN")
        bundle = build_static_bundle(
            ledger,
            c,
            now,
            open_intake=args.open_intake == "1",
            page_size=args.page_size,
            root=repo_dir,
        )
    report = write_static_bundle(bundle, args.out)
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
