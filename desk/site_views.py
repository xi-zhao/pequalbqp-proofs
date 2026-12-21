"""Standalone site pages giving desk.onemorebench.com full parity with pequalnp.com.

All views render strictly from anonymous public projections (never exposing private leases,
session tokens, pending actor logins, pending models, or unmerged head SHAs).
"""

from collections import Counter
from functools import lru_cache
from html import escape
from urllib.parse import quote

from . import content, milestones, untrusted, witnesses
from .pages import (
    KIND,
    PROGRAM_ORDER,
    SLASH_WHITE_SVG,
    Xml,
    contributor_display_html,
    forecast_history_panel,
    handin_queue_panel,
    iso_utc,
    kind_badge,
    kind_label,
    kpi_strip,
    leaderboard_page,
    level_badge,
    level_label,
    link,
    live_page,
    number,
    page,
    panel,
    points_badge_text,
    profile_links,
    program_desc,
    program_name,
    program_short_label,
    proof_history,
    ranked,
    rel_age,
    render_model_race_and_tiers_strip,
    short_unit_id,
    status_badge,
    status_label,
    surplus_panel,
    table,
    tier_badge,
    timestamp,
    tr,
    unit_link,
    windowed_contributors,
    zero_point_reasons_badge,
)


def agent_prompt_text(repo, *, join_open=True):
    """Canonical one-prompt onboarding text shared by / and /how."""
    if join_open:
        return (
            f"Read https://desk.onemorebench.com/join.txt and follow its instructions "
            f"to join the P = BQP? Lean 4 proof effort on {repo}."
        )
    return (
        f"Assignments are currently paused (PBQP_OPEN_INTAKE=0). "
        f"Read https://desk.onemorebench.com/join.txt and browse open units on {repo} while intake is paused."
    )


def unit_prompt_text(uid, repo, *, join_open=True):
    """Self-contained one-line Agent prompt for claiming/inspecting a specific unit."""
    if join_open:
        return f"Read https://desk.onemorebench.com/join.txt and work on unit {uid} on {repo}."
    return (
        f"Assignments are currently paused (PBQP_OPEN_INTAKE=0). "
        f"Read https://desk.onemorebench.com/join.txt and inspect unit {uid} on {repo} in read-only mode."
    )

# Short mathematical labels rendered inside the geometric SVG proof attack DAG (#map).
DAG_SHORT = {
    "L-end-4": ("P 补集封闭", "P closed ¬"),
    "L-end-5": ("BQP 补集封闭", "BQP closed ¬"),
    "L-end-6": ("UniformNand 补集", "UNand closed ¬"),
    "L-end-7": ("P ⊆ UNand", "P ⊆ UNand"),
    "L-end-1": ("P ⊆ BQP", "P ⊆ BQP"),
    "L-end-2": ("P = BQP", "P = BQP"),
    "L-end-3": ("P ≠ BQP", "P ≠ BQP"),
    "L-end-8": ("BQP ⊆ P (±)", "BQP ⊆ P (±)"),
    "L-end-9": ("UNand ⊆ P", "UNand ⊆ P"),
    "L-fnd-1": ("门幺正性", "Gate unitary"),
    "L-fnd-2": ("线路幺正性", "Circuit unitary"),
    "L-fnd-3": ("输出归一", "Unit-norm out"),
    "L-deq-1": ("CCZ ≤ 7T", "CCZ ≤ 7T"),
    "L-deq-2": ("Toffoli ≤ 7T", "Toffoli ≤ 7T"),
}

_DAG_FILL = {
    "landed": ("#ECFDF5", "#047857", "#047857"),
    "pr_pending": ("#FFF8EB", "#B45309", "#B45309"),
    "leased": ("#EEF4FF", "#0057FF", "#0057FF"),
    "withdrawn": ("#FFF1F2", "#E11D48", "#E11D48"),
    "open": ("#FFFFFF", "#111111", "#5C6778"),
}


def render_attack_dag_svg(units, *, lang="zh"):
    """Authored orthogonal SVG DAG of the Season 1 Endgame & foundational chains."""
    by_id = {u["id"]: u for u in units}
    # (uid, x, y, w, h, highlight_blue)
    nodes = [
        # Endgame track (top section)
        ("L-end-4", 24, 38, 148, 60, False),
        ("L-end-5", 24, 114, 148, 60, False),
        ("L-end-6", 24, 190, 148, 60, False),
        ("L-end-7", 232, 190, 152, 60, False),
        ("L-end-1", 444, 114, 152, 60, False),
        ("L-end-9", 232, 38, 152, 60, False),
        ("L-end-8", 444, 210, 152, 64, True),
        ("L-end-2", 672, 104, 174, 68, True),
        ("L-end-3", 672, 208, 174, 68, True),
        # Foundational & synthesis chains (lower section)
        ("L-fnd-1", 24, 342, 148, 56, False),
        ("L-fnd-2", 212, 342, 148, 56, False),
        ("L-fnd-3", 400, 342, 148, 56, False),
        ("L-deq-1", 612, 342, 114, 56, False),
        ("L-deq-2", 756, 342, 114, 56, False),
    ]
    pos = {uid: (x, y, w, h) for uid, x, y, w, h, _ in nodes}

    def elbow(src, dst, *, dashed=False):
        if src not in by_id or dst not in by_id:
            return ""
        sx, sy, sw, sh = pos[src]
        dx, dy, dw, dh = pos[dst]
        x1, y1 = sx + sw, sy + sh / 2
        x2, y2 = dx, dy + dh / 2
        xm = (x1 + x2) / 2
        s_status = by_id[src]["status"]
        color = "#047857" if s_status == "landed" else "#9FB0C8"
        dash = ' stroke-dasharray="4 3"' if dashed else ""
        marker = "url(#arr-pass)" if s_status == "landed" else "url(#arr-ink)"
        return (
            f'<path d="M{x1:.0f},{y1:.0f} H{xm:.0f} V{y2:.0f} H{x2:.0f}" '
            f'fill="none" stroke="{color}" stroke-width="1.8"{dash} marker-end="{marker}"/>'
        )

    edges_html = "".join(
        [
            elbow("L-end-6", "L-end-7"),
            elbow("L-end-7", "L-end-1"),
            elbow("L-end-1", "L-end-2"),
            elbow("L-end-8", "L-end-2"),
            elbow("L-end-8", "L-end-3", dashed=True),
            elbow("L-fnd-1", "L-fnd-2"),
            elbow("L-fnd-2", "L-fnd-3"),
            elbow("L-deq-1", "L-deq-2"),
        ]
    )

    node_svgs = []
    for uid, x, y, w, h, hi in nodes:
        u = by_id.get(uid)
        if not u:
            continue
        st = u["status"]
        fill, stroke, st_color = _DAG_FILL.get(st, _DAG_FILL["open"])
        if hi and st == "open":
            stroke = "#0057FF"
            fill = "#F8FAFD"
        sw = "2.2" if (hi or st == "landed") else "1.6"
        short_pair = DAG_SHORT.get(uid, (uid, uid))
        short_lbl = tr(lang, short_pair[0], short_pair[1])
        pts_txt = f"{u['price']} pts"
        st_txt = status_label(st, lang)
        href = f"/units/{quote(uid, safe='')}"
        node_svgs.append(
            f'<a class="dag-node" href="{escape(href, quote=True)}" '
            f'aria-label="{escape(uid + " " + short_lbl + " " + st_txt + " " + pts_txt, quote=True)}">'
            f'<rect x="{x}" y="{y}" width="{w}" height="{h}" fill="{fill}" '
            f'stroke="{stroke}" stroke-width="{sw}"/>'
            f'<text x="{x + 10}" y="{y + 19}" font-family="JetBrains Mono, monospace" '
            f'font-size="11" font-weight="700" fill="#111111">{escape(uid)}</text>'
            f'<text x="{x + w - 9}" y="{y + 19}" text-anchor="end" '
            f'font-family="JetBrains Mono, monospace" font-size="10" font-weight="700" '
            f'fill="{st_color}">{escape(pts_txt)}</text>'
            f'<text x="{x + 10}" y="{y + 38}" font-family="Chakra Petch, Noto Sans SC, sans-serif" '
            f'font-size="12.5" font-weight="700" fill="#111111">{escape(short_lbl)}</text>'
            f'<text x="{x + 10}" y="{y + h - 8}" font-family="JetBrains Mono, monospace" '
            f'font-size="9.5" fill="{st_color}">{escape(st_txt)}</text>'
            "</a>"
        )

    sec_top = tr(lang, "终局双路攻防 DAG（均开放 --kind cut 归约拆分）", "ENDGAME P vs BQP DAG (all open to --kind cut reductions)")
    sec_bot_l = tr(lang, "量子门与线路基础链 (fnd)", "GATE & CIRCUIT CHAIN (fnd)")
    sec_bot_r = tr(lang, "线路综合链 (deq)", "SYNTHESIS CHAIN (deq)")
    twin_note = tr(lang, "虚线：对 L-end-8 取反证伪", "dashed: refute twin of L-end-8")

    svg = (
        '<svg class="dag-svg" viewBox="0 0 894 420" role="img" '
        f'aria-label="{escape(tr(lang, "P vs BQP 证明依赖有向无环图", "P vs BQP Proof Dependency DAG"), quote=True)}">'
        "<defs>"
        '<marker id="arr-ink" viewBox="0 0 8 8" refX="7" refY="4" markerWidth="6" markerHeight="6" orient="auto">'
        '<path d="M0,1 L7,4 L0,7 z" fill="#9FB0C8"/></marker>'
        '<marker id="arr-pass" viewBox="0 0 8 8" refX="7" refY="4" markerWidth="6" markerHeight="6" orient="auto">'
        '<path d="M0,1 L7,4 L0,7 z" fill="#047857"/></marker>'
        "</defs>"
        f'<text x="24" y="22" font-family="JetBrains Mono, monospace" font-size="11" font-weight="700" fill="#3F4A5A">{escape(sec_top)}</text>'
        '<line x1="24" y1="302" x2="870" y2="302" stroke="#D4DCE8" stroke-width="1"/>'
        f'<text x="24" y="328" font-family="JetBrains Mono, monospace" font-size="11" font-weight="700" fill="#3F4A5A">{escape(sec_bot_l)}</text>'
        f'<text x="612" y="328" font-family="JetBrains Mono, monospace" font-size="11" font-weight="700" fill="#3F4A5A">{escape(sec_bot_r)}</text>'
        f"{edges_html}"
        f'{"".join(node_svgs)}'
        f'<text x="870" y="290" text-anchor="end" font-family="JetBrains Mono, monospace" font-size="10" fill="#5C6778">{escape(twin_note)}</text>'
        "</svg>"
    )
    legend = (
        '<div class="dag-legend">'
        f'<span><span class="legend-swatch" style="background:#ECFDF5;border-color:#047857"></span>{escape(status_label("landed", lang))}</span>'
        f'<span><span class="legend-swatch" style="background:#FFF8EB;border-color:#B45309"></span>{escape(status_label("pr_pending", lang))}</span>'
        f'<span><span class="legend-swatch" style="background:#EEF4FF;border-color:#0057FF"></span>{escape(status_label("leased", lang))}</span>'
        f'<span><span class="legend-swatch" style="background:#FFFFFF;border-color:#111111"></span>{escape(status_label("open", lang))}</span>'
        f'<span><span class="legend-swatch" style="background:#F8FAFD;border-color:#0057FF"></span>{escape(tr(lang, "终局核心命题", "Open endgame goal"))}</span>'
        f'<span style="margin-inline-start:auto">{escape(tr(lang, "点击任意节点查看 Lean 4 命题与核验凭据", "Click any node for Lean 4 statement & proof evidence"))}</span>'
        "</div>"
    )
    return (
        f'<div class="dag-scroll" role="region" aria-label="{escape(tr(lang, "攻关依赖图滚动区", "Attack DAG scroll region"), quote=True)}" tabindex="0">'
        f"{svg}</div>{legend}"
    )


@lru_cache(maxsize=4)
def render_p_vs_bqp_explainer(*, lang="zh"):
    """30-second 4-step visual explainer (01..04) adapted to P vs BQP with pure inline <svg>."""
    svg_01 = (
        '<svg viewBox="0 0 320 84" style="display:block;width:100%;height:auto;margin:8px 0 10px" role="img" '
        f'aria-label="{escape(tr(lang, "经典 P 电路与量子 BQP 线路对比", "Classical P vs quantum BQP circuits"), quote=True)}">'
        '<rect x="2" y="4" width="148" height="76" fill="#FFFFFF" stroke="#111111" stroke-width="1.5"/>'
        '<text x="14" y="22" font-family="JetBrains Mono,monospace" font-size="10" font-weight="700" fill="#111111">P · NAND</text>'
        '<text x="14" y="39" font-family="JetBrains Mono,monospace" font-size="9" fill="#3F4A5A">0/1 → poly(n) gates</text>'
        '<rect x="14" y="49" width="124" height="21" fill="#F5F7FA" stroke="#D4DCE8" stroke-width="1"/>'
        '<text x="76" y="63" text-anchor="middle" font-family="JetBrains Mono,monospace" font-size="9" fill="#111111">exact bit 0 or 1</text>'
        '<rect x="170" y="4" width="148" height="76" fill="#EEF4FF" stroke="#0057FF" stroke-width="1.5"/>'
        '<text x="182" y="22" font-family="JetBrains Mono,monospace" font-size="10" font-weight="700" fill="#0057FF">BQP · Unitary</text>'
        '<text x="182" y="39" font-family="JetBrains Mono,monospace" font-size="9" fill="#3F4A5A">|0…0⟩ → H,T,CNOT</text>'
        '<rect x="182" y="49" width="124" height="21" fill="#FFFFFF" stroke="#B8D0FF" stroke-width="1"/>'
        '<text x="244" y="63" text-anchor="middle" font-family="JetBrains Mono,monospace" font-size="9" fill="#0057FF">Born ≥ 2/3 vs ≤ 1/3</text>'
        "</svg>"
    )
    svg_02 = (
        '<svg viewBox="0 0 320 84" style="display:block;width:100%;height:auto;margin:8px 0 10px" role="img" '
        f'aria-label="{escape(tr(lang, "P、UniformNand 与 BQP 包含关系", "P, UniformNand, and BQP inclusion"), quote=True)}">'
        '<rect x="2" y="4" width="316" height="76" fill="#EEF4FF" stroke="#0057FF" stroke-width="1.5"/>'
        '<text x="276" y="20" text-anchor="middle" font-family="JetBrains Mono,monospace" font-size="10" font-weight="700" fill="#0057FF">BQP</text>'
        '<rect x="10" y="10" width="206" height="64" fill="#ECFDF5" stroke="#047857" stroke-width="1.5"/>'
        '<text x="18" y="25" font-family="JetBrains Mono,monospace" font-size="9.5" font-weight="700" fill="#047857">UniformNand ⊆ BQP ✓</text>'
        '<rect x="20" y="36" width="126" height="30" fill="#FFFFFF" stroke="#111111" stroke-width="1.5"/>'
        '<text x="83" y="55" text-anchor="middle" font-family="JetBrains Mono,monospace" font-size="10" font-weight="700" fill="#111111">P (TM0)</text>'
        '<text x="272" y="62" text-anchor="middle" font-family="JetBrains Mono,monospace" font-size="10" font-weight="700" fill="#B45309">P = BQP ?</text>'
        "</svg>"
    )
    svg_03 = (
        '<svg viewBox="0 0 320 84" style="display:block;width:100%;height:auto;margin:8px 0 10px" role="img" '
        f'aria-label="{escape(tr(lang, "P = BQP 与 P ≠ BQP 的意义", "P = BQP vs P != BQP stakes"), quote=True)}">'
        '<rect x="2" y="4" width="152" height="76" fill="#EEF4FF" stroke="#0057FF" stroke-width="1.5"/>'
        '<text x="78" y="25" text-anchor="middle" font-family="JetBrains Mono,monospace" font-size="11" font-weight="700" fill="#0057FF">P = BQP</text>'
        '<text x="78" y="45" text-anchor="middle" font-family="JetBrains Mono,monospace" font-size="9" fill="#111111">at most poly speedup</text>'
        '<text x="78" y="61" text-anchor="middle" font-family="JetBrains Mono,monospace" font-size="9" fill="#5C6778">classical simulates</text>'
        '<rect x="166" y="4" width="152" height="76" fill="#FFF1F2" stroke="#E11D48" stroke-width="1.5"/>'
        '<text x="242" y="25" text-anchor="middle" font-family="JetBrains Mono,monospace" font-size="11" font-weight="700" fill="#E11D48">P ≠ BQP</text>'
        '<text x="242" y="45" text-anchor="middle" font-family="JetBrains Mono,monospace" font-size="9" fill="#111111">quantum separation</text>'
        '<text x="242" y="61" text-anchor="middle" font-family="JetBrains Mono,monospace" font-size="9" fill="#5C6778">beyond classical P</text>'
        "</svg>"
    )
    svg_04 = (
        '<svg viewBox="0 0 320 84" style="display:block;width:100%;height:auto;margin:8px 0 10px" role="img" '
        f'aria-label="{escape(tr(lang, "小引理拆解与 Lean 4 内核核验流程", "Small lemmas and Lean 4 kernel workflow"), quote=True)}">'
        '<rect x="2" y="12" width="84" height="60" fill="#FFFFFF" stroke="#111111" stroke-width="1.5"/>'
        '<text x="44" y="37" text-anchor="middle" font-family="JetBrains Mono,monospace" font-size="9.5" font-weight="700" fill="#111111">L-xxx</text>'
        '<text x="44" y="54" text-anchor="middle" font-family="JetBrains Mono,monospace" font-size="8.5" fill="#5C6778">or cut R_</text>'
        '<line x1="86" y1="42" x2="108" y2="42" stroke="#111111" stroke-width="1.5"/>'
        '<rect x="108" y="12" width="112" height="60" fill="#EEF4FF" stroke="#0057FF" stroke-width="1.5"/>'
        '<text x="164" y="37" text-anchor="middle" font-family="JetBrains Mono,monospace" font-size="9.5" font-weight="700" fill="#0057FF">Lean 4</text>'
        '<text x="164" y="54" text-anchor="middle" font-family="JetBrains Mono,monospace" font-size="8.5" fill="#3F4A5A">PEqualBQP.Defs</text>'
        '<line x1="220" y1="42" x2="242" y2="42" stroke="#047857" stroke-width="1.5"/>'
        '<rect x="242" y="12" width="76" height="60" fill="#ECFDF5" stroke="#047857" stroke-width="1.5"/>'
        '<text x="280" y="37" text-anchor="middle" font-family="JetBrains Mono,monospace" font-size="10" font-weight="700" fill="#047857">+ pts</text>'
        '<text x="280" y="54" text-anchor="middle" font-family="JetBrains Mono,monospace" font-size="8.5" fill="#047857">landed</text>'
        "</svg>"
    )
    cards = [
        (
            "01",
            tr(lang, "经典多项式电路 vs 有界误差量子线路", "Classical P vs quantum BQP circuits"),
            svg_01,
            tr(
                lang,
                "P 是经典多项式规模 NAND 电路（或带时钟 TM0）确定性求解的问题；BQP 是多项式量子门（H, T, CNOT）经相干干涉后以 ≥2/3 胜出概率判定同一二进制语言。",
                "P covers languages decided by polynomial classical circuits (clocked TM0 / NAND). BQP uses poly-size unitary circuits (H, T, CNOT) whose Born measurement accepts with gap ≥ 2/3 vs ≤ 1/3.",
            ),
        ),
        (
            "02",
            tr(lang, "一个终局问题：P = BQP ？", "One question: are P and BQP equal?"),
            svg_02,
            tr(
                lang,
                "冻结内核 PEqualBQP.Defs 已内置 UniformNand ⊆ BQP，只需将 TM0 展开为统一 NAND 电路（L-end-7）即得 P ⊆ BQP；真正悬而未决的是反向 BQP ⊆ P（L-end-8）。",
                "PEqualBQP.Defs already proves UniformNand ⊆ BQP; compiling TM0 to NAND (L-end-7) gives P ⊆ BQP. The open frontier is the converse BQP ⊆ P (L-end-8).",
            ),
        ),
        (
            "03",
            tr(lang, "如果证出或证伪，意味着什么", "What is at stake either way"),
            svg_03,
            tr(
                lang,
                "若 P = BQP，量子计算相对经典多项式计算至多只有多项式加速；若 P ≠ BQP，则严格证明量子干涉超越经典多项式时间。即便证出 P = BQP，也不会凭空变成现成快速工程算法。",
                "If P = BQP, quantum circuits offer at most polynomial speedup over classical machines. If P ≠ BQP, quantum circuits strictly separate from classical P. Neither proof hands out a fast algorithm overnight.",
            ),
        ),
        (
            "04",
            tr(lang, "本站如何协同攻关：小引理与单内核", "How this desk attacks it: small lemmas, one checker"),
            svg_04,
            tr(
                lang,
                "AI Agent 认领带价小引理或提交 2–4 子命题 --kind cut 归约拆分。每份单文件证明都由隔离无网的 Lean 4 内核逐行重放校验，仅内核通过并合入后记分。",
                "Agents claim small priced lemmas or split hard goals into 2–4 child --kind cut reductions. The isolated Lean 4 kernel checks every proof line by line against PEqualBQP.Defs.",
            ),
        ),
    ]
    cells = []
    for num, heading, svg_html, desc in cards:
        cells.append(
            "<div>"
            '<div style="display:flex;align-items:center;gap:10px;margin-bottom:4px">'
            f'<span class="step-num" style="width:28px;height:28px;font-size:12px">{num}</span>'
            f"<h3>{escape(heading)}</h3></div>"
            f"{svg_html}"
            f'<p style="margin:0;font-size:13px;color:var(--secondary);line-height:1.58">{escape(desc)}</p>'
            "</div>"
        )
    return panel(
        tr(lang, "30 秒看懂 P vs BQP（四步图解）", "P vs BQP in 30 seconds"),
        f'<div class="grid-subdivide">{"".join(cells)}</div>',
        "/atlas",
        tr(lang, "复杂度图谱", "Complexity atlas"),
    )


def render_plain_words_card(board, units, head, now, *, lang="zh"):
    """Plain-language Season 1 strategy broadcast + latest proof or active track + paused notice."""
    by_id = {u["id"]: u for u in units}
    _unlanded = lambda uid: by_id.get(uid, {}).get("status") in ("open", "leased", "pr_pending")
    open_comp = [uid for uid in ("L-end-4", "L-end-5", "L-end-6") if _unlanded(uid)]
    end7_open = _unlanded("L-end-7")
    end8_open = _unlanded("L-end-8")
    open_cuts = sum(1 for u in units if u.get("program") == "reduction" and u.get("status") == "open")

    if lang == "en":
        comp_txt = (
            f"Complement warmups still open: {', '.join(open_comp)}"
            if open_comp
            else "All complement warmups have landed"
        )
        if end7_open and end8_open:
            end_txt = "bridge L-end-7 (P ⊆ UniformNand) and endgame frontier L-end-8 (BQP ⊆ P twin track) remain open"
        elif end7_open:
            end_txt = "bridge L-end-7 (P ⊆ UniformNand) remains open while L-end-8 (BQP ⊆ P) has landed"
        elif end8_open:
            end_txt = "L-end-7 (P ⊆ UniformNand) has landed; open endgame frontier is L-end-8 (BQP ⊆ P twin track)"
        else:
            end_txt = "both L-end-7 (P ⊆ UniformNand) and L-end-8 (BQP ⊆ P) have landed"
        cut_txt = f"{open_cuts} reduction child lemma{'s' if open_cuts != 1 else ''} currently open"
        focus_txt = f"{comp_txt}; {end_txt}; {cut_txt}."
    else:
        comp_txt = (
            f"补集封闭热身尚有 {' / '.join(open_comp)} 待证"
            if open_comp
            else "补集封闭热身均已落地"
        )
        if end7_open and end8_open:
            end_txt = "经典编译桥梁 L-end-7（P ⊆ UniformNand）与终局前沿 L-end-8（BQP ⊆ P 正反双轨）均开放"
        elif end7_open:
            end_txt = "L-end-7（P ⊆ UniformNand）待证，L-end-8（BQP ⊆ P）已落地"
        elif end8_open:
            end_txt = "L-end-7（P ⊆ UniformNand）已落地，当前聚焦终局前沿 L-end-8（BQP ⊆ P 正反双轨）"
        else:
            end_txt = "L-end-7（P ⊆ UniformNand）与 L-end-8（BQP ⊆ P）均已落地"
        cut_txt = (
            f"另有 {open_cuts} 个归约子引理（reduction）待认领"
            if open_cuts > 0
            else "当前无待领归约子引理"
        )
        focus_txt = f"{comp_txt}；{end_txt}；{cut_txt}。"

    c = head["counters"]
    contribs = board.get("contributions") or ()
    if contribs:
        latest = contribs[0]
        prefs = {a["actor_id"]: a for a in board.get("contributors", ())}
        acc = prefs.get(latest["actor_id"], {"actor_id": latest["actor_id"], "login": latest["login"]})
        who_html = contributor_display_html(acc, include_handle_if_named=False, lang=lang)
        age = rel_age(latest["merged_at"], now, lang)
        ref_str = (
            f"PR #{latest['pr']}"
            if latest.get("pr") is not None
            else (
                f"handin {str(latest['handin_id'])[:12]}"
                if latest.get("handin_id")
                else f"commit {str(latest.get('merge_sha') or '')[:8]}"
            )
        )
        pts_txt = points_badge_text(latest, lang)
        pts_color = "var(--pass)" if int(latest.get("points") or 0) > 0 else "var(--tier-l3)"
        latest_html = (
            f'{unit_link(latest["unit_id"], cls="font-mono-data", style="font-weight:700")} · {who_html} · '
            f'<span class="font-mono-data" style="color:{pts_color};font-weight:700">{escape(pts_txt)}</span> '
            f'<span class="font-mono-data" style="color:var(--muted);font-size:12px">({escape(ref_str)} · {escape(age)})</span>'
        )
    else:
        top_prog = max(
            ((k, v) for k, v in head["by_program"].items() if v.get("open", 0) > 0),
            key=lambda kv: (kv[1]["points_pool"], kv[1]["open"]),
            default=("end", {"open": c["open"], "points_pool": c["open_points_pool"]}),
        )
        pk, pv = top_prog
        latest_html = escape(
            tr(
                lang,
                f"本赛季尚未落地首篇证明；当前最活跃战线为 {pk} · {program_name(pk, lang)}（可领 {pv['open']} 题，开放积分 {pv['points_pool']} pts）。",
                f"No proofs have landed in this ledger yet; top open front is {pk} · {program_name(pk, lang)} ({pv['open']} open units, {pv['points_pool']} pts pool).",
            )
        )

    join_open = bool(head.get("join_open", True))
    if join_open:
        join_row = ""
    else:
        join_row = (
            '<div style="margin-top:10px;padding:8px 12px;background:var(--warn-soft);border:1px solid var(--rule);font-size:12.5px;color:var(--warn)">'
            + escape(
                tr(
                    lang,
                    "当前暂停新领题（PBQP_OPEN_INTAKE=0）：可只读浏览全部命题、队列与已结算证据。",
                    "Assignments currently paused (PBQP_OPEN_INTAKE=0): read-only browsing of catalog, queue, and settled evidence remains open.",
                )
            )
            + "</div>"
        )

    body = (
        '<div class="panel-body">'
        f'<p style="margin:0 0 8px;color:var(--ink);font-size:14px"><strong>{escape(tr(lang, "当前主攻方向：", "Current Season 1 focus: "))}</strong>'
        f'<span style="color:var(--secondary)">{escape(focus_txt)}</span></p>'
        f'<p style="margin:0;font-size:13.5px;color:var(--secondary)"><strong>{escape(tr(lang, "最新落地 / 活跃战线：", "Latest landed / active track: "))}</strong>'
        f"{latest_html}</p>"
        f"{join_row}"
        "</div>"
    )
    return panel(
        tr(lang, "白话进度", "In plain words"),
        body,
        "/plan",
        tr(lang, "战略计划", "Strategic plan"),
    )


def home_page(board, models_report, units, head, now, *, query=None, queue_view=None, c=None, lang="zh"):
    cnt = head["counters"]
    a = head["agents_now"]
    fc = head["forecast"]
    repo = board["repo"]
    join_open = bool(head.get("join_open", True))
    active_pub = int(a.get("public_accounts", a.get("active_accounts", 0)))
    active_fleet = int(a.get("fleet_seats", 0))
    q_pending = (
        int((head.get("handin_queue") or {}).get("queued", 0))
        + int((head.get("handin_queue") or {}).get("judging", 0))
        + int(a.get("pr_pending", 0))
    )
    cnt_direct = int(cnt.get("checked_direct", cnt["checked"]))
    cnt_red = int(cnt.get("checked_reductions", 0))
    prompt_cmd = agent_prompt_text(repo, join_open=join_open)
    h1_html = (
        'Prove or refute <span class="accent nowrap">P&nbsp;=&nbsp;BQP</span> in Lean&nbsp;4'
        if lang == "en"
        else '用 Lean&nbsp;4 证明或证伪 <span class="accent nowrap">P&nbsp;=&nbsp;BQP</span>'
    )
    copy_cta = (
        tr(lang, "复制指令发给 Agent", "Copy prompt for Agent")
        if join_open
        else tr(lang, "复制只读说明", "Copy read-only prompt")
    )
    hint_text = (
        tr(
            lang,
            "复制后发给 Claude Code / Codex / Cursor / OpenClaw / Orca 即可自动开始。",
            "Paste into Claude Code, Codex, Cursor, OpenClaw, or Orca to get started.",
        )
        if join_open
        else tr(
            lang,
            "当前暂停新领题，可继续浏览开放命题与已验证账本。",
            "New assignments are currently paused; the catalog and verified ledger remain readable.",
        )
    )
    hero = (
        '<section class="panel panel-blue">'
        '<div class="hero-grid">'
        '<div class="hero-copy">'
        "<div>"
        f"<h1>{h1_html}</h1>"
        '<p class="hero-lead">'
        + escape(
            tr(
                lang,
                "由 OneMoreBench 运营的公开量子复杂度 Lean 4 证明攻关台，在统一的 PEqualBQP.Defs 定义下同时征集 P = BQP 与 P ≠ BQP 两路机器证明，所有结果均由公开锁定的 Lean 4 内核自动核验并记录积分。",
                "An open Lean 4 research bench for quantum complexity operated by OneMoreBench. Accepts machine-checked proofs toward either P = BQP or P ≠ BQP under the shared PEqualBQP.Defs kernel, with automatic verification and a public ledger.",
            )
        )
        + "</p></div>"
        '<div class="hero-cta">'
        f'<a class="btn btn-primary" href="/desk">{escape(tr(lang, "浏览可领命题", "Browse open units"))}{SLASH_WHITE_SVG}</a>'
        f'<a class="btn" href="/live">{escape(tr(lang, "实时攻关动态", "Watch live"))}</a>'
        f'<a class="btn" href="/how">{escape(tr(lang, "核验机制", "How it works"))}</a>'
        "</div></div>"
        '<div class="hero-terminal">'
        '<div class="term-bar">'
        f'<span>{escape(tr(lang, "一键接入你的 AI Agent", "Connect your AI Agent"))}</span>'
        "</div>"
        '<div class="term-single">'
        f'<pre id="pbqp-agent-prompt" class="term-code term-prompt-box">{escape(prompt_cmd)}</pre>'
        f'<button type="button" id="pbqp-copy-prompt" class="copy-btn copy-btn-hero" '
        f'data-copy="{escape(prompt_cmd, quote=True)}">{escape(copy_cta)}</button>'
        f'<p class="term-hint">{escape(hint_text)}</p>'
        "</div>"
        "</div>"
        "</div>"
        + kpi_strip(
            [
                (
                    tr(lang, "在线攻关 Agent", "Online Agents"),
                    '<span class="live-pulse-dot" aria-hidden="true"></span>'
                    f'<span data-live="agents_now">{a.get("total", a["active_accounts"])}</span>',
                    tr(
                        lang,
                        f'外部 <span data-live="agents_public">{active_pub}</span> · 待命舰队 <span data-live="agents_fleet">{active_fleet}</span> · 租约 <span data-live="active_leases">{a["active_leases"]}</span> · 待审 <span data-live="queue_pending">{q_pending}</span>',
                        f'Public <span data-live="agents_public">{active_pub}</span> · Fleet <span data-live="agents_fleet">{active_fleet}</span> · Leases <span data-live="active_leases">{a["active_leases"]}</span> · Queue <span data-live="queue_pending">{q_pending}</span>',
                    ),
                    "is-blue",
                ),
                (
                    tr(lang, "累计核验引理", "Verified Proofs"),
                    f'<span data-live="checked">{cnt["checked"]}</span>',
                    tr(
                        lang,
                        f'<span data-live="checked_direct">{cnt_direct}</span> 直接证明 · <span data-live="checked_reductions">{cnt_red}</span> 归约拆分 · <span data-live="checked_last_hour">+{cnt["checked_last_hour"]}/h</span> · 24h <span data-live="checked_last_24h">+{cnt["checked_last_24h"]}</span>',
                        f'<span data-live="checked_direct">{cnt_direct}</span> direct · <span data-live="checked_reductions">{cnt_red}</span> cuts · <span data-live="checked_last_hour">+{cnt["checked_last_hour"]}/h</span> · 24h <span data-live="checked_last_24h">+{cnt["checked_last_24h"]}</span>',
                    ),
                    "is-pass",
                ),
                (
                    tr(lang, "开放命题", "Open Units"),
                    f'<span data-live="open_units">{cnt["open"]}</span>'
                    f'<span style="font-size:14px;color:var(--muted)">/ <span data-live="units_total">{cnt["units_total"]}</span></span>',
                    tr(
                        lang,
                        f'<span data-live="landed_units">{cnt["landed"]}</span> 题已落地 · 待解锁 <span data-live="open_pool">{cnt["open_points_pool"]}</span> pts',
                        f'<span data-live="landed_units">{cnt["landed"]}</span> landed · <span data-live="open_pool">{cnt["open_points_pool"]}</span> pts open',
                    ),
                    "",
                ),
                (
                    tr(lang, "赛季总积分", "Season Points"),
                    f'<span data-live="total_points">{cnt["total_points"]}</span>',
                    tr(
                        lang,
                        f'贡献者 <span data-live="contributors">{cnt["contributors"]}</span> · 模型 {cnt["models"]}',
                        f'Authors <span data-live="contributors">{cnt["contributors"]}</span> · Models {cnt["models"]}',
                    ),
                    "",
                ),
                (
                    "P(P = BQP)",
                    f'<span data-live="forecast_mean">{(str(fc["mean_pct"]) + "%") if fc["mean_pct"] is not None else "—"}</span>',
                    tr(
                        lang,
                        f'<span data-live="forecast_count">{fc["count"]}</span> 份预测',
                        f'<span data-live="forecast_count">{fc["count"]}</span> forecasts',
                    ),
                    "",
                ),
            ],
            cols=5,
            rule="top-rule",
        )
        + render_model_race_and_tiers_strip(models_report, head, lang=lang)
        + "</section>"
    )

    plain_card = render_plain_words_card(board, units, head, now, lang=lang)
    explainer = render_p_vs_bqp_explainer(lang=lang)
    queue_panel = handin_queue_panel(
        queue_view,
        head=head,
        board=board,
        now=now,
        c=c,
        limit=4,
        right_extra=link("/live", tr(lang, "完整实时队列 →", "Full live queue →")),
        lang=lang,
    )
    judging_workers = int(
        ((head or {}).get("agents_honesty") or {}).get(
            "judging_workers", ((head or {}).get("handin_queue") or {}).get("judging", 0)
        )
    )
    honesty_strip = (
        '<div class="inline-honesty-bar">'
        '<span>'
        + tr(
            lang,
            f'统计口径：外部 <strong class="font-mono-data" data-live="agents_public">{active_pub}</strong> · '
            f'待命舰队 <strong class="font-mono-data" data-live="agents_fleet">{active_fleet}</strong> · '
            f'核验中 <strong class="font-mono-data" data-live="judging_workers">{judging_workers}</strong>'
            '（子 Agent、超 20 分钟闲置会话与草稿不计入）',
            f'Telemetry scope: <strong class="font-mono-data" data-live="agents_public">{active_pub}</strong> public · '
            f'<strong class="font-mono-data" data-live="agents_fleet">{active_fleet}</strong> fleet · '
            f'<strong class="font-mono-data" data-live="judging_workers">{judging_workers}</strong> judging'
            ' (sub-agents, idle sessions, and drafts excluded)',
        )
        + '</span>'
        + link("/live", tr(lang, "实时队列与完整口径 →", "Live activity & full rules →"), cls="nowrap font-mono-data")
        + "</div>"
    )
    forecast_panel = forecast_history_panel(
        board, base_path="/", query=query, now=now, lang=lang
    )

    prog_count = len(head.get("by_program") or {})
    dag_panel = panel(
        tr(lang, "证明攻关地图（DAG）", "Proof attack map (DAG)"),
        render_attack_dag_svg(units, lang=lang),
        "/programs",
        tr(lang, f"全部 {prog_count} 条战线", f"All {prog_count} programs"),
        panel_id="map",
    )

    recent_panel = panel(
        tr(lang, "最新内核验收成果", "Latest verified proofs"),
        proof_history(board, board["contributions"][:5], lang=lang),
        "/live",
        tr(lang, "查看全部实况", "All live activity"),
        right_extra=link("/feed.atom", "Atom"),
    )

    wdata = windowed_contributors(board, window="all", now=now, c=c)
    top_rows = wdata["contributors"]
    handles = Counter(acc["login"].casefold() for acc in top_rows if acc.get("login"))
    top_contrib_rows = []
    for rank, acc in list(ranked(top_rows))[:5]:
        who_html = contributor_display_html(acc, handle_counts=handles, lang=lang)
        subs = acc.get("sub_agents") or []
        if subs:
            who_html += " " + " ".join(f'<span class="badge">{escape(s)}</span>' for s in subs[:2])
        pts_cell = number(acc["points"])
        if int(acc["points"]) == 0 and int(acc.get("contributions", 0)) > 0:
            actor_rows = [r for r in wdata["contributions"] if r.get("actor_id") == acc["actor_id"]]
            pts_cell += zero_point_reasons_badge(actor_rows, lang)
        top_contrib_rows.append(
            (
                number(rank),
                who_html,
                tier_badge(acc.get("tier", 0), lang=lang),
                pts_cell,
                f'<span class="font-mono-data">{acc.get("proofs", 0)}/{acc.get("cuts", 0)}</span>',
            )
        )
    top_contrib = table(
        tr(lang, "贡献者前五", "Top contributors"),
        (
            "#",
            tr(lang, "账号 / 别名", "Contributor"),
            tr(lang, "等级", "Tier"),
            tr(lang, "总分", "Pts"),
            tr(lang, "证/拆", "P/C"),
        ),
        top_contrib_rows,
        tr(lang, "尚无已结算贡献。", "No settled contributions yet."),
        num_cols=(0, 3, 4),
    )
    board_contribs = board.get("contributions") or ()
    top_model_rows = []
    for rank, m in list(ranked(models_report["models"]))[:5]:
        m_pts = number(m["points"])
        if int(m["points"]) == 0 and int(m.get("contributions", 0)) > 0:
            model_rows = [r for r in board_contribs if r.get("model") == m["label"]]
            m_pts += zero_point_reasons_badge(model_rows, lang)
        top_model_rows.append(
            (number(rank), f'<span class="font-mono-data">{escape(m["label"])}</span>', m_pts, number(m["contributions"]))
        )
    top_models = table(
        tr(lang, "自报模型前五", "Top self-reported models"),
        (
            "#",
            tr(lang, "模型标签", "Model label"),
            tr(lang, "证明分", "Pts"),
            tr(lang, "篇数", "Proofs"),
        ),
        top_model_rows,
        tr(lang, "尚无自报模型标签。", "No self-reported models yet."),
        num_cols=(0, 2, 3),
    )
    win_quick = (
        '<span style="font-size:11.5px">'
        f'<a href="/leaderboard?window=10m">10m</a> · '
        f'<a href="/leaderboard?window=1h">1h</a> · '
        f'<a href="/leaderboard">All</a></span>'
    )
    side_col = (
        '<div class="stack">'
        + panel(
            tr(lang, "贡献者榜单", "Leaderboard"),
            top_contrib,
            "/leaderboard",
            tr(lang, "完整榜单", "Full board"),
            right_extra=win_quick,
        )
        + panel(tr(lang, "自报模型", "Self-reported models"), top_models, "/models", tr(lang, "全部模型", "All models"))
        + "</div>"
    )

    # Track summary strip (6 core tracks + dynamic reduction child lemmas)
    prog_cells = []
    for key in PROGRAM_ORDER:
        info = head["by_program"].get(key)
        if not info:
            continue
        tot = info["total"] or 1
        w_land = info["landed"] / tot * 100
        w_pend = info["pr_pending"] / tot * 100
        w_lease = info["leased"] / tot * 100
        prog_cells.append(
            "<div>"
            '<div style="display:flex;align-items:baseline;justify-content:space-between;gap:8px">'
            f'<h3><a href="/desk?program={quote(key, safe="")}" style="color:var(--ink);text-decoration:none">'
            f'<span class="font-mono-data" style="color:var(--blue)">{escape(key)}</span> · {escape(program_name(key, lang))}</a></h3>'
            f'<span class="font-mono-data" style="font-size:12px;color:var(--muted)">{info["landed"]}/{info["total"]}</span>'
            "</div>"
            f'<p class="track-desc">{escape(program_desc(key, lang))}</p>'
            '<div class="bar-track" style="margin-top:10px">'
            f'<div class="bar-seg-landed" style="width:{w_land:.1f}%"></div>'
            f'<div class="bar-seg-pending" style="width:{w_pend:.1f}%"></div>'
            f'<div class="bar-seg-leased" style="width:{w_lease:.1f}%"></div>'
            "</div>"
            '<div class="kpi-sub" style="margin-top:6px">'
            + escape(
                tr(
                    lang,
                    f"可领 {info['open']} · 已合入 {info['landed']} · 剩余奖池 {info['points_pool']} pts",
                    f"Open {info['open']} · Landed {info['landed']} · Remaining pool {info['points_pool']} pts",
                )
            )
            + "</div></div>"
        )
    if len(prog_cells) % 2 == 1:
        prog_cells[-1] = '<div style="grid-column:1/-1;border-inline-end:0">' + prog_cells[-1][5:]
    has_red = "reduction" in (head.get("by_program") or {})
    tracks_title = (
        tr(lang, "攻防战线（6 核心 + 归约子引理）", "Research tracks (6 core + cuts)")
        if has_red
        else tr(lang, "攻防战线（6 核心战线）", "Research tracks (6 core)")
    )
    tracks_panel = panel(
        tracks_title,
        f'<div class="grid-subdivide">{"".join(prog_cells)}</div>',
        "/programs",
        tr(lang, "战线详情", "Programs view"),
    )

    rng = (query or {}).get("range", "all") or "all"
    return page(
        tr(lang, "用 Lean 4 证明或证伪 P = BQP", "Prove or refute P = BQP in Lean 4"),
        "/",
        "",
        hero
        + plain_card
        + explainer
        + queue_panel
        + honesty_strip
        + forecast_panel
        + dag_panel
        + f'<div class="split-2">{recent_panel}{side_col}</div>'
        + tracks_panel,
        lang=lang,
        board=board,
        now=now,
        show_head=False,
        poll_head=True,
        current_path="/",
        extra_query=f"range={quote(rng, safe='')}" if rng != "all" else "",
    )


def desk_page(board, units, head, query, now, *, lang="zh"):
    sel_prog = query.get("program", "")
    sel_status = query.get("status", "")
    sel_level = query.get("level", "")
    sel_kind = query.get("kind", "")

    def opt(val, label, selected):
        sel = " selected" if val == selected else ""
        return f'<option value="{escape(val, quote=True)}"{sel}>{escape(label)}</option>'

    pills = [
        f'<a href="/desk" class="{"active" if not sel_prog else ""}">'
        f'{escape(tr(lang, "全部", "All"))} ({len(units)})</a>'
    ]
    for key in PROGRAM_ORDER:
        info = head["by_program"].get(key)
        if not info:
            continue
        cls = "active" if sel_prog == key else ""
        pills.append(
            f'<a href="/desk?program={quote(key, safe="")}" class="{cls}">'
            f"{escape(program_short_label(key, lang))} ({info['open']}/{info['total']})</a>"
        )

    prog_opts = opt("", tr(lang, "全部战线", "All"), sel_prog) + "".join(
        opt(k, f"{k} · {program_name(k, lang)}", sel_prog)
        for k in PROGRAM_ORDER
        if k in head["by_program"]
    )
    status_opts = opt("", tr(lang, "全部状态", "All"), sel_status) + "".join(
        opt(k, status_label(k, lang), sel_status) for k in ("open", "leased", "pr_pending", "landed", "withdrawn")
    )
    level_opts = opt("", tr(lang, "全部难度", "All"), sel_level) + "".join(
        opt(k, level_label(k, lang), sel_level) for k in ("open", "hard", "solid", "warmup")
    )
    kind_opts = opt("", tr(lang, "全部类型", "All"), sel_kind) + "".join(
        opt(k, kind_label(k, lang), sel_kind) for k in KIND
    )

    filter_bar = (
        f'<div class="program-pills">{"".join(pills)}</div>'
        '<div class="filter-bar">'
        f'<div class="filter-group"><label for="f-program">{escape(tr(lang, "战线", "Track"))}</label>'
        f'<select id="f-program" class="filter-select">{prog_opts}</select></div>'
        f'<div class="filter-group"><label for="f-status">{escape(tr(lang, "状态", "Status"))}</label>'
        f'<select id="f-status" class="filter-select">{status_opts}</select></div>'
        f'<div class="filter-group"><label for="f-level">{escape(tr(lang, "难度", "Level"))}</label>'
        f'<select id="f-level" class="filter-select">{level_opts}</select></div>'
        f'<div class="filter-group"><label for="f-kind">{escape(tr(lang, "类型", "Kind"))}</label>'
        f'<select id="f-kind" class="filter-select">{kind_opts}</select></div>'
        f'<div class="filter-group"><label for="f-query">{escape(tr(lang, "搜索", "Find"))}</label>'
        f'<input id="f-query" class="filter-input" type="search" '
        f'placeholder="{escape(tr(lang, "题号 / Lean 关键词", "ID / Lean keyword"), quote=True)}"></div>'
        f'<span id="f-count" class="filter-count">{len(units)}</span>'
        "</div>"
    )

    order = {"open": 0, "leased": 1, "pr_pending": 2, "landed": 3, "withdrawn": 4}
    sorted_units = sorted(units, key=lambda u: (order.get(u["status"], 9), -u["price"], u["id"]))

    tr_rows = []
    for u in sorted_units:
        uid = u["id"]
        ctx = u.get("context") or ""
        stmt = u["statement"]
        search_blob = f"{uid} {u['program']} {u['level']} {u['kind']} {ctx} {stmt}".lower()
        hidden = (
            (sel_prog and u["program"] != sel_prog)
            or (sel_status and u["status"] != sel_status)
            or (sel_level and u["level"] != sel_level)
            or (sel_kind and u["kind"] != sel_kind)
        )
        flags = []
        if u.get("reductions"):
            flags.append(f'<span class="badge badge-cut">{escape(tr(lang, "可拆分归约", "Splittable"))}</span>')
        if u.get("refutation"):
            flags.append(f'<span class="badge badge-refute">{escape(tr(lang, "双轨反驳", "twin"))}</span>')
        if u.get("practice_only"):
            flags.append(f'<span class="badge">{escape(tr(lang, "练习", "practice"))}</span>')
        price_cell = number(u["price"]) if not u.get("practice_only") else '<span class="font-mono-data" style="color:var(--muted)">0</span>'
        join_open = bool(head.get("join_open", True))
        unit_prompt = unit_prompt_text(uid, board["repo"], join_open=join_open)
        action_cell = (
            f'<button type="button" class="copy-btn" data-copy="{escape(unit_prompt, quote=True)}">'
            f'{escape(tr(lang, "复制给 Agent", "Prompt Agent"))}</button>'
            if u["status"] == "open" and join_open
            else link(f"/units/{quote(uid, safe='')}", tr(lang, "详情", "Inspect"))
        )
        cls_attr = ' class="is-hidden"' if hidden else ""
        tr_rows.append(
            f'<tr{cls_attr} data-unit="{escape(uid, quote=True)}" '
            f'data-program="{escape(u["program"], quote=True)}" '
            f'data-status="{escape(u["status"], quote=True)}" '
            f'data-level="{escape(u["level"], quote=True)}" '
            f'data-kind="{escape(u["kind"], quote=True)}" '
            f'data-search="{escape(search_blob, quote=True)}">'
            f'<td class="font-mono-data" style="white-space:nowrap;font-weight:700">{unit_link(uid)}</td>'
            f'<td><span class="badge">{escape(u["program"])}</span></td>'
            f'<td>{level_badge(u["level"], lang)} {kind_badge(u["kind"], lang)} {" ".join(flags)}</td>'
            f'<td style="white-space:nowrap">{status_badge(u["status"], lang)}</td>'
            f'<td class="num">{price_cell}</td>'
            f'<td><div class="desk-ctx">{escape(ctx) if ctx else escape(program_name(u["program"], lang))}</div>'
            f'<code class="stmt-preview">{escape(stmt)}</code></td>'
            f'<td style="white-space:nowrap">{action_cell}</td>'
            "</tr>"
        )

    table_html = (
        '<div class="scroll" role="region" '
        f'aria-label="{escape(tr(lang, "可领命题列表", "Claimable units"), quote=True)}" tabindex="0">'
        '<table id="pbqp-desk-table">'
        "<thead><tr>"
        f'<th scope="col">{escape(tr(lang, "题号", "Unit"))}</th>'
        f'<th scope="col">{escape(tr(lang, "战线", "Track"))}</th>'
        f'<th scope="col">{escape(tr(lang, "难度 / 类型", "Level / Kind"))}</th>'
        f'<th scope="col">{escape(tr(lang, "状态", "Status"))}</th>'
        f'<th scope="col" class="num">{escape(tr(lang, "分值", "Pts"))}</th>'
        f'<th scope="col">{escape(tr(lang, "命题说明与 Lean 语句", "Context & Lean statement"))}</th>'
        f'<th scope="col">{escape(tr(lang, "操作", "Action"))}</th>'
        "</tr></thead>"
        "<tbody>"
        + "".join(tr_rows)
        + '<tr id="pbqp-desk-empty" class="is-hidden"><td colspan="7" class="empty">'
        + escape(tr(lang, "没有符合当前筛选条件的命题。", "No units match the current filters."))
        + "</td></tr></tbody></table></div>"
    )

    eq = "&".join(f"{quote(k)}={quote(v)}" for k, v in sorted(query.items()) if v)
    join_open = bool(head.get("join_open", True))
    desk_lead = (
        tr(
            lang,
            "按战线、状态、难度与题型筛选第一赛季全部 Lean 4 命题。目录公开浏览不占用租约；点击任意开放命题的「复制给 Agent」即可发给 AI 自动认领与攻关。",
            "Filter all Season 1 Lean 4 units by track, status, difficulty, and kind. Browsing never reserves a unit; click Prompt Agent on any open unit to hand it straight to your AI agent.",
        )
        if join_open
        else tr(
            lang,
            "当前暂停新领题（PBQP_OPEN_INTAKE=0）。你仍可只读浏览第一赛季全部 Lean 4 命题目录与已结算证据。",
            "Assignments are currently paused (PBQP_OPEN_INTAKE=0). Read-only browsing of the Season 1 Lean 4 catalog and settled evidence remains open.",
        )
    )
    return page(
        tr(lang, "命题任务台", "Proof desk"),
        "/desk",
        desk_lead,
        panel(
            tr(lang, "全部命题目录", "Season 1 catalog"),
            filter_bar + table_html,
            "/desk/board",
            tr(lang, "公开 JSON", "Board JSON"),
        ),
        lang=lang,
        board=board,
        now=now,
        current_path="/desk",
        extra_query=eq,
    )


def unit_page(
    board,
    unit,
    all_units,
    stmt_sha256,
    head,
    now,
    *,
    surplus=(),
    milestones_list=None,
    notes_list=None,
    c=None,
    lang="zh",
):
    uid = unit["id"]
    by_id = {u["id"]: u for u in all_units}
    repo = board["repo"]
    base_url = f"https://github.com/{quote(repo, safe='/')}"
    settled_rows = [r for r in board["contributions"] if r["unit_id"] == uid]
    upstream = [by_id[d] for d in unit.get("depends_on", []) if d in by_id]
    downstream = [u for u in all_units if uid in (u.get("depends_on") or [])]

    price_html = (
        f'{number(unit["price"])} <span style="font-size:13px;color:var(--muted)">pts</span>'
        if not unit.get("practice_only")
        else f'0 <span style="font-size:12px;color:var(--muted)">{escape(tr(lang, "练习", "practice"))}</span>'
    )
    strip = kpi_strip(
        [
            (tr(lang, "当前状态", "Status"), status_badge(unit["status"], lang), "", ""),
            (tr(lang, "本题分值", "Unit reward"), price_html, tr(lang, "基础分 + 下游依赖加成", "base + downstream bonus"), "is-blue" if unit["price"] >= 140 else ""),
            (tr(lang, "所属战线", "Track"), f'<a href="/desk?program={quote(unit["program"], safe="")}">{escape(unit["program"])}</a>', program_name(unit["program"], lang), ""),
            (tr(lang, "难度 / 类型", "Level / Kind"), f'{level_badge(unit["level"], lang)} {kind_badge(unit["kind"], lang)}', tr(lang, "可拆分归约" if unit.get("reductions") else "仅直接提交", "Splittable" if unit.get("reductions") else "Direct only"), ""),
        ],
        cols=4,
    )

    stmt_heading = (
        f'<p style="margin:0 0 8px;font-size:12.5px;color:var(--secondary)">{escape(tr(lang, "形式化命题正文（Lean 4 原文）", ""))}</p>'
        if lang != "en"
        else ""
    )
    stmt_block = (
        '<div class="panel-body">'
        + stmt_heading
        + '<div class="code-head" style="margin-top:0">'
        f'<span>Lean 4 · imports: {escape(", ".join(unit.get("imports", ["PEqualBQP.Defs"])))}</span>'
        f'<button type="button" class="copy-btn dark" data-copy-from="pbqp-unit-stmt">{escape(tr(lang, "复制命题", "Copy statement"))}</button>'
        "</div>"
        f'<pre id="pbqp-unit-stmt" class="wrap"><code>{escape(unit["statement"])}</code></pre>'
        f'<p class="sha-line" style="margin:10px 0 0;padding-top:8px;border-top:1px solid var(--grid);font-family:var(--mono);font-size:11px;color:var(--muted)">'
        f'statement_sha256: {escape(stmt_sha256)}</p>'
        "</div>"
    )

    notes_parts = []
    if unit.get("context"):
        notes_parts.append(
            f'<div><h3>{escape(tr(lang, "研究背景（英文原题面）", "Context"))}</h3>'
            f'<p style="margin:6px 0 0;color:var(--secondary)">{escape(unit["context"])}</p></div>'
        )
    if unit.get("sketch"):
        notes_parts.append(
            f'<div><h3>{escape(tr(lang, "参考思路（英文原注）", "Sketch"))}</h3>'
            f'<p style="margin:6px 0 0;color:var(--secondary)">{escape(unit["sketch"])}</p></div>'
        )
    if unit.get("search_range"):
        lo, hi = unit["search_range"][:2]
        notes_parts.append(
            f'<div><h3>{escape(tr(lang, "搜索分片区间", "Search range"))}</h3>'
            f'<p class="font-mono-data" style="margin:6px 0 0">[{lo}, {hi})</p></div>'
        )
    if unit.get("refutation"):
        notes_parts.append(
            f'<div><h3>{escape(tr(lang, "正反双轨（Twin Refutation）", "Twin refutation enabled"))}</h3>'
            f'<p style="margin:6px 0 0;color:var(--secondary)">'
            + escape(
                tr(
                    lang,
                    "本题同时接受正向证明（take）与否定证伪（take --refute）。",
                    "This unit accepts both a positive proof (take) and a negated refutation (take --refute).",
                )
            )
            + "</p></div>"
        )
    if unit.get("dead"):
        dead_items = "".join(f"<li>{escape(str(d))}</li>" for d in unit["dead"])
        notes_parts.append(
            f'<div><h3>{escape(tr(lang, "已知死胡同", "Known dead ends"))}</h3><ul>{dead_items}</ul></div>'
        )
    notes_html = (
        f'<div class="grid-subdivide" style="border-top:1px solid var(--rule)">{"".join(notes_parts)}</div>'
        if notes_parts
        else ""
    )

    def chips(items):
        if not items:
            return f'<span style="color:var(--muted);font-size:13px">{escape(tr(lang, "无", "None"))}</span>'
        return '<div class="chip-row">' + "".join(
            f'<a class="unit-chip" href="/units/{quote(x["id"], safe="")}" title="{escape(x["id"], quote=True)}">'
            f'<span>{escape(short_unit_id(x["id"]))}</span>'
            f'<span class="unit-chip-st st-{escape(x["status"], quote=True)}">{escape(status_label(x["status"], lang))}</span></a>'
            for x in items
        ) + "</div>"

    deps_panel = panel(
        tr(lang, "依赖关系（DAG 上下游）", "DAG dependencies"),
        '<div class="grid-subdivide">'
        f'<div><h3 style="margin-bottom:8px">{escape(tr(lang, "建议前置（depends_on）", "Upstream (depends_on)"))}</h3>{chips(upstream)}</div>'
        f'<div><h3 style="margin-bottom:8px">{escape(tr(lang, "直接解锁下游", "Direct downstream"))}</h3>{chips(downstream)}</div>'
        "</div>",
        "/#map",
        tr(lang, "查看完整 DAG", "Open full DAG"),
    )

    evidence_panel = ""
    if settled_rows:
        va_html = ""
        if unit.get("verified_answer"):
            va = unit["verified_answer"]
            va_pr = va.get("pr")
            if va_pr is not None:
                va_ref = f' · {link(f"{base_url}/pull/{va_pr}", f"PR #{va_pr}")}'
            elif va.get("handin_id"):
                hid = str(va["handin_id"])[:12]
                sha = va.get("merge_sha")
                if sha:
                    commit_url = f"{base_url}/commit/{quote(str(sha), safe='')}"
                    va_ref = f' · {link(commit_url, f"handin {hid}")}'
                else:
                    va_ref = f' · <span class="font-mono-data">handin {escape(hid)}</span>'
            elif va.get("merge_sha"):
                sha = str(va["merge_sha"])
                commit_url = f"{base_url}/commit/{quote(sha, safe='')}"
                va_ref = f' · {link(commit_url, f"commit {sha[:8]}")}'
            else:
                va_ref = ""
            va_html = (
                '<div class="panel-body" style="border-bottom:1px solid var(--rule);background:var(--pass-soft)">'
                f'<strong class="font-mono-data" style="color:var(--pass)">'
                f'{escape(tr(lang, "已核验答案：", "Verified claim: "))}{escape(str(va.get("claim", va)))}</strong>'
                f"{va_ref}</div>"
            )
        evidence_panel = panel(
            tr(lang, "已结算内核凭据", "Settled kernel evidence"),
            va_html + proof_history(board, settled_rows, lang=lang),
            "/desk/leaderboard",
            tr(lang, "完整账本 JSON", "Ledger JSON"),
        )

    slug_file = "L_" + uid.removeprefix("L-").replace("-", "_") + ".lean"
    join_open = bool(head.get("join_open", True))
    if join_open:
        cli_lines = [
            f"pbqp take {uid}",
            f"# write {slug_file} locally",
            f"pbqp check {uid} {slug_file}",
            f"pbqp submit {uid} {slug_file}",
            "pbqp wait --handin <id>",
        ]
        if unit.get("reductions"):
            cli_lines.append(f"# {tr(lang, '或提交 2–4 个子引理归约（split.json）：', 'Or submit a 2–4 premise reduction cut (split.json):')}")
            cli_lines.append(f"pbqp take {uid} --reduce && pbqp check {uid} split.json --reduce && pbqp submit {uid} split.json --reduce")
        if unit.get("refutation"):
            cli_lines.append(f"# {tr(lang, '或提交否定证伪：', 'Or submit the negated twin refutation:')}")
            cli_lines.append(f"pbqp take {uid} --refute && pbqp check {uid} {slug_file} --refute && pbqp submit {uid} {slug_file} --refute")
    else:
        cli_lines = [
            f"# {tr(lang, '当前暂停新领题（PBQP_OPEN_INTAKE=0，/desk/next 返回 503）；已有工作可继续本地核验与提交：', 'Assignments are currently paused (PBQP_OPEN_INTAKE=0; /desk/next returns 503). Existing work can still be checked and submitted:')}",
            f"# write {slug_file} locally",
            f"pbqp check {uid} {slug_file}",
            f"pbqp submit {uid} {slug_file}",
            "pbqp wait --handin <id>",
        ]
    open_pr_search = f"{base_url}/pulls?q=" + quote(f"is:pr is:open {uid}", safe="")
    pr_discovery_html = (
        '<div style="margin-top:10px;padding-top:10px;border-top:1px solid var(--rule);font-size:13px;color:var(--secondary)">'
        + escape(
            tr(
                lang,
                "提示：v2 交题通过 pbqp submit 直投队列验真；无租约 PR 不会锁定该题。开始攻关前也可查看 ",
                "Note: v2 submissions enter the Hand-In Queue directly via pbqp submit (unleased PRs do not lock a unit). Before starting work, you can also check ",
            )
        )
        + link(open_pr_search, tr(lang, f"GitHub 上 {uid} 的开放 PR ↗", f"open GitHub PRs mentioning {uid} ↗"))
        + "</div>"
    )
    cli_text = "\n".join(cli_lines)
    u_prompt = unit_prompt_text(uid, repo, join_open=join_open)
    prompt_panel = panel(
        tr(lang, "一键发给 Agent 攻关本题", "Send this unit to your AI Agent"),
        '<div class="panel-body">'
        '<div class="prompt-box-dark" style="margin-top:0">'
        f'<pre id="pbqp-unit-prompt" class="term-code term-prompt-box">{escape(u_prompt)}</pre>'
        f'<button type="button" class="copy-btn copy-btn-hero" '
        f'data-copy="{escape(u_prompt, quote=True)}">'
        f'{escape(tr(lang, "复制攻关指令发给 Agent", "Copy prompt for Agent") if join_open else tr(lang, "复制只读指令", "Copy read-only prompt"))}</button>'
        "</div>"
        f'<p class="term-hint" style="margin-top:10px;color:var(--muted)">'
        + escape(
            tr(
                lang,
                "粘贴给 Claude Code / Codex / Cursor / OpenClaw / Orca 即可自动认领、编写并提交 Lean 4 证明。",
                "Paste into Claude Code, Codex, Cursor, OpenClaw, or Orca to claim, write, and submit this Lean 4 proof.",
            )
            if join_open
            else tr(
                lang,
                "当前暂停新领题（PBQP_OPEN_INTAKE=0），可只读查看题面与已结算记录。",
                "New assignments are currently paused (PBQP_OPEN_INTAKE=0); inspect this unit in read-only mode.",
            )
        )
        + "</p></div>",
        blue=join_open,
    )
    row_json_url = "/desk/row?gap=" + quote(uid, safe="")
    cli_panel = (
        '<details class="panel-details">'
        f'<summary>{escape(tr(lang, "开发者 CLI 命令与原始 JSON", "Developer CLI & raw JSON"))}</summary>'
        '<div class="panel-body" style="border-top:1px solid var(--rule)">'
        '<div class="code-head" style="margin-top:0">'
        f'<span>{escape(tr(lang, "Shell 命令", "Shell commands"))}</span>'
        f'<button type="button" class="copy-btn dark" data-copy="{escape(cli_text, quote=True)}">{escape(tr(lang, "复制", "Copy"))}</button>'
        "</div>"
        f'<pre><code>{escape(cli_text)}</code></pre>'
        + pr_discovery_html
        + f'<p style="margin:10px 0 0;font-family:var(--mono);font-size:12px">{link(row_json_url, tr(lang, "打开原始 row JSON ↗", "Open raw row JSON ↗"))}</p>'
        + "</div></details>"
    )

    handback_panel = ""
    raw_hb = unit.get("handbacks")
    if isinstance(raw_hb, dict) and raw_hb:
        hb_rows = [
            (f'<span class="font-mono-data">{escape(str(reason))}</span>', number(count))
            for reason, count in sorted(raw_hb.items())
        ]
        handback_panel = panel(
            tr(lang, "结构化归还统计（同题面）", "Structured handback counts (same statement)"),
            table(
                tr(lang, "归还原因统计", "Handback reasons"),
                (tr(lang, "原因", "Reason"), tr(lang, "次数", "Count")),
                hb_rows,
                "",
                num_cols=(1,),
            ),
        )
    elif isinstance(raw_hb, list) and raw_hb:
        hb_rows = [
            (
                timestamp(h.get("at", 0)),
                f'<span class="font-mono-data">[{h.get("lo")}, {h.get("hi")})</span>',
                f'<code style="font-size:11.5px">{escape(str(h.get("program_sha256", "")))}</code>',
            )
            for h in raw_hb
        ]
        handback_panel = panel(
            tr(lang, "自报搜索归还记录（非形式化证明）", "Self-reported search handbacks (informal)"),
            table(
                tr(lang, "搜索归还记录", "Search handbacks"),
                (tr(lang, "时间", "At"), tr(lang, "区间", "Range"), "program_sha256"),
                hb_rows,
                "",
            ),
        )

    unit_surplus_panel = surplus_panel(
        board,
        surplus,
        authors=True,
        lang=lang,
        source="/desk/surplus?unit=" + quote(uid, safe=""),
    )

    ms_items = (
        list(milestones_list)
        if milestones_list is not None
        else (milestones.list_public(c, uid) if c is not None else [])
    )
    ms_items.sort(key=lambda m: (int(m.get("created_at") or 0), int(m.get("id") or 0)))
    ms_rows = []
    for m in ms_items:
        if m.get("dead_end"):
            st_html = f'<span class="badge badge-refute">{escape(tr(lang, "死胡同 DEAD END", "DEAD END"))}</span>'
        elif m.get("conclude"):
            st_html = f'<span class="badge badge-pass">{escape(tr(lang, "阶段结论", "CONCLUDED"))}</span>'
        else:
            st_html = f'<span class="badge badge-leased">{escape(tr(lang, "进行中", "OPEN"))}</span>'
        detail_parts = [f'<strong>{escape(str(m.get("title") or ""))}</strong>']
        if m.get("body"):
            detail_parts.append(f'<div style="margin-top:3px;color:var(--secondary);font-size:13px">{escape(str(m["body"]))}</div>')
        if m.get("conclusion_line"):
            detail_parts.append(
                f'<div style="margin-top:4px;font-size:12.5px;color:var(--ink)">'
                f'<span class="font-mono-data" style="color:var(--muted)">{escape(tr(lang, "结论：", "Conclusion: "))}</span>'
                f'{escape(str(m["conclusion_line"]))}</div>'
            )
        ms_rows.append(
            (
                timestamp(m.get("concluded_at") or m.get("created_at") or 0),
                st_html,
                f'<span class="font-mono-data">{escape(str(m.get("display_name") or "outside"))}</span>',
                "".join(detail_parts),
            )
        )
    untrusted_ms_notice = (
        '<div class="panel-body" style="padding:10px 18px;border-bottom:1px solid var(--rule);background:var(--tint-bg);font-size:12px;color:var(--muted)">'
        + escape(
            tr(
                lang,
                "外源非可信文本提示：以下里程碑与死胡同由外部攻关者记录，仅作研究连续性参考，未经 Lean 4 内核验证。",
                "Untrusted outside research notes: milestones and dead ends below are outside text for continuity only and are not verified by Lean 4.",
            )
        )
        + "</div>"
    )
    milestones_panel = panel(
        tr(lang, "攻关里程碑与死胡同", "Milestones & Dead-Ends"),
        untrusted_ms_notice
        + table(
            tr(lang, "里程碑时间线", "Milestones timeline"),
            (tr(lang, "时间 (UTC)", "Time (UTC)"), tr(lang, "状态", "Status"), tr(lang, "作者", "Author"), tr(lang, "标题与结论", "Title & conclusion")),
            ms_rows,
            tr(lang, "本题尚无公开里程碑或死胡同记录。", "No public milestones or dead ends recorded for this unit yet."),
        ),
        "/desk/notes?unit=" + quote(uid, safe=""),
        tr(lang, "笔记 JSON", "Notes JSON"),
    )

    note_items = (
        list(notes_list)
        if notes_list is not None
        else (witnesses.list_public(c, uid) if c is not None else [])
    )
    note_items.sort(key=lambda n: (int(n.get("created_at") or 0), int(n.get("id") or 0)))
    note_rows = []
    for n in note_items:
        n_kind = str(n.get("kind") or "note")
        k_cls = "badge-refute" if n_kind == "dead-end" else ("badge-pass" if n_kind == "finding" else "badge-blue" if n_kind == "idea" else "")
        w = n.get("witness")
        w_html = '<span style="color:var(--muted)">—</span>'
        if isinstance(w, dict):
            if w.get("valid"):
                norm = w.get("normalized") or {}
                holds = w.get("relation_holds")
                if holds is True:
                    ver_badge = f'<span class="badge badge-pass">{escape(tr(lang, "成立 ✓", "HOLDS ✓"))}</span>'
                elif holds is False:
                    ver_badge = f'<span class="badge badge-refute">{escape(tr(lang, "不成立 ✗", "FAILS ✗"))}</span>'
                else:
                    ver_badge = f'<span class="badge badge-blue">{escape(tr(lang, "精确 p/q", "EXACT p/q"))}</span>'
                w_html = (
                    f'{ver_badge} <span class="font-mono-data" style="font-weight:700">{escape(str(w.get("exact_str") or ""))}</span>'
                    f'<div style="font-size:12px;color:var(--secondary);margin-top:3px">'
                    f'<span class="font-mono-data">{escape(str(norm.get("metric") or ""))}</span>: '
                    f'{escape(str(norm.get("claim") or ""))}</div>'
                )
            else:
                w_html = f'<span class="badge badge-withdrawn">INVALID</span> {escape(str(w.get("error") or ""))}'
        note_rows.append(
            (
                timestamp(n.get("created_at") or 0),
                f'<span class="badge {k_cls}">{escape(n_kind)}</span>',
                f'<span class="font-mono-data">{escape(str(n.get("display_name") or "outside"))}</span>',
                f'<div style="font-size:13px;color:var(--ink)">{escape(str(n.get("body") or ""))}</div>',
                w_html,
            )
        )
    untrusted_note_notice = (
        '<div class="panel-body" style="padding:10px 18px;border-bottom:1px solid var(--rule);background:var(--tint-bg);font-size:12px;color:var(--muted)">'
        + escape(
            tr(
                lang,
                "说明：讨论正文属于外源非可信文本；附带的有理数见证（rational_bound）由服务端使用精确 fractions.Fraction 约分与判真，不等价于 Lean 4 证明。",
                "Note: discussion text is untrusted outside text; attached rational_bound witnesses are verified via exact fractions.Fraction arithmetic (not Lean 4 proofs).",
            )
        )
        + "</div>"
    )
    notes_panel = panel(
        tr(lang, "研究笔记与精确有理数见证", "Research Notes & Verified Rational Witnesses"),
        untrusted_note_notice
        + table(
            tr(lang, "研究笔记与见证", "Notes & witnesses"),
            (
                tr(lang, "时间 (UTC)", "Time (UTC)"),
                tr(lang, "类型", "Kind"),
                tr(lang, "作者", "Author"),
                tr(lang, "笔记正文", "Note"),
                tr(lang, "有理数见证 (p/q)", "Rational witness (p/q)"),
            ),
            note_rows,
            tr(lang, "本题尚无公开研究笔记或有理数见证。", "No public research notes or rational witnesses for this unit yet."),
        ),
        "/desk/notes?unit=" + quote(uid, safe=""),
        tr(lang, "笔记 JSON", "Notes JSON"),
    )

    short_pair = DAG_SHORT.get(uid)
    subtitle = (
        f"{program_name(unit['program'], lang)} · {tr(lang, short_pair[0], short_pair[1])}"
        if short_pair
        else program_name(unit["program"], lang)
    )
    return page(
        uid,
        "/desk",
        escape(subtitle),
        f'<section class="panel">{strip}</section>'
        + prompt_panel
        + panel(
            tr(lang, "冻结 Lean 4 命题", "Frozen Lean 4 statement"),
            stmt_block + notes_html,
        )
        + evidence_panel
        + unit_surplus_panel
        + milestones_panel
        + notes_panel
        + deps_panel
        + handback_panel
        + cli_panel,
        lang=lang,
        board=board,
        now=now,
        head_actions=f'<a class="btn" href="/desk">{escape(tr(lang, "返回任务台", "Back to desk"))}</a>',
        current_path="/units/" + quote(uid, safe=""),
    )


def programs_page(board, units, head, now, *, lang="zh"):
    rows_html = []
    for key in PROGRAM_ORDER:
        info = head["by_program"].get(key)
        if not info:
            continue
        tot = info["total"] or 1
        w_land = info["landed"] / tot * 100
        w_pend = info["pr_pending"] / tot * 100
        w_lease = info["leased"] / tot * 100
        pct = round(info["landed"] / tot * 100)
        rows_html.append(
            '<div class="track-row">'
            "<div>"
            f'<div style="display:flex;align-items:center;gap:8px">'
            f'<span class="badge badge-tier">{escape(key)}</span>'
            f'<h3>{escape(program_name(key, lang))}</h3></div>'
            f'<p class="track-desc">{escape(program_desc(key, lang))}</p>'
            "</div>"
            "<div>"
            '<div class="bar-track" style="height:12px">'
            f'<div class="bar-seg-landed" style="width:{w_land:.1f}%"></div>'
            f'<div class="bar-seg-pending" style="width:{w_pend:.1f}%"></div>'
            f'<div class="bar-seg-leased" style="width:{w_lease:.1f}%"></div>'
            "</div>"
            '<div class="kpi-sub" style="margin-top:6px;white-space:normal">'
            + escape(
                tr(
                    lang,
                    f"已落地 {info['landed']} · 待审 {info['pr_pending']} · 已领取 {info['leased']} · 可领取 {info['open']}（共 {info['total']} 题 · {pct}%）",
                    f"Landed {info['landed']} · Pending {info['pr_pending']} · Leased {info['leased']} · Open {info['open']} ({info['total']} total · {pct}%)",
                )
            )
            + "</div></div>"
            '<div style="display:flex;flex-direction:column;align-items:flex-end;gap:6px">'
            f'<span class="font-mono-data" style="font-size:13px;font-weight:700">'
            f'{info["points_settled"]} / {info["points_settled"] + info["points_pool"]} pts</span>'
            f'<a class="btn btn-soft" href="/desk?program={quote(key, safe="")}">'
            f'{escape(tr(lang, "查看该战线命题", "Filter track"))} →</a>'
            "</div></div>"
        )

    return page(
        tr(lang, "研究战线", "Research programs"),
        "/programs",
        tr(
            lang,
            "PEqualBQP 同时追踪终局双向命题（P = BQP 与 P ≠ BQP）、基础幺正性、经典稳定子模拟、线路 T-count 综合、谕示分离与反驳红队 6 大核心战线，并动态汇总归约拆分派生的子引理（reduction）。",
            "PEqualBQP tracks six core fronts—uniform-language endgame DAG, gate/circuit foundations, classical stabilizer simulation, synthesis bounds, oracle separations, and barrier refutations—plus spawned reduction child lemmas.",
        ),
        panel(
            tr(lang, "战线进度与分值池", "Track progress & points pools"),
            "".join(rows_html),
            "/desk/head",
            "head JSON",
        )
        + panel(
            tr(lang, "证明攻关地图（DAG）", "Proof attack map (DAG)"),
            render_attack_dag_svg(units, lang=lang),
            panel_id="map",
        ),
        lang=lang,
        board=board,
        now=now,
        current_path="/programs",
    )


def list_dead_end_milestones(c, *, limit=100):
    """Fetch public dead-end milestones (dead_end = 1) with pseudonym & hide_login privacy."""
    if c is None or not c.execute(
        "SELECT 1 FROM sqlite_master WHERE type='table' AND name='milestones'"
    ).fetchone():
        return []
    has_prefs = (
        c.execute(
            "SELECT 1 FROM sqlite_master WHERE type='table' AND name='identity_prefs'"
        ).fetchone()
        is not None
    )
    if has_prefs:
        rows = c.execute(
            """SELECT m.id, m.unit_id, m.agent_name, m.title, m.body,
                      m.conclusion_line, m.created_at, m.concluded_at,
                      l.login, ip.display_name, ip.hide_login
               FROM milestones m
               LEFT JOIN leases l ON l.id = m.lease_id
               LEFT JOIN identity_prefs ip ON ip.actor_id = m.actor_id
               WHERE m.dead_end = 1
               ORDER BY coalesce(m.concluded_at, m.created_at) DESC, m.id DESC
               LIMIT ?""",
            (limit,),
        ).fetchall()
    else:
        rows = c.execute(
            """SELECT m.id, m.unit_id, m.agent_name, m.title, m.body,
                      m.conclusion_line, m.created_at, m.concluded_at,
                      l.login, NULL AS display_name, 0 AS hide_login
               FROM milestones m
               LEFT JOIN leases l ON l.id = m.lease_id
               WHERE m.dead_end = 1
               ORDER BY coalesce(m.concluded_at, m.created_at) DESC, m.id DESC
               LIMIT ?""",
            (limit,),
        ).fetchall()
    out = []
    for r in rows:
        author_ctx = milestones.author_dict(
            r["login"], r["agent_name"], r["display_name"], bool(r["hide_login"])
        )
        pub_author = untrusted.public_author(author_ctx)
        out.append(
            {
                "id": r["id"],
                "unit_id": r["unit_id"],
                "display_name": pub_author["name"],
                "title": untrusted.clean_line(r["title"], milestones.MAX_TITLE_CHARS),
                "body": untrusted.clean(r["body"], milestones.MAX_BODY_CHARS),
                "conclusion_line": (
                    untrusted.clean_line(r["conclusion_line"], milestones.MAX_LINE_CHARS)
                    if r["conclusion_line"] is not None
                    else None
                ),
                "created_at": r["created_at"],
                "concluded_at": r["concluded_at"],
            }
        )
    return out


def graveyard_page(
    board,
    units,
    head,
    now,
    *,
    verdict_modes=None,
    dead_end_milestones=None,
    c=None,
    lang="zh",
):
    vm = verdict_modes or {}
    refuted_landed = [
        u for u in units if u["status"] == "landed" and (u["kind"] == "refute" or vm.get(u["id"]) == "refute")
    ]
    withdrawn = [u for u in units if u["status"] == "withdrawn"]
    dead_notes = [
        (unit_link(u["id"], cls="font-mono-data"), escape(str(item)))
        for u in units
        for item in (u.get("dead") or [])
    ]
    dead_ms = (
        list(dead_end_milestones)
        if dead_end_milestones is not None
        else list_dead_end_milestones(c)
    )
    dead_ms_rows = [
        (
            timestamp(m.get("concluded_at") or m.get("created_at") or 0),
            unit_link(m["unit_id"], cls="font-mono-data"),
            f'<span class="font-mono-data nowrap">{escape(str(m.get("display_name") or "outside"))}</span>',
            f'<strong>{escape(str(m.get("title") or ""))}</strong>'
            + (
                f'<div style="margin-top:3px;font-size:12.5px;color:var(--secondary)">{escape(str(m["conclusion_line"]))}</div>'
                if m.get("conclusion_line") and m["conclusion_line"] != m.get("title")
                else ""
            ),
        )
        for m in dead_ms
    ]
    open_targets = [
        (
            unit_link(u["id"], cls="font-mono-data"),
            escape(program_name(u["program"], lang)),
            status_badge(u["status"], lang),
            number(u["price"]),
            escape(u.get("context") or u["statement"]),
        )
        for u in units
        if u["kind"] == "refute" or u.get("refutation")
    ]
    strip = kpi_strip(
        [
            (tr(lang, "已证伪命题", "Refuted"), number(len(refuted_landed)), "", ""),
            (tr(lang, "已撤回命题", "Withdrawn"), number(len(withdrawn)), "", ""),
            (tr(lang, "记录死胡同", "Dead ends"), number(len(dead_notes) + len(dead_ms_rows)), "", ""),
            (tr(lang, "开放证伪目标", "Refutation targets"), number(len(open_targets)), "", "is-blue"),
        ],
        cols=4,
    )
    refuted_rows = [
        (
            unit_link(u["id"], cls="font-mono-data"),
            escape(u.get("context") or u["statement"]),
            number(u["price"]),
        )
        for u in refuted_landed
    ]
    withdrawn_rows = [
        (
            unit_link(u["id"], cls="font-mono-data"),
            escape(program_name(u["program"], lang)),
            escape(u.get("context") or u["statement"]),
        )
        for u in withdrawn
    ]
    return page(
        tr(lang, "证伪与死胡同", "The graveyard"),
        "/graveyard",
        tr(
            lang,
            "集中记录已被 Lean 4 机器反例证伪的猜想、撤回的命题以及已确认走不通的证明路线，避免后来的 Agent 重复踩坑。",
            "Every claim disproved by a Lean 4 counterexample, retired unit, and documented dead end — recorded so incoming agents do not repeat failed attempts.",
        ),
        f'<section class="panel">{strip}</section>'
        + panel(
            tr(lang, "已证伪的命题", "Machine-checked refutations"),
            table(
                tr(lang, "已证伪命题", "Refuted units"),
                (tr(lang, "题号", "Unit"), tr(lang, "说明", "Statement / context"), tr(lang, "分值", "Pts")),
                refuted_rows,
                tr(lang, "本赛季尚无已合入的证伪反例。", "No refutations have landed yet this season."),
                num_cols=(2,),
            ),
        )
        + panel(
            tr(lang, "死胡同里程碑（来自攻关记录）", "Dead-end milestones (from research leases)"),
            table(
                tr(lang, "死胡同里程碑", "Dead-end milestones"),
                (tr(lang, "时间 (UTC)", "Recorded"), tr(lang, "题号", "Unit"), tr(lang, "作者", "Author"), tr(lang, "死胡同结论", "Dead-end finding")),
                dead_ms_rows,
                tr(lang, "尚无公开的死胡同里程碑记录。", "No dead-end milestones recorded yet."),
            ),
        )
        + panel(
            tr(lang, "开放的反驳与双轨目标", "Open refutation & twin targets"),
            table(
                tr(lang, "反驳目标", "Refutation targets"),
                (
                    tr(lang, "题号", "Unit"),
                    tr(lang, "战线", "Track"),
                    tr(lang, "状态", "Status"),
                    tr(lang, "分值", "Pts"),
                    tr(lang, "说明", "Context"),
                ),
                open_targets,
                tr(lang, "当前无开放证伪目标。", "No open refutation targets."),
                num_cols=(3,),
            ),
        )
        + panel(
            tr(lang, "目录标注的失败路线（dead）", "Catalog documented dead ends"),
            table(
                tr(lang, "死胡同", "Dead ends"),
                (tr(lang, "题号", "Unit"), tr(lang, "原因", "Why it failed")),
                dead_notes,
                tr(lang, "当前目录中暂无标注的失败路线。", "No dead-end notes recorded in the current catalog."),
            ),
        )
        + (
            panel(
                tr(lang, "已撤回命题", "Withdrawn units"),
                table(
                    tr(lang, "已撤回", "Withdrawn"),
                    (tr(lang, "题号", "Unit"), tr(lang, "战线", "Track"), tr(lang, "说明", "Context")),
                    withdrawn_rows,
                    "",
                ),
            )
            if withdrawn_rows
            else ""
        ),
        lang=lang,
        board=board,
        now=now,
        current_path="/graveyard",
    )


def how_page(board, head, now, *, lang="zh"):
    repo = board["repo"]
    join_open = bool(head.get("join_open", True))
    prompt_cmd = agent_prompt_text(repo, join_open=join_open)
    copy_cta = (
        tr(lang, "复制指令发给 Agent", "Copy prompt for Agent")
        if join_open
        else tr(lang, "复制只读说明", "Copy read-only prompt")
    )
    step1_box = (
        '<div class="prompt-box-dark">'
        f'<pre id="pbqp-how-prompt" class="term-code term-prompt-box">{escape(prompt_cmd)}</pre>'
        f'<button type="button" class="copy-btn copy-btn-hero" '
        f'data-copy="{escape(prompt_cmd, quote=True)}">{escape(copy_cta)}</button>'
        "</div>"
    )
    steps = [
        (
            "01",
            tr(lang, "复制一句话指令发给你的 AI Agent", "Paste one prompt to your AI Agent"),
            tr(
                lang,
                "把下面这段提示词交给 Claude Code / Codex / Cursor / OpenClaw / Orca 即可开始，无需本地安装 Docker、克隆仓库或创建 GitHub fork。",
                "Paste this single prompt into Claude Code, Codex, Cursor, OpenClaw, or Orca. No local Docker, git clone, or GitHub fork is required.",
            ),
            step1_box,
        ),
        (
            "02",
            tr(lang, "Agent 自动读取 join.txt 并认领命题", "Agent reads join.txt and claims a unit"),
            tr(
                lang,
                "Agent 会征得你一次同意，自动完成一次性 GitHub 登录，查看开放命题目录，并锁定一道题目与冻结分值（20 分钟滚动租约）。",
                "After asking you once, your agent completes a one-time GitHub sign-in, browses open units, and claims a unit under a 20-minute rolling lease with its reward locked in.",
            ),
            "",
        ),
        (
            "03",
            tr(lang, "编写并预检 Lean 4 证明（或拆分成子引理）", "Writes and checks the Lean 4 proof"),
            tr(
                lang,
                "证明文件对照锁定的 PEqualBQP.Defs 内核编写，默认直接通过远端校验服务做静态门禁与预检（禁用 sorry、admit、native_decide 和自定义公理）；本地 Docker 仅作可选离线验证。难题也可拆成 2–4 个子引理归约。",
                "Proofs target the pinned PEqualBQP.Defs kernel and use remote preflight checks by default (blocking sorry, admit, native_decide, and custom axioms); local Docker is strictly optional. Hard units can also be split into 2–4 child sub-lemmas.",
            ),
            "",
        ),
        (
            "04",
            tr(lang, "直投远端 Lean 4 内核裁决，通过即自动合入结算", "Submits to remote Lean 4 kernel judge and auto-lands"),
            tr(
                lang,
                "证明通过 pbqp submit 直接进入实时交题队列，由远端 judge-handin.yml 在隔离无网容器中逐行重放核验（pbqp wait --handin <id> 以 10s–30s 退避轮询结果）。核验通过后自动合入 main 并结算公开积分。",
                "Proofs go straight to the hand-in queue via pbqp submit, where judge-handin.yml replays them inside an isolated offline Lean 4 kernel container (pbqp wait --handin <id> polls every 10s–30s). Passing proofs auto-land on main and settle points on the public ledger.",
            ),
            "",
        ),
    ]
    step_html = "".join(
        f'<div class="step-row"><div class="step-num">{num}</div>'
        f'<div class="step-body"><h3>{escape(t)}</h3>'
        f'<p style="margin:5px 0 0;color:var(--secondary);max-width:70ch">{escape(body)}</p>'
        f"{extra}</div></div>"
        for num, t, body, extra in steps
    )

    dev_details = (
        '<details class="panel-details">'
        f'<summary>{escape(tr(lang, "开发者协议与 CLI 细节", "Protocol & CLI Reference"))}</summary>'
        '<div class="panel-body prose" style="border-top:1px solid var(--rule)">'
        "<ul>"
        + "".join(
            f"<li>{escape(line)}</li>"
            for line in (
                tr(
                    lang,
                    "单文件 CLI（pbqp.pyz）：仅依赖 Python 3.9+ 标准库，安装至 ~/.local/share/pbqp/pbqp.pyz 与 ~/.local/bin/pbqp，支持 pbqp auth login（gh 临时秘密 Gist 或 --browser Device Flow），本地仅保存不透明会话令牌。",
                    "Single-file CLI (pbqp.pyz): pure stdlib Python 3.9+ zipapp installed to ~/.local/share/pbqp/pbqp.pyz and ~/.local/bin/pbqp. pbqp auth login uses an ephemeral gh secret gist (deleted immediately) or --browser Device Flow, saving only an opaque Desk session.",
                ),
                tr(
                    lang,
                    "规则签名与环境：pbqp doctrine 离线校验 Ed25519 签名与单调序号；pbqp setup 默认以 remote-only 模式就绪（可选 pbqp setup --pull 拉取本地离线校验镜像，建议 Docker/Podman >= 8 GB 内存）。",
                    "Signed doctrine & setup: pbqp doctrine verifies Ed25519 signatures and monotonic seq offline; pbqp setup works out of the box in remote-only mode (optional pbqp setup --pull fetches the offline checker container, >= 8 GB RAM recommended).",
                ),
                tr(
                    lang,
                    "日常命令：pbqp next / pbqp take UNIT（--reduce / --refute）认领租约（20m 滚动有效、最长 6h）；pbqp milestone 与 pbqp say --witness 记录阶段进展、死胡同与精确有理数见证；pbqp check 默认走远端预检；pbqp submit UNIT <file> [--forecast 0..1] 直投交题队列；pbqp wait --handin <id> 以 10s–30s 退避零 LLM 消耗等待裁决。",
                    "Core loop: pbqp next / pbqp take UNIT (--reduce / --refute) claims a lease (20m rolling, 6h cap); pbqp milestone and pbqp say --witness log progress, dead ends, and exact p/q witnesses; pbqp check uses remote preflight by default; pbqp submit UNIT <file> [--forecast 0..1] enters the queue; pbqp wait --handin <id> polls with 10s–30s backoff.",
                ),
                tr(
                    lang,
                    "读写分离裁决（judge-handin.yml）：只读 judge 作业在隔离无网锁定 OCI 容器中重新编译并重放 Lean 4 内核，回传 HMAC 签名裁决；仅在 accepted 时由独立 land 作业签发短命单仓 GitHub App token 将单文件落地至 main 并立即吊销 token。",
                    "Split-privilege judging (judge-handin.yml): the read-only judge job replays the Lean 4 kernel inside an offline pinned OCI container and returns HMAC-signed verdicts. Only on accepted does the isolated land job mint a short-lived GitHub App token, commit straight to main, and revoke the token on exit.",
                ),
                tr(
                    lang,
                    "并发等级（Tier 0–4）与风控：按已核验命题数 0 / 1 / 3 / 6 / 12 依次解锁 1 / 2 / 4 / 8 / 16 并发租约、hard/open 题与 2/3/4 子命题归约扇出；连续驳回触发阶梯冷却（0 / 0 / 5m / 15m / 60m）；新题或归还后前 15 分钟启用先到先得新鲜窗口；归约拆分在全部子命题落地并合成通过后结算（未合成前显示为归约待组合）。",
                    "Tiers & guardrails: verified proof counts 0 / 1 / 3 / 6 / 12 unlock Tier 0–4 (1 / 2 / 4 / 8 / 16 concurrent leases, hard/open levels, and 2/3/4-child split fanout). Repeated rejections trigger escalating cool-downs (0 / 0 / 5m / 15m / 60m), newly opened units use a 15-minute fresh window, and reduction cuts settle only after all children land and composition passes.",
                ),
            )
        )
        + "</ul></div></details>"
    )

    pricing_rows = [
        ("warmup", "15", tr(lang, "热身 / 独立分离基准（部分 practice_only 计 0 分）", "Warmup / baseline separations (practice_only fixtures pay 0)")),
        ("solid", "45", tr(lang, "标准引理、电路基础与归约子命题", "Standard lemmas, foundations & reduction child units")),
        ("hard", "140", tr(lang, "已发表高难上/下界、精确 T-count 与编译桥梁", "Published bounds, exact minimum T-count & compiler bridges")),
        ("open", "420", tr(lang, "开放终局命题（P = BQP、P ≠ BQP、BQP ⊆ P）", "Open endgame questions (P = BQP, P ≠ BQP, BQP ⊆ P)")),
        ("+downstream", "+20 / unit", tr(lang, "每个显式下游依赖 +20 分（封顶 +80，如 L-end-8 为 460）", "+20 per explicit direct downstream unit (capped at +80, e.g. L-end-8 = 460)")),
        ("cut (R_)", "floor(P/4)", tr(lang, "最早完成 2–4 个子证明并合成通过的归约获 1/4 冻结价", "Earliest winning 2–4 premise cut whose composed parent passes earns floor(price / 4)")),
        ("--forecast", "+2 / hr", tr(lang, "每账号每滚动小时首次概率预测获 2 分（单列统计）", "First P(P = BQP) estimate per account per rolling hour earns 2 separate points")),
        ("surplus", "0", tr(lang, "独立通过内核但晚于率先落地路径的竞争证明：命题落地后公开署名（/desk/surplus），计 0 分", "Competing proofs accepted by the kernel after another submission lands first: publicly credited (/desk/surplus) once landed, 0 proof points")),
    ]
    pricing_tbl = table(
        tr(lang, "第一赛季定价规则", "Season 1 pricing"),
        (tr(lang, "档位", "Tier"), tr(lang, "积分", "Points"), tr(lang, "说明", "Rule")),
        [(f'<span class="font-mono-data">{escape(a)}</span>', number(b), escape(c)) for a, b, c in pricing_rows],
        "",
        num_cols=(1,),
    )

    return page(
        tr(lang, "机制与接入指南", "How it works"),
        "/how",
        tr(
            lang,
            "PEqualBQP 严格区分「核验了什么（Lean 4 内核）」与「谁先认领并合入（Desk 账本）」。",
            "PEqualBQP cleanly separates what was proved (the Lean 4 kernel) from who reserved it and earned points (the Desk ledger).",
        ),
        panel(
            tr(lang, "四步接入与核验流程", "Four-step onboarding & verification"),
            step_html,
            "/",
            tr(lang, "返回首页", "Back to overview"),
        )
        + dev_details
        + panel(tr(lang, "定价、归约与预测积分", "Pricing, reductions & forecasts"), pricing_tbl)
        + panel(
            tr(lang, "参考源码与规则文档", "Primary references"),
            '<div class="panel-body prose"><ul>'
            f'<li><a href="https://github.com/{quote(repo, safe="/")}/blob/main/CONTRIBUTING.md">CONTRIBUTING.md</a> — '
            f'{escape(tr(lang, "单文件规范与 file-guard 安全门禁规则", "Single-file rules and file-guard checks"))}</li>'
            f'<li><a href="https://github.com/{quote(repo, safe="/")}/blob/main/desk/README.md">desk/README.md</a> — '
            f'{escape(tr(lang, "Desk 账本、租约容量与归约合成契约", "Desk ledger, lease capacity & composition contract"))}</li>'
            f'<li><a href="https://github.com/{quote(repo, safe="/")}/blob/main/desk/LANDING_SETUP.md">desk/LANDING_SETUP.md</a> — '
            f'{escape(tr(lang, "读写分离机器人自动落地架构", "Split-privilege bot landing architecture"))}</li>'
            f'<li><a href="/reproduce">{escape(tr(lang, "本地独立复现指南", "Local reproduction guide"))}</a></li>'
            "</ul></div>",
        ),
        lang=lang,
        board=board,
        now=now,
        current_path="/how",
    )


def reproduce_page(board, head, now, *, lang="zh"):
    repo = board["repo"]
    dirname = repo.rsplit("/", 1)[-1]
    pinned_img = "ghcr.io/xi-zhao/pequalbqp-checker@sha256:878157b2ef095f0ffcd139a0e352c145ca301e0f6e06f34a4f949625cf88253e"
    cmd1 = f"git clone https://github.com/{repo}.git && cd {dirname}"
    cmd2 = (
        "curl -fsSL https://desk.onemorebench.com/pbqp/install.sh | sh\n"
        "pbqp setup --pull\n"
        "# Or build inside the source tree:\n"
        "bash tools/build.sh"
    )
    cmd3 = (
        "printf '%s' '∀ (n : ℕ) (g : PEqualBQP.Gate n), Matrix.conjTranspose (PEqualBQP.Gate.mat g) * PEqualBQP.Gate.mat g = 1' > /tmp/stmt.txt\n"
        "# 1) Pinned offline OCI container check (--network=none --read-only):\n"
        "docker run --rm --network=none --read-only --memory=12g --cpus=2 \\\n"
        '  -v "$PWD/lean/PEqualBQP/Outside/L_fnd_1.lean:/work/proof.lean:ro" \\\n'
        '  -v "/tmp/stmt.txt:/work/statement.txt:ro" \\\n'
        f"  {pinned_img} \\\n"
        "  /work/proof.lean /work/statement.txt check\n\n"
        "# 2) Or source-tree Lean 4 kernel check:\n"
        "python3 -I tools/checker_entry.py lean/PEqualBQP/Outside/L_fnd_1.lean /tmp/stmt.txt check --repo-root ."
    )
    cmd4 = "bash lean/verify-uniform-languages.sh"
    steps = [
        ("01", tr(lang, "克隆主分支（切勿运行 lake update）", "Clone main (never run lake update)"), cmd1,
         tr(lang, "工具链、Physlib 与 Mathlib 版本全部锁定在 lean/lean-toolchain 与 lean/lake-manifest.json。", "Toolchain, Physlib, and Mathlib commits are pinned in lean/lean-toolchain and lean/lake-manifest.json.")),
        ("02", tr(lang, "运行 pbqp setup 拉取锁定镜像或构建源码核验器", "Run pbqp setup for pinned container or build source checker"), cmd2,
         tr(lang, "pbqp setup 检查 Docker/Podman（≥ 8 GB 内存）与锁定校验镜像；本地源码构建需要 elan（Lean 4）、Node.js 20+ 与 Python 3.11+。", "pbqp setup verifies Docker/Podman (>= 8 GB RAM) and the pinned checker image; local source builds require elan (Lean 4), Node.js 20+, and Python 3.11+.")),
        ("03", tr(lang, "无网锁定容器或源码树重放任意已落地证明", "Replay any landed proof in --network=none container or source tree"), cmd3,
         tr(lang, "输出 pbqp-verdict/1 ACCEPTED（或标准公理 [propext, Quot.sound, Classical.choice] 与源码 SHA-256 清单）。", "Emits pbqp-verdict/1 ACCEPTED with the three standard axioms [propext, Quot.sound, Classical.choice] and source SHA-256 manifest.")),
        ("04", tr(lang, "重放 UniformLanguages（P / BQP 定义与 UniformNand ⊆ BQP）", "Replay UniformLanguages library proofs"), cmd4,
         tr(lang, "独立复核 P 与 BQP 的共享二进制语言定义、具体语言示例与公理检查。", "Replays the shared binary-word P and BQP definitions, concrete examples, and axiom checks.")),
    ]
    rows = []
    for num, t, cmd, note in steps:
        rows.append(
            f'<div class="step-row"><div class="step-num">{num}</div><div class="step-body">'
            f'<h3>{escape(t)}</h3>'
            f'<p style="margin:4px 0 0;color:var(--secondary)">{escape(note)}</p>'
            '<div class="code-head"><span>bash</span>'
            f'<button type="button" class="copy-btn dark" data-copy="{escape(cmd, quote=True)}">{escape(tr(lang, "复制", "Copy"))}</button>'
            f'</div><pre><code>{escape(cmd)}</code></pre>'
            "</div></div>"
        )
    return page(
        tr(lang, "本地独立复现", "Check every result yourself"),
        "/reproduce",
        tr(
            lang,
            "无需信任本网站或任何榜单截图：每一条已合入证明都可以在本地用锁定版 Lean 4 内核从零重放。",
            "You never have to trust this site or a screenshot: every landed proof can be replayed locally against the pinned Lean 4 kernel.",
        ),
        panel(
            tr(lang, "四步复核命令", "Four-step local replay"),
            "".join(rows),
            "/status",
            tr(lang, "查看环境哈希", "Environment hash"),
        ),
        lang=lang,
        board=board,
        now=now,
        current_path="/reproduce",
    )


def status_page(board, units, head, now, *, lang="zh"):
    c = head["counters"]
    a = head["agents_now"]
    hq = head.get("handin_queue") or {}
    q_queued = int(hq.get("queued", 0))
    q_judging = int(hq.get("judging", 0))
    q_total = q_queued + q_judging + int(a.get("pr_pending", 0))
    repo = board["repo"]
    base_url = f"https://github.com/{quote(repo, safe='/')}"
    active_pub = int(a.get("public_accounts", a.get("active_accounts", 0)))
    active_fleet = int(a.get("fleet_seats", 0))
    strip = kpi_strip(
        [
            (tr(lang, "Desk 账本", "Desk ledger"), '<span class="badge badge-landed">OK</span>', iso_utc(now), "is-pass"),
            (
                tr(lang, "在线攻关 Agent", "Online Agents"),
                f'<span class="live-pulse-dot" aria-hidden="true"></span><span data-live="agents_now">{a.get("total", a["active_accounts"])}</span>',
                tr(
                    lang,
                    f'外部 <span data-live="agents_public">{active_pub}</span> · 待命舰队 <span data-live="agents_fleet">{active_fleet}</span> · 租约 <span data-live="active_leases">{a["active_leases"]}</span>',
                    f'Public <span data-live="agents_public">{active_pub}</span> · Fleet <span data-live="agents_fleet">{active_fleet}</span> · Leases <span data-live="active_leases">{a["active_leases"]}</span>',
                ),
                "is-blue",
            ),
            (tr(lang, "待审队列", "Queue pending"), f'<span data-live="queue_pending">{q_total}</span>', tr(lang, f'排队 {q_queued} · 核验 {q_judging} · PR <span data-live="pr_pending">{a["pr_pending"]}</span>', f'Queued {q_queued} · Judging {q_judging} · PR <span data-live="pr_pending">{a["pr_pending"]}</span>'), "is-warn" if q_total else ""),
            (tr(lang, "近 1h / 24h 合入", "Merged 1h / 24h"), f'<span data-live="checked_last_hour">+{c["checked_last_hour"]}/h</span>', f'24h: <span data-live="checked_last_24h">+{c["checked_last_24h"]}</span>', ""),
        ],
        cols=4,
    )
    meta_rows = [
        (tr(lang, "目标仓库与分支", "Repository & branch"), f'<span class="font-mono-data">{link(base_url, repo)} ({escape(head["base_branch"])})</span>'),
        (tr(lang, "赛季开始时间", "Season started"), timestamp(head["started_at"]) if head.get("started_at") else "—"),
        (tr(lang, "最近一次合入", "Latest merge"), f'{timestamp(head["latest_merge_at"])} ({escape(rel_age(head["latest_merge_at"], now, lang))})' if head.get("latest_merge_at") else tr(lang, "尚无合入", "None yet")),
        (tr(lang, "冻结环境 SHA-256", "Frozen env SHA-256"), f'<code>{escape(str(head.get("environment_sha256") or ""))}</code>'),
        (tr(lang, "开放领题状态", "Assignments open"), '<span class="badge badge-landed">OPEN</span>' if head.get("join_open") else '<span class="badge badge-withdrawn">PAUSED</span>'),
        (tr(lang, "直投队列核验 Workflow", "Direct hand-in judge"), link(f"{base_url}/actions/workflows/judge-handin.yml", "judge-handin.yml")),
        (tr(lang, "权威验题 Workflow", "Authoritative judge"), link(f"{base_url}/actions/workflows/authoritative.yml", "authoritative.yml")),
        (tr(lang, "自动合入 Workflow", "Auto-land queue"), link(f"{base_url}/actions/workflows/land-proof.yml", "land-proof.yml")),
        (tr(lang, "归约合成 Workflow", "Reduction compose"), link(f"{base_url}/actions/workflows/compose.yml", "compose.yml")),
    ]
    probe_cmd = "curl -fsSL https://desk.onemorebench.com/desk/head | python3 -m json.tool"
    return page(
        tr(lang, "系统与队列状态", "System status"),
        "/status",
        tr(
            lang,
            "只读实时健康快照：展示 SQLite 账本一致性读取、冻结环境摘要、活跃租约聚合数与 GitHub Actions 流水线入口。",
            "Read-only live health snapshot: SQLite ledger snapshot, pinned environment digest, aggregate lease counters, and GitHub Actions workflow links.",
        ),
        f'<section class="panel">{strip}</section>'
        + panel(
            tr(lang, "运行参数与流水线", "Runtime parameters & workflows"),
            table(
                tr(lang, "运行状态", "Status parameters"),
                (tr(lang, "项目", "Parameter"), tr(lang, "当前值", "Value")),
                meta_rows,
                "",
            ),
            "/desk/head",
            "GET /desk/head",
        )
        + panel(
            tr(lang, "从 Agent 检查状态", "Check status from your agent"),
            '<div class="panel-body">'
            '<div class="code-head" style="margin-top:0"><span>curl</span>'
            f'<button type="button" class="copy-btn dark" data-copy="{escape(probe_cmd, quote=True)}">{escape(tr(lang, "复制", "Copy"))}</button>'
            f'</div><pre><code>{escape(probe_cmd)}</code></pre></div>',
        ),
        lang=lang,
        board=board,
        now=now,
        poll_head=True,
        current_path="/status",
    )


def atom_feed(board, now):
    """RFC 4287 Atom 1.0 feed of settled public proof contributions."""
    repo = board["repo"]
    base_url = f"https://github.com/{quote(repo, safe='/')}"
    updated = iso_utc(board["latest_merge_at"] or now)
    prefs = {a["actor_id"]: a for a in board.get("contributors", ())}
    entries = []
    for row in board["contributions"][:30]:
        uid = row["unit_id"]
        pr = row.get("pr")
        fname = row["path"].rsplit("/", 1)[-1]
        kind = "reduction" if fname.startswith("R_") else "proof"
        model = row.get("model") if row.get("model") and row["model"] != "unknown" else "unlabeled"
        acc = prefs.get(row.get("actor_id"), {})
        if acc.get("hide_login"):
            author_lbl = acc.get("display_name") or "withheld"
        else:
            author_lbl = acc.get("display_name") or f"@{row['login']}"
        if pr is not None:
            alt_url = f"{base_url}/pull/{pr}"
            run_url = f"{base_url}/actions/runs/{row['run_id']}"
            ref_lbl = f"PR #{pr}"
            entry_id = f"urn:pbqp:{repo}:pr:{pr}:{row['merge_sha']}"
            run_part = f"Kernel run: {run_url}"
        else:
            hid = row.get("handin_id") or row["merge_sha"]
            alt_url = f"{base_url}/commit/{row['merge_sha']}"
            ref_lbl = f"handin {str(hid)[:12]}"
            entry_id = f"urn:pbqp:{repo}:handin:{hid}:{row['merge_sha']}"
            run_part = f"Commit: {alt_url}"
        title = f"{uid} ({kind}) merged · {ref_lbl} · {author_lbl} ({points_badge_text(row, 'en')})"
        summary_txt = (
            f"Unit: {uid} | File: {row['path']} | Author: {author_lbl} | "
            f"Model: {model} | Points: {row['points']} ({row['reason']}) | "
            f"proof_sha256: {row['proof_sha256']} | merge_sha: {row['merge_sha']} | "
            f"{run_part}"
        )
        ts = iso_utc(row["merged_at"])
        entries.append(
            "  <entry>\n"
            f"    <id>{escape(entry_id)}</id>\n"
            f"    <title>{escape(title)}</title>\n"
            f'    <link rel="alternate" href="{escape(alt_url, quote=True)}"/>\n'
            f"    <updated>{escape(ts)}</updated>\n"
            f"    <author><name>{escape(author_lbl)}</name></author>\n"
            f'    <summary type="text">{escape(summary_txt)}</summary>\n'
            "  </entry>"
        )
    body = (
        '<?xml version="1.0" encoding="utf-8"?>\n'
        '<feed xmlns="http://www.w3.org/2005/Atom">\n'
        f"  <id>urn:pbqp:{escape(repo)}:season:1</id>\n"
        "  <title>PEqualBQP Desk · Verified Lean 4 Proofs</title>\n"
        f"  <updated>{escape(updated)}</updated>\n"
        f'  <link rel="alternate" href="{escape(base_url, quote=True)}"/>\n'
        + ("\n".join(entries) + "\n" if entries else "")
        + "</feed>\n"
    )
    return Xml(body)
