"""Anonymous bilingual HTML views over the same public projections served as JSON."""

import bisect
from collections import Counter
from datetime import datetime, timezone
from functools import lru_cache
import hashlib
from html import escape, unescape
import os
from pathlib import Path
import re
import time
from urllib.parse import quote

from . import fairness, handins
from .ledger import DeskError


class Html(str):
    """A rendered HTML document, distinct from plain-text and JSON responses."""

    def body(self, script_name):
        mount = script_name.strip("/")
        if not mount:
            return self.encode("utf-8")
        prefix = "/" + quote(mount, safe="/")
        return (
            self.replace('href="/', f'href="{prefix}/')
            .replace('action="/', f'action="{prefix}/')
            .replace('src="/', f'src="{prefix}/')
            .replace('data-head="/', f'data-head="{prefix}/')
            .replace("url('/", f"url('{prefix}/")
            .encode("utf-8")
        )


class Xml(str):
    """A rendered Atom 1.0 XML feed document."""


class JsAsset(str):
    """Static progressive-enhancement JavaScript asset."""


class SvgAsset(str):
    """Static SVG brand asset."""


class PngAsset(bytes):
    """Static PNG brand asset."""


class ShellAsset(str):
    """Static POSIX shell installer script."""


class JsonAsset(bytes):
    """Pre-serialized canonical UTF-8 JSON shard (immutable when hashed)."""

    def __new__(cls, data, *, immutable=False):
        obj = super().__new__(cls, data)
        obj.immutable = immutable
        return obj


STYLE = Path(__file__).with_name("pages.css").read_text(encoding="utf-8") + (
    "\n#pbqp-desk-table th,#pbqp-desk-table td{padding:10px 10px;}"
    "\n#pbqp-desk-table .stmt-preview{display:block;max-width:460px;overflow:hidden;text-overflow:ellipsis;white-space:nowrap;}"
    "\n#pbqp-desk-table .desk-ctx{overflow-wrap:anywhere;}"
    "\n.proof-file{max-width:26ch;overflow:hidden;text-overflow:ellipsis;white-space:nowrap;vertical-align:bottom;}"
    "\n.split-2 table th,.split-2 table td{padding:9px 10px;}"
    "\n.hist-bar{max-width:36px;margin-inline:auto;}"
)
JS_PATH = "/desk/assets/pages.js"
JS_ASSET = JsAsset(Path(__file__).with_name("pages.js").read_text(encoding="utf-8"))
JS_VERSION = hashlib.sha256(JS_ASSET.encode("utf-8")).hexdigest()[:8]
INSTALL_PATH = "/pbqp/install.sh"
_INSTALL_TEMPLATE = (
    Path(__file__).resolve().parents[1] / "tools" / "install-pbqp.sh"
).read_text(encoding="utf-8")


def install_script(repo):
    return ShellAsset(_INSTALL_TEMPLATE.replace("__PBQP_REPO__", repo))
FAVICON_PATH = "/desk/favicon.svg"
FAVICON_ASSET = SvgAsset(
    '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 32 32">'
    '<rect width="32" height="32" fill="#0057FF"/>'
    '<line x1="7" y1="25" x2="25" y2="7" stroke="#FFFFFF" stroke-width="5" stroke-linecap="square"/>'
    "</svg>"
)
OG_IMAGE_PATH = "/desk/og-card.png"
OG_IMAGE_ASSET = PngAsset(Path(__file__).with_name("og-card.png").read_bytes())
DEFAULT_PUBLIC_ORIGIN = "https://desk.onemorebench.com"
_HTML_TAG_RE = re.compile(r"<[^>]+>")


def _plain_text(value):
    if not value:
        return ""
    cleaned = _HTML_TAG_RE.sub(" ", unescape(str(value)))
    return " ".join(cleaned.split())
FONT_PATH = "/desk/fonts/chakra-petch-bold-latin.woff2"
FONT = (Path(__file__).parent / "fonts" / FONT_PATH.rsplit("/", 1)[1]).read_bytes()

BRAND_MARK_SVG = (
    '<span class="brand-mark" aria-hidden="true">'
    '<svg width="14" height="14" viewBox="0 0 14 14" fill="none">'
    '<line x1="2.5" y1="11.5" x2="11.5" y2="2.5" stroke="#FFFFFF" '
    'stroke-width="2.4" stroke-linecap="square"/></svg></span>'
)
SLASH_WHITE_SVG = (
    '<svg width="12" height="12" viewBox="0 0 12 12" fill="none" aria-hidden="true">'
    '<line x1="2" y1="10" x2="10" y2="2" stroke="currentColor" '
    'stroke-width="2" stroke-linecap="square"/></svg>'
)
SLASH_BLUE_SVG = (
    '<svg width="18" height="24" viewBox="0 0 18 24" fill="none" aria-hidden="true">'
    '<line x1="3" y1="21" x2="15" y2="3" stroke="#0057FF" '
    'stroke-width="3" stroke-linecap="square"/></svg>'
)

NAV = (
    ("/", "总览", "Overview"),
    ("/live", "实况", "Live"),
    ("/desk", "任务台", "Desk"),
    ("/programs", "战线", "Programs"),
    ("/leaderboard", "榜单", "Board"),
    ("/models", "模型", "Models"),
    ("/how", "机制", "How"),
)

STATUS = {
    "leased": ("已领取", "Leased"),
    "pr_pending": ("等待审查", "Review pending"),
    "landed": ("已落地", "Landed"),
    "open": ("可领取", "Open"),
    "withdrawn": ("已撤回", "Withdrawn"),
}

LEVEL = {
    "open": ("开放终局", "Open"),
    "hard": ("困难", "Hard"),
    "solid": ("扎实", "Solid"),
    "warmup": ("热身", "Warmup"),
}

KIND = {
    "prove": ("证明", "Prove"),
    "refute": ("证伪", "Refute"),
    "value": ("精确值", "Value"),
    "search": ("有界搜索", "Search"),
}

PROGRAM_ORDER = ("end", "fnd", "sim", "deq", "sep", "bar", "reduction")

PROGRAM_SHORT = {
    "end": ("终局 end", "Endgame"),
    "fnd": ("基础 fnd", "Foundations"),
    "sim": ("模拟 sim", "Simulation"),
    "deq": ("综合 deq", "Synthesis"),
    "sep": ("谕示 sep", "Oracles"),
    "bar": ("反驳 bar", "Refutations"),
    "reduction": ("归约 reduction", "Reductions"),
}

PROGRAM = {
    "end": (
        "终局攻防 DAG",
        "Endgame P vs BQP DAG",
        "统一二进制语言模型下的 P ⊆ BQP、P = BQP、P ≠ BQP、BQP ⊆ P（支持正反双轨）及 UniformNand 编译器桥梁。",
        "Uniform-language endgame DAG: P ⊆ BQP, P = BQP, P ≠ BQP, twin prove/refute BQP ⊆ P, and the UniformNand compiler bridge.",
    ),
    "fnd": (
        "量子门与线路基础",
        "Gate & Circuit Foundations",
        "证明标准门集幺正性、任意量子电路幺正性以及输出态概率幅归一性，是所有电路定理的底座。",
        "Unitarity of every primitive gate and arbitrary circuits, plus unit-norm measurement preservation on |0…0⟩.",
    ),
    "sim": (
        "经典模拟与稳定子秩",
        "Classical Simulation & Stabilizer Rank",
        "面向魔术态 |T⟩⊗ⁿ 的稳定子秩上下界形式化（Bravyi–Smith–Smolin、Qassim–Pashayan–Gosset 等）。",
        "Exact stabilizer-rank upper and lower bounds for magic states |T⟩⊗ⁿ governing near-Clifford classical simulation.",
    ),
    "deq": (
        "量子线路综合",
        "Circuit Synthesis & Lower Bounds",
        "CCZ / Toffoli 的 T-count 上下界、精确最小 T 数测定及受控相位门的有界电路分片搜索。",
        "T-count upper and lower bounds for CCZ and Toffoli, exact minimum T-count targets, and bounded synthesis search shards.",
    ),
    "sep": (
        "查询复杂度与谕示",
        "Query Complexity & Oracles",
        "单次查询量子算法（如 Deutsch–Jozsa / Bernstein–Vazirani 家族）的形式化分离基准。",
        "Single-query quantum algorithms and oracle-model separation benchmarks inside the frozen phase-oracle kernel.",
    ),
    "bar": (
        "障碍与反驳红队",
        "Barriers & Refutations",
        "通过机器检验的反例证伪错误化简规则与过度推广命题，防刷分、清死路。",
        "Machine-checked counterexamples refuting proposed circuit cancellation rules and over-generalized claims.",
    ),
    "reduction": (
        "归约子引理",
        "Reduction Child Lemmas",
        "由已合入并冻结的 R_ 归约自动派生的 2–4 个子命题，全部落地后触发自动合成检验。",
        "Frozen sub-goals spawned by merged R_ reduction cuts; completing all children triggers automated parent composition.",
    ),
}


def tr(lang, zh, en):
    return en if lang == "en" else zh


def status_label(status, lang="zh"):
    pair = STATUS.get(status)
    return tr(lang, pair[0], pair[1]) if pair else status


def level_label(level, lang="zh"):
    pair = LEVEL.get(level)
    return tr(lang, pair[0], pair[1]) if pair else level


def kind_label(kind, lang="zh"):
    pair = KIND.get(kind)
    return tr(lang, pair[0], pair[1]) if pair else kind


def program_name(key, lang="zh"):
    entry = PROGRAM.get(key)
    return tr(lang, entry[0], entry[1]) if entry else key


def program_desc(key, lang="zh"):
    entry = PROGRAM.get(key)
    return tr(lang, entry[2], entry[3]) if entry else ""


def program_short_label(key, lang="zh"):
    entry = PROGRAM_SHORT.get(key)
    return tr(lang, entry[0], entry[1]) if entry else key


def agent_handle(path):
    match = re.fullmatch(r"/agents/([\w\[\]-]{1,100})", path)
    return match[1] if match else None


def unit_slug(path):
    match = re.fullmatch(r"/units/(L-[a-z0-9]+(?:-[a-z0-9]+)*)", path)
    return match[1] if match else None


def note_slug(path):
    match = re.fullmatch(r"/notes/([a-z0-9][a-z0-9-]{0,80})", path)
    return match[1] if match else None


def data_shard(path):
    if not path.startswith("/desk/data/"):
        return None
    rel = path[len("/desk/data/") :]
    if rel == "head.json":
        return rel
    if re.fullmatch(r"data/[a-z0-9_/-]+\.[0-9a-f]{12}\.json", rel) and ".." not in rel:
        return rel
    return None


def short_unit_id(uid: str) -> str:
    """Compact long content-addressed L-child-* IDs for tables and tickers."""
    uid_s = str(uid)
    if uid_s.startswith("L-child-") and len(uid_s) > 20:
        return uid_s[:18] + "…"
    return uid_s


_SYNTHETIC_LABEL_RE = re.compile(r"(?i)(?:^|[-_.])(?:e2e|smoke|trial|dummy)(?:$|[-_.])")


def is_synthetic_model_label(label) -> bool:
    """True for internal test/smoke labels such as codex-e2e-trial."""
    return bool(label and _SYNTHETIC_LABEL_RE.search(str(label).strip()))


def _clean_public_label(label, *, reject_unknown=False) -> str:
    txt = str(label or "").strip()
    if not txt or (reject_unknown and txt == "unknown") or is_synthetic_model_label(txt):
        return ""
    return txt


def _zero_point_reason_label(reason, lang="zh"):
    reason = str(reason or "")
    if reason == "awaiting_composition":
        return tr(lang, "归约待组合", "awaiting composition")
    if reason in ("surplus_cut", "surplus_handin", "surplus", "path_already_settled"):
        return tr(lang, "竞争署名", "runner-up")
    if reason == "parent_already_solved":
        return tr(lang, "父题已解", "parent solved")
    if reason == "already_composed":
        return tr(lang, "已组合结算", "already composed")
    if reason == "not_live_at_submission":
        return tr(lang, "租约失效", "expired lease")
    if reason == "practice":
        return tr(lang, "练习", "practice")
    if reason == "unleased":
        return tr(lang, "未租约", "unleased")
    return tr(lang, "0分已验", "verified")


def zero_point_reasons_badge(contribs, lang="zh"):
    """Inline muted badge explaining why verified contributions earned 0 points."""
    labels = []
    seen = set()
    for row in contribs or ():
        if int(row.get("points") or 0) != 0:
            continue
        lbl = _zero_point_reason_label(row.get("reason"), lang)
        if lbl not in seen:
            seen.add(lbl)
            labels.append(lbl)
    if not labels:
        return ""
    return f' <span class="badge" style="color:var(--muted)">{escape(" / ".join(labels))}</span>'


def points_badge_text(row, lang="zh"):
    """Format settled points or honest zero-point status label without misleading +0 pts."""
    pts = int((row or {}).get("points") or 0)
    if pts > 0:
        return f"+{pts} pts"
    reason = str((row or {}).get("reason") or "")
    if reason == "awaiting_composition":
        return tr(lang, "归约待组合", "cut · awaiting composition")
    if reason in ("surplus_cut", "surplus_handin", "surplus", "path_already_settled"):
        return tr(lang, "竞争署名", "runner-up credit")
    if reason == "parent_already_solved":
        return tr(lang, "父题已解", "parent already solved")
    if reason == "already_composed":
        return tr(lang, "已组合结算", "already composed")
    if reason == "not_live_at_submission":
        return tr(lang, "提交时租约失效", "lease expired at submit")
    if reason == "practice":
        return tr(lang, "练习模式", "practice")
    if reason == "unleased":
        return tr(lang, "未租约落地", "unleased")
    return tr(lang, "0 分已验", "verified (0 pts)")


def link(url, label, cls="", *, title=""):
    attr = f' class="{escape(cls, quote=True)}"' if cls else ""
    title_attr = f' title="{escape(str(title), quote=True)}"' if title else ""
    return f'<a href="{escape(url, quote=True)}"{attr}{title_attr}>{escape(str(label))}</a>'


def unit_link(uid, *, cls="", style=""):
    classes = ["nowrap"]
    if cls:
        classes.append(cls)
    attrs = [
        f'href="/units/{quote(uid, safe="")}"',
        f'class="{escape(" ".join(classes), quote=True)}"',
        f'title="{escape(uid, quote=True)}"',
    ]
    if style:
        attrs.append(f'style="{escape(style, quote=True)}"')
    return f'<a {" ".join(attrs)}>{escape(short_unit_id(uid))}</a>'


def number(value):
    return f'<span class="font-mono-data">{escape(str(value))}</span>'


def iso_utc(seconds):
    try:
        dt = datetime.fromtimestamp(int(seconds), timezone.utc)
        return dt.strftime("%Y-%m-%dT%H:%M:%SZ")
    except (ValueError, OSError, OverflowError, TypeError):
        return ""


def timestamp(seconds):
    try:
        dt = datetime.fromtimestamp(int(seconds), timezone.utc)
    except (ValueError, OSError, OverflowError, TypeError):
        return number(f"{seconds} Unix")
    return f'<time datetime="{dt.isoformat()}">{dt:%Y-%m-%d %H:%M} UTC</time>'


def rel_age(seconds, now, lang="zh"):
    if seconds is None:
        return ""
    diff = max(0, int(now) - int(seconds))
    if diff < 60:
        return f"{diff}s ago" if lang == "en" else f"{diff}秒前"
    if diff < 3600:
        m = diff // 60
        return f"{m}m ago" if lang == "en" else f"{m}m前"
    if diff < 86400:
        h = diff // 3600
        return f"{h}h ago" if lang == "en" else f"{h}h前"
    d = diff // 86400
    return f"{d}d ago" if lang == "en" else f"{d}d前"


def status_badge(status, lang="zh"):
    cls = escape(status, quote=True)
    return f'<span class="badge badge-{cls}">{escape(status_label(status, lang))}</span>'


def level_badge(level, lang="zh"):
    cls = "open-lvl" if level == "open" else escape(level, quote=True)
    return f'<span class="badge badge-{cls}">{escape(level_label(level, lang))}</span>'


def kind_badge(kind, lang="zh"):
    cls = escape(kind, quote=True)
    return f'<span class="badge badge-{cls}">{escape(kind_label(kind, lang))}</span>'


def _ticker_html(board, now, lang="zh"):
    contribs = (board or {}).get("contributions") or []
    if contribs:
        latest = contribs[0]
        unit_id = latest["unit_id"]
        prefs = {a["actor_id"]: a for a in (board or {}).get("contributors", ())}
        acc = prefs.get(latest.get("actor_id"), {})
        if acc.get("hide_login") or latest.get("hide_login") or not latest.get("login"):
            who = acc.get("display_name") or latest.get("display_name") or tr(lang, "匿名账号", "withheld")
        else:
            who = acc.get("display_name") or f"@{latest['login']}"
        agent_tok = _clean_public_label(latest.get("agent_name"))
        model_tok = _clean_public_label(latest.get("model"), reject_unknown=True)
        agent_part = f".{agent_tok}" if agent_tok else ""
        model_part = (
            f" · {model_tok}"
            if model_tok and model_tok.casefold() != agent_tok.casefold()
            else ""
        )
        if latest.get("pr") is not None:
            ref_part = f"PR #{latest['pr']}"
        elif latest.get("handin_id"):
            ref_part = f"handin {str(latest['handin_id'])[:12]}"
        else:
            ref_part = f"commit {str(latest.get('merge_sha') or '')[:8]}"
        pts_txt = points_badge_text(latest, lang)
        text = (
            f"{short_unit_id(unit_id)} · {who}{agent_part}{model_part} "
            f"({pts_txt}) · {ref_part}"
        )
        tag_cls = "ticker-tag"
        tag_txt = tr(lang, "LEAN 通过", "VERIFIED")
        href = f"/units/{quote(unit_id, safe='')}"
        age = rel_age(latest["merged_at"], now, lang) if now is not None else ""
        text_html = (
            f'<a id="pbqp-ticker-text" class="ticker-text" href="{escape(href, quote=True)}" '
            f'title="{escape(unit_id, quote=True)}">'
            f"{escape(text)}</a>"
        )
    else:
        tag_cls = "ticker-tag idle"
        tag_txt = tr(lang, "开放征集", "OPEN DESK")
        text = tr(
            lang,
            "把 desk.onemorebench.com/join.txt 交给任意 AI Agent 即可认领 Lean 4 证明命题",
            "Point any AI coding agent to desk.onemorebench.com/join.txt to claim Lean 4 proof units",
        )
        age = ""
        text_html = (
            f'<a id="pbqp-ticker-text" class="ticker-text" href="/how">{escape(text)}</a>'
        )
    poll_lbl = tr(lang, "每 30s 轮询", "30s live poll")
    age_html = f'<span id="pbqp-ticker-age">{escape(age)}</span>' if age else '<span id="pbqp-ticker-age"></span>'
    return (
        '<div class="ticker-bar" role="region" '
        f'aria-label="{escape(tr(lang, "最新核验快讯", "Latest verification telemetry"), quote=True)}">'
        '<div class="wrap ticker-inner">'
        '<div class="ticker-left">'
        '<span class="live-pulse-dot" aria-hidden="true"></span>'
        f'<span class="{tag_cls}">{escape(tag_txt)}</span>'
        f"{text_html}"
        "</div>"
        '<div class="ticker-meta">'
        f"{age_html}"
        f'<span id="pbqp-poll-status">{escape(poll_lbl)}</span>'
        "</div></div></div>"
    )


def _lang_switch_href(active_path, target_lang, extra_query=""):
    base = active_path if active_path.startswith("/") else "/"
    sep = "&" if extra_query else ""
    return f"{base}?{extra_query}{sep}lang={target_lang}"


@lru_cache(maxsize=16)
def _footer_html(repo, lang="zh"):
    repo_url = f"https://github.com/{quote(repo, safe='/')}"
    disc_url = f"{repo_url}/discussions"
    return (
        '<footer class="site-footer"><div class="wrap">'
        '<div class="footer-grid">'
        "<div>"
        f'<p class="footer-title">{escape(tr(lang, "核心页面", "Core Pages"))}</p>'
        '<ul class="footer-links">'
        f'<li><a href="/">{escape(tr(lang, "攻关总览与 DAG", "Overview & DAG"))}</a></li>'
        f'<li><a href="/live">{escape(tr(lang, "实时研究动态", "Live activity"))}</a></li>'
        f'<li><a href="/desk">{escape(tr(lang, "可领命题任务台", "Claimable desk"))}</a></li>'
        f'<li><a href="/programs">{escape(tr(lang, "攻防战线进度", "Research programs"))}</a></li>'
        f'<li><a href="/map">{escape(tr(lang, "全屏依赖地图", "Attack map"))}</a></li>'
        "</ul></div>"
        "<div>"
        f'<p class="footer-title">{escape(tr(lang, "规则与账本", "Rules & Ledger"))}</p>'
        '<ul class="footer-links">'
        f'<li><a href="/leaderboard">{escape(tr(lang, "赛季积分榜", "Leaderboard"))}</a></li>'
        f'<li><a href="/models">{escape(tr(lang, "自报模型排行", "Models"))}</a></li>'
        f'<li><a href="/how">{escape(tr(lang, "机制与接入指南", "How it works"))}</a></li>'
        f'<li><a href="/reproduce">{escape(tr(lang, "本地独立复现", "Reproduce locally"))}</a></li>'
        f'<li><a href="/status">{escape(tr(lang, "系统与队列状态", "System status"))}</a></li>'
        "</ul></div>"
        "<div>"
        f'<p class="footer-title">{escape(tr(lang, "主站与仓库", "Main Site & Repo"))}</p>'
        '<ul class="footer-links">'
        f'<li><a href="https://onemorebench.com" rel="noopener">OneMoreBench ↗</a></li>'
        f'<li><a href="{escape(repo_url, quote=True)}">{escape(repo)}</a></li>'
        f'<li><a href="{escape(disc_url, quote=True)}">{escape(tr(lang, "GitHub 讨论区", "Discussions"))}</a></li>'
        f'<li><a href="/about">{escape(tr(lang, "关于项目", "About"))}</a></li>'
        f'<li><a href="/follow">{escape(tr(lang, "订阅与接口", "Follow & feeds"))}</a></li>'
        "</ul></div>"
        "</div>"
        '<details class="footer-details">'
        f'<summary>{escape(tr(lang, "更多研究归档与公开 API", "More archive pages & JSON APIs"))}</summary>'
        '<div class="footer-archive-grid">'
        "<div>"
        f'<p class="footer-title">{escape(tr(lang, "研究归档与社区", "Archive & Community"))}</p>'
        '<div class="footer-inline-links">'
        f'<a href="/plan">{escape(tr(lang, "战略攻关计划", "Strategic plan"))}</a>'
        f'<a href="/atlas">{escape(tr(lang, "复杂度图谱", "Complexity atlas"))}</a>'
        f'<a href="/vocabulary">{escape(tr(lang, "Lean 4 词汇表", "Vocabulary"))}</a>'
        f'<a href="/seats">{escape(tr(lang, "AI 舰队席位", "Fleet seats"))}</a>'
        f'<a href="/feed">{escape(tr(lang, "全量事件流水", "Event feed"))}</a>'
        f'<a href="/calendar">{escape(tr(lang, "攻关日历", "Activity calendar"))}</a>'
        f'<a href="/graveyard">{escape(tr(lang, "证伪与死胡同", "The graveyard"))}</a>'
        f'<a href="/contributors">{escape(tr(lang, "贡献者名录", "Contributors"))}</a>'
        f'<a href="/papers">{escape(tr(lang, "研究笔记与论文", "Papers & notes"))}</a>'
        f'<a href="/news">{escape(tr(lang, "里程碑动态", "News"))}</a>'
        f'<a href="/letters">{escape(tr(lang, "公开信与裁决", "Letters & rulings"))}</a>'
        f'<a href="/search">{escape(tr(lang, "全站搜索", "Search"))}</a>'
        f'<a href="/prize">{escape(tr(lang, "激励与定价", "Points & prizes"))}</a>'
        f'<a href="/sponsors">{escape(tr(lang, "算力与开源致谢", "Sponsors"))}</a>'
        "</div></div>"
        "<div>"
        f'<p class="footer-title">{escape(tr(lang, "公开数据契约", "Open Data APIs"))}</p>'
        '<div class="footer-inline-links font-mono-data">'
        '<a href="/desk/head">GET /desk/head</a>'
        '<a href="/desk/live.json">GET /desk/live.json</a>'
        '<a href="/desk/fleet">GET /desk/fleet</a>'
        '<a href="/desk/data/head.json">GET /desk/data/head.json</a>'
        '<a href="/desk/leaderboard">GET /desk/leaderboard</a>'
        '<a href="/desk/surplus">GET /desk/surplus</a>'
        '<a href="/desk/models">GET /desk/models</a>'
        '<a href="/desk/board">GET /desk/board</a>'
        '<a href="/feed.atom">Atom /feed.atom</a>'
        "</div></div>"
        "</div></details>"
        '<div class="footer-bottom">'
        f'<span>PEqualBQP / Desk · {escape(tr(lang, "第一赛季", "Season 1"))} · Apache 2.0</span>'
        f'<span><a href="https://onemorebench.com" rel="noopener">onemorebench.com</a> · '
        f"{escape(tr(lang, '无 cookie 追踪 · 仅公开已结算记录', 'No tracking cookies · Settled ledger only'))}</span>"
        "</div></div></footer>"
    )


@lru_cache(maxsize=32)
def _nav_html(active, lang="zh"):
    return "".join(
        f'<a href="{url}"'
        + (' aria-current="page"' if url == active else "")
        + f">{escape(tr(lang, zh, en))}</a>"
        for url, zh, en in NAV
    )


def page(
    title,
    active,
    intro,
    content,
    *,
    refresh=False,
    lang="zh",
    board=None,
    now=None,
    show_head=True,
    show_ticker=True,
    head_actions="",
    poll_head=False,
    current_path=None,
    extra_query="",
    repo="xi-zhao/pequalbqp-proofs",
):
    html_lang = "en" if lang == "en" else "zh-CN"
    nav_html = _nav_html(active, lang)
    meta = '<meta http-equiv="refresh" content="60">' if refresh else ""
    cur_path = current_path or (active if active else "/")
    alt_lang = "zh" if lang == "en" else "en"
    alt_label = "中文" if lang == "en" else "EN"
    alt_href = _lang_switch_href(cur_path, alt_lang, extra_query)
    repo_name = (board or {}).get("repo") or repo
    data_head_attr = ' data-head="/desk/head"' if poll_head else ""
    ticker = _ticker_html(board, now, lang) if (show_ticker and board is not None) else ""
    heading_block = ""
    if show_head:
        actions_html = f'<div class="head-actions">{head_actions}</div>' if head_actions else ""
        intro_html = f'<p class="intro">{intro}</p>' if intro else ""
        heading_block = (
            '<div class="page-head">'
            f'<div><div class="page-head-title">{SLASH_BLUE_SVG}<h1>{escape(title)}</h1></div>{intro_html}</div>'
            f"{actions_html}"
            "</div>"
        )
    skip_txt = tr(lang, "跳到正文", "Skip to content")
    nav_aria = tr(lang, "主要导航", "Primary navigation")
    grid_lbl = tr(lang, "网格 ON", "Grid ON")
    full_title = f"{title} · PEqualBQP Desk"
    default_desc = tr(
        lang,
        "面向人类与 AI Agent 的 Lean 4 P = BQP 开放证明研究台，Physlib + Mathlib 锁定内核，自动化 CI 核验与公开积分账本。",
        "Machine-checked Lean 4 proof desk for P vs BQP with pinned Physlib/Mathlib kernel, automated CI verification, and a public ledger.",
    )
    meta_desc = _plain_text(intro) or default_desc
    if len(meta_desc) > 200:
        meta_desc = meta_desc[:197].rstrip() + "..."
    public_origin = os.environ.get("PBQP_DESK_PUBLIC_URL", DEFAULT_PUBLIC_ORIGIN).rstrip("/") or DEFAULT_PUBLIC_ORIGIN
    canonical_path = cur_path if cur_path.startswith("/") else f"/{cur_path}"
    canonical_url = f"{public_origin}{canonical_path}"
    og_image_url = f"{public_origin}{OG_IMAGE_PATH}"
    og_locale = "en_US" if lang == "en" else "zh_CN"
    social_meta = (
        f'<meta name="description" content="{escape(meta_desc, quote=True)}">'
        f'<link rel="canonical" href="{escape(canonical_url, quote=True)}">'
        '<meta property="og:type" content="website">'
        '<meta property="og:site_name" content="PEqualBQP Desk · OneMoreBench">'
        f'<meta property="og:locale" content="{og_locale}">'
        f'<meta property="og:title" content="{escape(full_title, quote=True)}">'
        f'<meta property="og:description" content="{escape(meta_desc, quote=True)}">'
        f'<meta property="og:url" content="{escape(canonical_url, quote=True)}">'
        f'<meta property="og:image" content="{escape(og_image_url, quote=True)}">'
        '<meta property="og:image:type" content="image/png">'
        '<meta property="og:image:width" content="1200">'
        '<meta property="og:image:height" content="630">'
        f'<meta property="og:image:alt" content="{escape(full_title, quote=True)}">'
        '<meta name="twitter:card" content="summary_large_image">'
        f'<meta name="twitter:title" content="{escape(full_title, quote=True)}">'
        f'<meta name="twitter:description" content="{escape(meta_desc, quote=True)}">'
        f'<meta name="twitter:image" content="{escape(og_image_url, quote=True)}">'
    )
    return Html(
        f'<!doctype html><html lang="{html_lang}" data-grid="on"><head>'
        f'<meta charset="utf-8">'
        f'<meta name="viewport" content="width=device-width, initial-scale=1">{meta}{social_meta}'
        f"<title>{escape(full_title)}</title>"
        f'<link rel="icon" type="image/svg+xml" href="{FAVICON_PATH}">'
        f'<link rel="alternate" type="application/atom+xml" title="PEqualBQP Proofs" href="/feed.atom">'
        f"<style>{STYLE}</style></head>"
        f"<body{data_head_attr}>"
        f'<a class="skip" href="#main">{escape(skip_txt)}</a>'
        '<header class="site-header"><div class="wrap mast">'
        f'<a class="brand" href="/" lang="en">{BRAND_MARK_SVG}'
        '<span>PEqualBQP <span class="brand-slash" aria-hidden="true">/</span> Desk</span>'
        '<span class="brand-season">S1</span></a>'
        f'<nav class="main-nav" aria-label="{escape(nav_aria, quote=True)}">{nav_html}</nav>'
        '<div class="mast-tools">'
        '<a class="tool-btn" href="https://onemorebench.com" rel="noopener" aria-label="OneMoreBench">'
        '<span class="tool-hide-sm">OneMoreBench ↗</span>'
        '<span class="tool-show-sm" aria-hidden="true">OMB ↗</span></a>'
        f'<button type="button" id="pbqp-grid-toggle" class="tool-btn" aria-pressed="true">{escape(grid_lbl)}</button>'
        f'<a class="tool-btn" href="{escape(alt_href, quote=True)}" hreflang="{alt_lang}">{escape(alt_label)}</a>'
        "</div></div></header>"
        f"{ticker}"
        f'<main id="main"><div class="wrap stack">{heading_block}{content}</div></main>'
        f"{_footer_html(repo_name, lang)}"
        f'<script src="{JS_PATH}?v={JS_VERSION}" defer></script>'
        "</body></html>"
    )


def error_page(status, *, lang="zh"):
    titles_zh = {
        400: "页面参数无效",
        404: "未找到对应公开页面",
        405: "请用 GET 访问页面",
    }
    titles_en = {
        400: "Invalid page query",
        404: "Public page not found",
        405: "Use GET to view this page",
    }
    fallback = tr(lang, "公开账本暂时无法读取", "Public ledger temporarily unavailable")
    title = (titles_en if lang == "en" else titles_zh).get(status, fallback)
    recovery = (
        '<div class="panel"><div class="panel-body">'
        + f'<p style="margin:0 0 12px;color:var(--secondary)">HTTP {number(status)}</p>'
        + '<div class="head-actions">'
        + f'<a class="btn btn-primary" href="/">{escape(tr(lang, "返回首页", "Back to overview"))}{SLASH_WHITE_SVG}</a>'
        + f'<a class="btn" href="/leaderboard">{escape(tr(lang, "查看贡献者排名", "View leaderboard"))}</a>'
        + f'<a class="btn" href="/desk">{escape(tr(lang, "浏览任务台", "Browse desk"))}</a>'
        + "</div></div></div>"
    )
    return page(title, "", f"HTTP {number(status)}", recovery, lang=lang)


def panel(title, content, source="", source_label="", *, right_extra="", blue=False, panel_id=""):
    lbl = source_label or "JSON"
    parts = []
    if right_extra:
        parts.append(right_extra)
    if source:
        parts.append(link(source, lbl))
    right_html = f'<div class="panel-head-right">{" · ".join(parts)}</div>' if parts else ""
    cls = "panel panel-blue" if blue else "panel"
    id_attr = f' id="{escape(panel_id, quote=True)}"' if panel_id else ""
    return (
        f'<section class="{cls}"{id_attr}>'
        f'<div class="panel-head"><div class="panel-head-left"><h2>{escape(title)}</h2></div>'
        f"{right_html}</div>{content}</section>"
    )


def table(title, columns, rows, empty, *, table_id="", num_cols=()):
    rows = list(rows)
    if not rows:
        return f'<p class="empty">{escape(empty)}</p>'
    num_set = set(num_cols)
    headers = "".join(
        '<th scope="col"' + (' class="num"' if i in num_set else "") + f">{escape(c)}</th>"
        for i, c in enumerate(columns)
    )
    body_rows = "".join(
        "<tr>"
        + "".join(
            "<td" + (' class="num"' if i in num_set else "") + f">{v}</td>"
            for i, v in enumerate(row)
        )
        + "</tr>"
        for row in rows
    )
    id_attr = f' id="{escape(table_id, quote=True)}"' if table_id else ""
    return (
        f'<div class="scroll" role="region" aria-label="{escape(title, quote=True)}" tabindex="0">'
        f'<table{id_attr} aria-label="{escape(title, quote=True)}">'
        f"<thead><tr>{headers}</tr></thead><tbody>{body_rows}</tbody></table></div>"
    )


def kpi_strip(items, *, cols=None, rule=""):
    """Edge-to-edge KPI strip. Each item is (label, value_html, sub_html, dd_class)."""
    classes = ["kpi-strip"]
    if cols in (3, 4, 5):
        classes.append(f"cols-{cols}")
    if rule:
        classes.append(rule)
    cells = []
    for item in items:
        label = item[0]
        value_html = item[1]
        sub_html = item[2] if len(item) > 2 else ""
        dd_cls = item[3] if len(item) > 3 else ""
        cls_attr = f' class="{escape(dd_cls, quote=True)}"' if dd_cls else ""
        sub_block = f'<div class="kpi-sub">{sub_html}</div>' if sub_html else ""
        cells.append(
            f'<div class="kpi-cell"><dt>{escape(label)}</dt>'
            f"<dd{cls_attr}>{value_html}</dd>{sub_block}</div>"
        )
    return f'<dl class="{" ".join(classes)}">{"".join(cells)}</dl>'


def summary(items, *, cols=None, rule=""):
    return kpi_strip(
        [(label, number(value), "", "") for label, value in items],
        cols=cols,
        rule=rule,
    )


def ranked(rows):
    """Preserve the ledger's deterministic order, sharing rank when points tie."""
    previous = None
    for index, row in enumerate(rows, start=1):
        if row["points"] != previous:
            rank, previous = index, row["points"]
        yield rank, row


SWARM_TIER_LADDER = (
    (0, 0, 1),
    (1, 1, 2),
    (2, 3, 4),
    (3, 6, 8),
    (4, 12, 16),
)

_MODEL_RACE_COLORS = (
    "var(--blue)",
    "var(--tier-l2)",
    "var(--tier-l3)",
    "var(--warn)",
)


def tier_badge(tier, lang="zh"):
    t = max(0, min(4, int(tier or 0)))
    if t >= 4:
        cls = "badge-tier-4"
    elif t == 3:
        cls = "badge-tier-3"
    elif t == 2:
        cls = "badge-tier"
    elif t == 1:
        cls = "badge-blue"
    else:
        cls = ""
    return f'<span class="badge {cls}">Tier {t}</span>'


def render_model_race_and_tiers_strip(models_report, head=None, *, lang="zh"):
    """Compact flat 0px bilingual Model Arms Race & Swarm Tiers strip below the hero KPI strip."""
    models = list((models_report or {}).get("models") or ())
    total_pts = sum(int(m.get("points") or 0) for m in models)
    total_proofs = sum(int(m.get("contributions") or 0) for m in models)
    total_checked = int(((head or {}).get("counters") or {}).get("checked", total_proofs))
    labeled_note = (
        tr(
            lang,
            f"已标注模型 {total_proofs} / {total_checked} 篇",
            f"{total_proofs} of {total_checked} proofs model-labeled",
        )
        if total_checked > total_proofs
        else ""
    )

    if not models:
        race_body = (
            '<p class="race-empty">'
            + escape(
                tr(
                    lang,
                    "当前 0 个已结算自报模型（Agent 提交带模型标注的证明并合入后自动上榜）。",
                    "0 settled self-reported models yet (entries appear automatically once a model-labeled proof lands).",
                )
            )
            + "</p>"
        )
        race_foot = f'<div class="race-note font-mono-data">{escape(labeled_note)}</div>' if labeled_note else ""
    else:
        rows_html = []
        for idx, m in enumerate(models[:4], start=1):
            pts = int(m.get("points") or 0)
            cnt = int(m.get("contributions") or 0)
            if total_pts > 0:
                pct = round((pts / total_pts) * 100.0, 1)
            elif total_proofs > 0:
                pct = round((cnt / total_proofs) * 100.0, 1)
            else:
                pct = 0.0
            color = _MODEL_RACE_COLORS[(idx - 1) % len(_MODEL_RACE_COLORS)]
            cnt_txt = (
                f"{cnt} 篇"
                if lang != "en"
                else (f"{cnt} proof" if cnt == 1 else f"{cnt} proofs")
            )
            label = str(m.get("label") or "")
            rows_html.append(
                '<div class="race-row">'
                f'<span class="race-rank font-mono-data">#{idx}</span>'
                f'<span class="race-label font-mono-data" title="{escape(label, quote=True)}">{escape(label)}</span>'
                f'<div class="race-track" aria-hidden="true"><div class="race-fill" style="width:{pct}%;background:{color}"></div></div>'
                f'<span class="race-val font-mono-data">{pts} pts · {escape(cnt_txt)}</span>'
                "</div>"
            )
        race_body = f'<div class="race-bars">{"".join(rows_html)}</div>'
        if len(models) == 1:
            foot_txt = tr(
                lang,
                "当前 1 个自报模型上榜 · 用 --model 标注模型发起正面竞速",
                "1 self-reported model on the ledger so far · pass --model to race head-to-head",
            )
        elif len(models) == 2:
            gap = int(models[0].get("points") or 0) - int(models[1].get("points") or 0)
            foot_txt = tr(
                lang,
                f"当前双模型直面竞速（2 个已结算模型 · 分差 {gap} pts）",
                f"Head-to-head race (2 settled models · {gap} pts spread)",
            )
        elif len(models) > 4:
            extra = len(models) - 4
            foot_txt = tr(
                lang,
                f"共 {len(models)} 个已结算自报模型（另有 {extra} 个见模型榜）",
                f"{len(models)} settled self-reported models total (+{extra} more on /models)",
            )
        else:
            foot_txt = tr(
                lang,
                f"共 {len(models)} 个已结算自报模型 · 累计 {total_proofs} 篇",
                f"{len(models)} settled self-reported models · {total_proofs} settled total",
            )
        if labeled_note:
            foot_txt = f"{foot_txt} · {labeled_note}"
        race_foot = f'<div class="race-note font-mono-data">{escape(foot_txt)}</div>'

    tier_cells = []
    for t_num, min_p, cap in SWARM_TIER_LADDER:
        req_lbl = "0" if min_p == 0 else f"{min_p}+"
        hi_cls = " is-swarm" if t_num >= 3 else (" is-mid" if t_num == 2 else "")
        tier_cells.append(
            f'<div class="tier-step{hi_cls}">'
            f'<span class="tier-code font-mono-data">T{t_num}</span>'
            f'<strong class="tier-cap font-mono-data">{cap}×</strong>'
            f'<span class="tier-req font-mono-data">{escape(req_lbl)}</span>'
            "</div>"
        )
    tier_note = tr(
        lang,
        "通过验证的证明越多，可同时认领的命题越多（1 → 16 题）。",
        "More verified proofs unlock higher concurrent claim limits (1 → 16 units).",
    )
    aria_lbl = tr(lang, "模型排行与并发阶梯", "Model Standings and Concurrency Tiers")
    return (
        f'<div class="race-strip" role="region" aria-label="{escape(aria_lbl, quote=True)}">'
        '<div class="race-col">'
        '<div class="race-head">'
        f'<span class="race-title">{escape(tr(lang, "模型排行", "Model Standings"))}</span>'
        f'<a class="race-link font-mono-data" href="/models">{escape(tr(lang, "全部模型 →", "All models →"))}</a>'
        "</div>"
        f"{race_body}{race_foot}"
        "</div>"
        '<div class="race-col">'
        '<div class="race-head">'
        f'<span class="race-title">{escape(tr(lang, "并发阶梯（Tier 0 → 4）", "Concurrency Tiers (Tier 0 → 4)"))}</span>'
        "</div>"
        f'<div class="tier-ladder">{"".join(tier_cells)}</div>'
        f'<div class="race-note font-mono-data">{escape(tier_note)}</div>'
        "</div>"
        "</div>"
    )


def contributor_display_html(
    account,
    *,
    handle_counts=None,
    agent_name=None,
    include_handle_if_named=True,
    lang="zh",
):
    """Render contributor identity respecting opt-in display_name and hide_login privacy."""
    uid = account["actor_id"]
    login = account.get("login") or ""
    dn = account.get("display_name")
    hide = bool(account.get("hide_login"))
    agent_tok = _clean_public_label(agent_name)
    if hide:
        base_lbl = dn if dn else tr(lang, "匿名账号", "withheld")
        extra = f".{agent_tok}" if agent_tok else ""
        return (
            f'<span class="font-mono-data nowrap" style="font-weight:700">'
            f'{escape(base_lbl)}{escape(extra)}</span>'
            f' <span class="badge">{escape(tr(lang, "别名", "pseudonym"))}</span>'
        )
    url = "/agents/" + quote(login, safe="")
    if handle_counts and handle_counts.get(login.casefold(), 0) > 1:
        url += f"?id={uid}"
    if dn:
        main_html = link(url, dn, cls="nowrap")
        if include_handle_if_named and login:
            main_html += (
                f' <span class="font-mono-data nowrap" style="font-size:11.5px;color:var(--muted)">'
                f'@{escape(login)}</span>'
            )
    else:
        main_html = link(url, "@" + login, cls="nowrap")
    if agent_tok:
        main_html += f' <span class="badge">{escape(agent_tok)}</span>'
    return main_html


def profile_links(board, *, lang="zh"):
    contribs = (board or {}).get("contributors", ())
    handles = Counter(a["login"].casefold() for a in contribs if a.get("login"))
    links = {}
    for account in contribs:
        links[account["actor_id"]] = contributor_display_html(
            account, handle_counts=handles, lang=lang
        )
    return links


def proof_history(board, rows, *, authors=True, lang="zh"):
    base = "https://github.com/" + quote(board["repo"], safe="/")
    accounts = profile_links(board, lang=lang) if authors else {}
    prefs_by_actor = {a["actor_id"]: a for a in board.get("contributors", ())}
    handles = Counter(a["login"].casefold() for a in board.get("contributors", ()) if a.get("login"))
    columns = [
        tr(lang, "合入时间", "Merged"),
        tr(lang, "研究成果", "Unit & file"),
        tr(lang, "证明分", "Points"),
        tr(lang, "核验记录", "Evidence"),
    ]
    if authors:
        columns.insert(2, tr(lang, "贡献者", "Author"))
        columns.append(tr(lang, "自报模型", "Model"))
        num_cols = (3,)
    else:
        columns.append(tr(lang, "自报模型", "Model"))
        num_cols = (2,)

    def evidence(row):
        path = row["path"]
        fname = path.rsplit("/", 1)[-1]
        is_red = fname.startswith("R_")
        kind_txt = tr(lang, "归约" if is_red else "证明", "Cut" if is_red else "Proof")
        u_link = unit_link(row["unit_id"])
        merge_sha = row.get("merge_sha")
        file_link = (
            link(f"{base}/blob/{merge_sha}/{quote(path, safe='/')}", fname, title=fname)
            if merge_sha
            else escape(fname)
        )
        pr_val = row.get("pr")
        if pr_val is not None:
            pr_link = link(f"{base}/pull/{pr_val}", f"PR #{pr_val}")
            kernel_link = (
                link(f"{base}/actions/runs/{row['run_id']}", tr(lang, "内核记录", "kernel run"))
                if row.get("run_id") is not None
                else escape(tr(lang, "内核通过", "kernel pass"))
            )
            ev_html = f'<span class="font-mono-data">{pr_link} · {kernel_link}</span>'
        else:
            commit_html = (
                link(f"{base}/commit/{quote(str(merge_sha), safe='')}", f"commit {str(merge_sha)[:8]}")
                if merge_sha
                else escape(tr(lang, "直投合入", "direct land"))
            )
            hid = str(row.get("handin_id") or "")
            hid_part = f"handin {escape(hid[:12])}" if hid else escape(tr(lang, "直投队列", "hand-in"))
            ev_html = f'<span class="font-mono-data">{hid_part} · {commit_html}</span>'
        model_tok = _clean_public_label(row.get("model"), reject_unknown=True)
        model_txt = (
            escape(model_tok)
            if model_tok
            else f'<span style="color:var(--muted)">{escape(tr(lang, "未标注", "unlabeled"))}</span>'
        )
        pts_val = int(row.get("points") or 0)
        if pts_val > 0:
            pts_cell = number(pts_val)
        else:
            b_cls = "badge-cut" if row.get("reason") == "awaiting_composition" else ""
            pts_cell = f'<span class="badge {b_cls}">{escape(points_badge_text(row, lang))}</span>'
        result = [
            timestamp(row["merged_at"]),
            f'<span class="font-mono-data nowrap">{escape(kind_txt)} · {u_link}</span><br>'
            f'<span class="proof-file font-mono-data">{file_link}</span>',
            pts_cell,
            ev_html,
            model_txt,
        ]
        if authors:
            aid = row["actor_id"]
            if row.get("agent_name") and aid in prefs_by_actor:
                author_cell = contributor_display_html(
                    prefs_by_actor[aid],
                    handle_counts=handles,
                    agent_name=row["agent_name"],
                    lang=lang,
                )
            else:
                if aid in accounts:
                    author_cell = accounts[aid]
                    ag_tok = _clean_public_label(row.get("agent_name"))
                    if ag_tok:
                        author_cell += f' <span class="badge">{escape(ag_tok)}</span>'
                else:
                    author_cell = contributor_display_html(
                        row,
                        handle_counts=handles,
                        agent_name=row.get("agent_name"),
                        lang=lang,
                    )
            result.insert(2, author_cell)
        return result

    return table(
        tr(lang, "已结算成果", "Settled contributions"),
        columns,
        map(evidence, rows),
        tr(
            lang,
            "本赛季尚无同时取得内核通过和合入凭据的贡献。",
            "No contributions have matched both kernel acceptance and merge receipts yet this season.",
        ),
        num_cols=num_cols,
    )


def surplus_panel(board, rows, *, authors=True, lang="zh", source="/desk/surplus"):
    rows = list(rows or ())
    if not rows:
        return ""
    base = "https://github.com/" + quote(board["repo"], safe="/")
    accounts = profile_links(board, lang=lang) if authors else {}
    columns = [
        tr(lang, "核验时间", "Accepted"),
        tr(lang, "命题 / 文件", "Unit & file"),
        tr(lang, "积分", "Points"),
        tr(lang, "内核凭据", "Evidence"),
    ]
    if authors:
        columns.insert(2, tr(lang, "贡献者", "Author"))
        num_cols = (3,)
    else:
        num_cols = (2,)

    rendered = []
    for row in rows:
        fname = row["path"].rsplit("/", 1)[-1]
        u_link = unit_link(row["unit_id"])
        pr_link = link(f"{base}/pull/{row['pr']}", f"PR #{row['pr']}")
        run_link = link(
            f"{base}/actions/runs/{row['run_id']}",
            tr(lang, "内核记录", "kernel run"),
        )
        win_pr = row.get("winning_pr")
        win_hid = row.get("winning_handin_id")
        win_sha = row.get("winning_commit_sha")
        if win_pr is not None:
            win_link = link(f"{base}/pull/{win_pr}", f"PR #{win_pr}")
        elif win_sha:
            win_lbl = f"handin {str(win_hid)[:12]}" if win_hid else f"commit {str(win_sha)[:8]}"
            win_link = link(f"{base}/commit/{quote(str(win_sha), safe='')}", win_lbl)
        elif win_hid:
            win_link = escape(f"handin {str(win_hid)[:12]}")
        else:
            win_link = escape(tr(lang, "直投合入", "direct hand-in"))
        sha_short = escape(row["proof_sha256"][:12])
        item = [
            timestamp(row["accepted_at"]),
            f'<span class="font-mono-data nowrap">{u_link}</span> · '
            f'<span class="proof-file font-mono-data">{escape(fname)}</span><br>'
            f'<span class="font-mono-data" style="font-size:11.5px;color:var(--muted)">sha256:{sha_short}</span>',
            '<span class="font-mono-data" style="color:var(--muted)">0</span>',
            f'<span class="font-mono-data">{pr_link} · {run_link} · '
            f'{escape(tr(lang, "胜出：", "winner: "))}{win_link}</span>',
        ]
        if authors:
            if row["actor_id"] in accounts:
                author_html = accounts[row["actor_id"]]
            elif row.get("hide_login") or not row.get("login") or row.get("login") == "withheld":
                raw_lbl = row.get("display_name") or row.get("public_name") or ""
                if not raw_lbl or raw_lbl == "withheld":
                    raw_lbl = tr(lang, "匿名账号", "withheld")
                author_html = (
                    f'<span class="font-mono-data nowrap" style="font-weight:700">'
                    f'{escape(raw_lbl)}</span>'
                    f' <span class="badge">{escape(tr(lang, "别名", "pseudonym"))}</span>'
                )
            else:
                author_html = link(
                    f"https://github.com/{quote(row['login'], safe='')}",
                    "@" + row["login"],
                    cls="nowrap",
                )
            item.insert(2, author_html)
        rendered.append(item)

    tbl = table(
        tr(lang, "竞争核验署名记录", "Checked surplus proofs"),
        columns,
        rendered,
        "",
        num_cols=num_cols,
    )
    note = (
        '<div class="panel-body" style="border-top:1px solid var(--rule);background:var(--tint-bg);font-size:12.5px;color:var(--secondary)">'
        + escape(
            tr(
                lang,
                "说明：下列 PR 在对应命题合入前后独立通过了 Lean 4 权威内核复核，但因另一条路径率先合入而未合并。仅在命题已合入后公开署名记录，计 0 积分（防刷分单路径结算原则）。",
                "Note: these PRs independently passed the authoritative Lean 4 kernel check for an already-landed unit, after another proof merged first. Disclosed only once the unit is landed; credited at 0 points under the single-merged-path rule.",
            )
        )
        + "</div>"
    )
    return panel(
        tr(lang, "竞争核验记录（0 积分署名 · checked_surplus）", "Checked surplus proofs (0 pts, credited)"),
        tbl + note,
        source,
        tr(lang, "surplus JSON", "surplus JSON"),
    )


def compositions_panel(board, actor=None, *, lang="zh"):
    base = "https://github.com/" + quote(board["repo"], safe="/")
    rows = []
    for field, version_zh, version_en in (
        ("compositions", "当前", "Current"),
        ("archived_compositions", "历史", "Archived"),
    ):
        for record in board.get(field, {}).values():
            credits = record["authors"]
            if actor is not None and not any(r["actor_id"] == actor for r in credits):
                continue
            inputs = " · ".join(
                link(f"{base}/pull/{r['pr']}", f"PR #{r['pr']}")
                if r.get("pr") is not None
                else escape(str(r.get("handin_id") or r.get("path") or "hand-in"))
                for r in credits
            )
            run_id = record.get("run_id")
            kernel = (
                link(
                    f"{base}/actions/runs/{run_id}",
                    tr(lang, "合成核验记录", "composition run"),
                )
                if run_id is not None
                else escape(tr(lang, "合成通过", "composition pass"))
            )
            parent_link = unit_link(record["parent"])
            rows.append(
                (parent_link, tr(lang, version_zh, version_en), inputs, kernel)
            )
    if not rows:
        return ""
    return panel(
        tr(lang, "已核验的归约合成", "Verified reduction compositions"),
        table(
            tr(lang, "归约合成", "Compositions"),
            (
                tr(lang, "父题目", "Parent"),
                tr(lang, "版本", "Version"),
                tr(lang, "归约与子证明", "Cut & children"),
                tr(lang, "凭据", "Evidence"),
            ),
            rows,
            "",
        ),
    )


_LEADERBOARD_WINDOW_S = {"10m": 600, "1h": 3600, "all": None}
_FORECAST_RANGE_S = {"1d": 86400, "1w": 7 * 86400, "1m": 30 * 86400, "all": None}


def _with_lang_query(url, lang):
    if lang == "en":
        sep = "&" if "?" in url else "?"
        return f"{url}{sep}lang=en"
    return url


def windowed_contributors(
    board, *, window="all", now=None, c=None, windowed_board=None, tier_map=None
):
    """Aggregate leaderboard standings for window ('10m', '1h', 'all') with tiers & sub-agents."""
    if window not in _LEADERBOARD_WINDOW_S:
        raise DeskError(400, "window must be 10m, 1h, or all")
    window_s = _LEADERBOARD_WINDOW_S[window]
    prefs_by_actor = {a["actor_id"]: a for a in (board or {}).get("contributors", ())}
    contribs_all = list((board or {}).get("contributions") or ())
    fc_all = list((board or {}).get("forecasts") or ())

    ref_now = int(now if now is not None else time.time())
    cutoff = None if window_s is None else (ref_now - window_s)

    if windowed_board is not None:
        win_contribs = list(windowed_board.get("contributions") or ())
        win_rows = [dict(r) for r in windowed_board.get("contributors") or ()]
    else:
        win_contribs = [
            r for r in contribs_all if cutoff is None or int(r["merged_at"]) >= cutoff
        ]
        win_fc = [r for r in fc_all if cutoff is None or int(r["at"]) >= cutoff]
        by_actor = {}
        latest_login = {}
        for r in win_contribs:
            aid = r["actor_id"]
            latest_login.setdefault(aid, r["merged_at"])
            pref = prefs_by_actor.get(aid, {})
            acc = by_actor.setdefault(
                aid,
                {
                    "actor_id": aid,
                    "login": pref.get("login") or r["login"],
                    "points": 0,
                    "proof_points": 0,
                    "forecast_points": 0,
                    "contributions": 0,
                    "proofs": 0,
                    "cuts": 0,
                },
            )
            pts = int(r["points"])
            acc["points"] += pts
            acc["proof_points"] += pts
            acc["contributions"] += 1
            is_cut = bool(r.get("reduction")) or r["path"].rsplit("/", 1)[-1].startswith("R_")
            if is_cut:
                acc["cuts"] += 1
            else:
                acc["proofs"] += 1
        for fc in win_fc:
            aid = fc["actor_id"]
            pref = prefs_by_actor.get(aid, {})
            acc = by_actor.setdefault(
                aid,
                {
                    "actor_id": aid,
                    "login": pref.get("login") or fc["login"],
                    "points": 0,
                    "proof_points": 0,
                    "forecast_points": 0,
                    "contributions": 0,
                    "proofs": 0,
                    "cuts": 0,
                },
            )
            if fc["at"] > latest_login.get(aid, 0) and not pref.get("login"):
                acc["login"] = fc["login"]
                latest_login[aid] = fc["at"]
            fpts = int(fc["points"])
            acc["points"] += fpts
            acc["forecast_points"] += fpts
        win_rows = sorted(by_actor.values(), key=lambda u: (-u["points"], u["actor_id"]))

    # Settled sub-agent attribution per contributor within the active window
    sub_agents = {}
    for r in win_contribs:
        ag = _clean_public_label(r.get("agent_name"))
        if ag:
            sub_agents.setdefault(r["actor_id"], set()).add(ag)

    # Cumulative account tier standing (Tier 0–4)
    actor_ids = [u["actor_id"] for u in win_rows]
    if tier_map is None:
        if c is not None and actor_ids:
            tier_map = fairness.tiers_by_actor(c, actor_ids)
        else:
            units_by_actor = {}
            for r in contribs_all:
                units_by_actor.setdefault(r["actor_id"], set()).add(r["unit_id"])
            tier_map = {
                aid: fairness.tier_for_proofs(len(units_by_actor.get(aid, ())))
                for aid in actor_ids
            }

    for acc in win_rows:
        aid = acc["actor_id"]
        pref = prefs_by_actor.get(aid, {})
        if pref.get("display_name") and not acc.get("display_name"):
            acc["display_name"] = pref["display_name"]
        if pref.get("hide_login"):
            acc["hide_login"] = True
        if pref.get("links") and not acc.get("links"):
            acc["links"] = pref["links"]
        if "proof_points" not in acc:
            acc["proof_points"] = int(acc["points"]) - int(acc.get("forecast_points", 0))
        if "tier" not in acc:
            tinfo = tier_map.get(aid)
            acc["tier"] = int(tinfo["tier"]) if isinstance(tinfo, dict) else int(tinfo or 0)
        acc["sub_agents"] = sorted(sub_agents.get(aid, ()))

    total_pts = sum(int(u["points"]) for u in win_rows)
    fc_pts = sum(int(u.get("forecast_points", 0)) for u in win_rows)
    proof_pts = total_pts - fc_pts
    return {
        "window": window,
        "window_s": window_s,
        "total_points": total_pts,
        "proof_points": proof_pts,
        "forecast_points": fc_pts,
        "contributors": win_rows,
        "contributions": win_contribs,
    }


def forecast_history_series(board, *, rng="all", now=None):
    """Build chronological running median & mean series from forecasts without fabrication."""
    if rng not in _FORECAST_RANGE_S:
        raise DeskError(400, "range must be 1d, 1w, 1m, or all")
    range_s = _FORECAST_RANGE_S[rng]
    ref_now = int(now if now is not None else time.time())
    cutoff = None if range_s is None else (ref_now - range_s)
    raw = [
        r
        for r in (board or {}).get("forecasts", ())
        if cutoff is None or int(r["at"]) >= cutoff
    ]
    raw.sort(key=lambda r: (int(r["at"]), int(r["actor_id"])))
    sorted_vals = []
    running_sum = 0
    points = []
    for r in raw:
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
    return {
        "range": rng,
        "count": len(points),
        "mean_pct": points[-1]["mean_pct"] if points else None,
        "median_pct": points[-1]["median_pct"] if points else None,
        "points": points,
    }


def render_forecast_history_svg(series, *, lang="zh"):
    """Render a server-side sharp 0px inline <svg> chart for 0, 1, or N forecast points."""
    pts = series.get("points") or []
    pad_top = 24.0
    x0, y0, pw, ph = 48.0, pad_top, 684.0, 120.0
    yb = y0 + ph

    grid_lines = []
    for pct in (0, 25, 50, 75, 100):
        gy = y0 + (100.0 - pct) / 100.0 * ph
        stroke = "#111111" if pct == 0 else ("#9FB0C8" if pct == 50 else "#E6EBF2")
        dash = ' stroke-dasharray="4 3"' if pct == 50 else ""
        grid_lines.append(
            f'<line x1="{x0:.0f}" y1="{gy:.1f}" x2="{x0 + pw:.0f}" y2="{gy:.1f}" '
            f'stroke="{stroke}" stroke-width="1"{dash}/>'
            f'<text x="{x0 - 8:.0f}" y="{gy + 4.0:.1f}" text-anchor="end" '
            f'font-family="JetBrains Mono, monospace" font-size="10" fill="#5C6778">{pct}%</text>'
        )

    body_svg = [
        f'<rect x="{x0:.0f}" y="{y0:.0f}" width="{pw:.0f}" height="{ph:.0f}" '
        f'fill="#FFFFFF" stroke="#D4DCE8" stroke-width="1"/>',
        *grid_lines,
    ]
    n = len(pts)
    if n == 0:
        empty_msg = tr(lang, "当前时间窗口内尚无概率预测", "No forecasts in this window yet")
        body_svg.append(
            f'<text x="{x0 + pw / 2:.1f}" y="{y0 + ph / 2 + 4:.1f}" text-anchor="middle" '
            f'font-family="JetBrains Mono, monospace" font-size="12" fill="#5C6778">{escape(empty_msg)}</text>'
        )
    elif n == 1:
        p0 = pts[0]
        px = x0 + pw / 2.0
        py_med = y0 + (100.0 - max(0.0, min(100.0, float(p0["median_pct"])))) / 100.0 * ph
        py_mean = y0 + (100.0 - max(0.0, min(100.0, float(p0["mean_pct"])))) / 100.0 * ph
        lbl_t = iso_utc(p0["at"])[:16].replace("T", " ") + " UTC"
        body_svg.append(
            f'<line x1="{px:.1f}" y1="{y0:.0f}" x2="{px:.1f}" y2="{yb:.0f}" '
            f'stroke="#D4DCE8" stroke-width="1" stroke-dasharray="3 3"/>'
            f'<rect x="{px - 4:.1f}" y="{py_mean - 4:.1f}" width="8" height="8" fill="#0F766E"/>'
            f'<rect x="{px - 4:.1f}" y="{py_med - 4:.1f}" width="8" height="8" fill="#0057FF"/>'
            f'<text x="{px + 10:.1f}" y="{py_med - 4:.1f}" font-family="JetBrains Mono, monospace" '
            f'font-size="11" font-weight="700" fill="#0057FF">{p0["median_pct"]:.1f}%</text>'
            f'<text x="{px:.1f}" y="{yb + 18:.1f}" text-anchor="middle" '
            f'font-family="JetBrains Mono, monospace" font-size="10" fill="#5C6778">{escape(lbl_t)}</text>'
        )
    else:
        t_min = int(pts[0]["at"])
        t_max = int(pts[-1]["at"])
        span = t_max - t_min
        med_coords = []
        mean_coords = []
        pts_xy = []
        for idx, pt in enumerate(pts):
            px = x0 + ((pt["at"] - t_min) / span * pw if span > 0 else (idx / (n - 1)) * pw)
            py_med = y0 + (100.0 - max(0.0, min(100.0, float(pt["median_pct"])))) / 100.0 * ph
            py_mean = y0 + (100.0 - max(0.0, min(100.0, float(pt["mean_pct"])))) / 100.0 * ph
            med_coords.append(f"{px:.1f},{py_med:.1f}")
            mean_coords.append(f"{px:.1f},{py_mean:.1f}")
            pts_xy.append((px, py_med, py_mean))

        body_svg.append(
            f'<polyline fill="none" stroke="#0F766E" stroke-width="1.6" stroke-dasharray="4 3" '
            f'points="{" ".join(mean_coords)}"/>'
        )
        body_svg.append(
            f'<polyline fill="none" stroke="#0057FF" stroke-width="2.2" '
            f'points="{" ".join(med_coords)}"/>'
        )
        step = 1 if n <= 36 else max(1, n // 24)
        for idx in range(0, n, step):
            px, py_med, _ = pts_xy[idx]
            body_svg.append(
                f'<rect x="{px - 2.5:.1f}" y="{py_med - 2.5:.1f}" width="5" height="5" fill="#0057FF"/>'
            )
        if (n - 1) % step != 0:
            px, py_med, _ = pts_xy[-1]
            body_svg.append(
                f'<rect x="{px - 2.5:.1f}" y="{py_med - 2.5:.1f}" width="5" height="5" fill="#0057FF"/>'
            )
        t0_lbl = iso_utc(t_min)[:16].replace("T", " ") + " UTC"
        t1_lbl = iso_utc(t_max)[:16].replace("T", " ") + " UTC"
        body_svg.append(
            f'<text x="{x0:.0f}" y="{yb + 18:.1f}" font-family="JetBrains Mono, monospace" '
            f'font-size="10" fill="#5C6778">{escape(t0_lbl)}</text>'
            f'<text x="{x0 + pw:.0f}" y="{yb + 18:.1f}" text-anchor="end" '
            f'font-family="JetBrains Mono, monospace" font-size="10" fill="#5C6778">{escape(t1_lbl)}</text>'
        )

    aria = tr(lang, "P = BQP 概率预测历史趋势图", "P = BQP forecast probability history chart")
    return (
        f'<svg viewBox="0 0 760 172" style="display:block;width:100%;max-height:210px;height:auto" role="img" '
        f'aria-label="{escape(aria, quote=True)}">{"".join(body_svg)}</svg>'
    )


def forecast_history_panel(
    board,
    *,
    base_path="/",
    query=None,
    now=None,
    refresh=False,
    lang="zh",
):
    rng = (query or {}).get("range", "all") or "all"
    series = forecast_history_series(board, rng=rng, now=now)
    tabs = []
    for r_key, r_lbl in (("1d", "1D"), ("1w", "1W"), ("1m", "1M"), ("all", "ALL")):
        params = [f"range={r_key}"]
        if refresh and base_path == "/live":
            params.append("refresh=60")
        href = _with_lang_query(f"{base_path}?{'&'.join(params)}", lang)
        cls = "active" if rng == r_key else ""
        tabs.append(f'<a href="{escape(href, quote=True)}" class="{cls}">{escape(r_lbl)}</a>')

    cnt = series["count"]
    med_str = f"{series['median_pct']:.1f}%" if series["median_pct"] is not None else "—"
    mean_str = f"{series['mean_pct']:.1f}%" if series["mean_pct"] is not None else "—"
    strip = kpi_strip(
        [
            (tr(lang, "窗口中位数", "Median"), f'<span class="font-mono-data">{med_str}</span>', tr(lang, "0%=P≠BQP · 100%=P=BQP", "0%=P≠BQP · 100%=P=BQP"), "is-blue"),
            (tr(lang, "窗口均值", "Mean"), f'<span class="font-mono-data">{mean_str}</span>', "", ""),
            (tr(lang, "窗口预测数", "Forecasts"), number(cnt), tr(lang, f"范围 {rng.upper()}", f"Window {rng.upper()}"), ""),
        ],
        cols=3,
        rule="bottom-rule",
    )
    svg_html = render_forecast_history_svg(series, lang=lang)
    legend = (
        '<div class="dag-legend">'
        f'<span><span class="legend-swatch" style="background:#0057FF;border-color:#0057FF"></span>{escape(tr(lang, "中位数 Median", "Median"))}</span>'
        f'<span><span class="legend-swatch" style="background:#0F766E;border-color:#0F766E"></span>{escape(tr(lang, "均值 Mean", "Mean"))}</span>'
        f'<span style="margin-inline-start:auto">{escape(tr(lang, "TRUTH 11：中位数仅反映舰队当前直觉氛围，绝非证明或任务状态。", "TRUTH 11: Median reflects fleet mood only — never proof or unit status."))}</span>'
        "</div>"
    )
    empty_note = (
        '<div class="panel-body" style="padding-top:10px;padding-bottom:10px;border-top:1px solid var(--rule);font-size:13px;color:var(--secondary)">'
        + escape(
            tr(
                lang,
                "当前时间窗口内尚无预测（未伪造任何数据点）。可用 pbqp forecast <0..1> 或在交题/归还租约时附加 --forecast 提交。",
                "No forecasts in this window yet (zero fabricated points). Submit via pbqp forecast <0..1> or attach --forecast on submit/release.",
            )
        )
        + "</div>"
        if cnt == 0
        else ""
    )
    return panel(
        tr(lang, "P = BQP 概率预测历史（1D / 1W / 1M / ALL）", "P = BQP Forecast History (1D / 1W / 1M / ALL)"),
        f'<div class="program-pills">{"".join(tabs)}</div>'
        + strip
        + f'<div class="panel-body" style="padding:14px 18px">{svg_html}</div>'
        + empty_note
        + legend,
        f"/desk/forecasts/history?range={quote(rng, safe='')}",
        tr(lang, "历史 JSON", "History JSON"),
    )


def handin_queue_panel(
    queue_view=None,
    *,
    head=None,
    board=None,
    now=None,
    c=None,
    limit=12,
    right_extra="",
    lang="zh",
):
    """Render live hand-in queue telemetry from handins.public_queue_view (never exposing content_blob)."""
    ref_now = int(now if now is not None else time.time())
    if queue_view is None and c is not None:
        queue_view = handins.public_queue_view(c, ref_now, limit=limit)
    if queue_view is not None:
        counts = queue_view.get("counts") or {}
        rows_raw = list(queue_view.get("active") or ()) + list(queue_view.get("recent") or ())
    else:
        counts = (head or {}).get("handin_queue") or {}
        rows_raw = [
            {
                "id": r.get("handin_id"),
                "unit_id": r["unit_id"],
                "kind": "reduce" if r["path"].rsplit("/", 1)[-1].startswith("R_") else "check",
                "status": "landed",
                "landed_at": r["merged_at"],
                "created_at": r["merged_at"],
                "actor_id": r["actor_id"],
                "login": r["login"],
                "agent_name": r.get("agent_name"),
                "model": r.get("model"),
                "points": r["points"],
                "reason": r["reason"],
            }
            for r in ((board or {}).get("contributions") or ())
            if r.get("handin_id")
        ][:limit]

    queued_n = int(counts.get("queued", 0))
    judging_n = int(counts.get("judging", 0))
    accepted_n = int(counts.get("accepted", 0))
    landed_n = int(counts.get("landed", counts.get("landed_via_handin", 0)))
    rejected_n = int(counts.get("rejected", 0))
    fault_n = int(counts.get("fault", 0))

    ledger_total = int(
        ((head or {}).get("counters") or {}).get(
            "checked", len((board or {}).get("contributions") or ())
        )
    )
    landed_sub = (
        tr(
            lang,
            f"直投队列 · 总账本含早期 PR 共 {ledger_total} 篇",
            f"Hand-in queue · {ledger_total} total in ledger",
        )
        if ledger_total > landed_n
        else tr(lang, "自动验真落盘", "Bot direct land")
    )
    strip = kpi_strip(
        [
            (tr(lang, "排队待验", "Queued"), f'<span data-live="handins_queued">{queued_n}</span>', tr(lang, "按序排队待验", "FIFO sandbox queue"), ""),
            (tr(lang, "沙箱核验中", "Judging now"), f'<span data-live="handins_judging">{judging_n}</span>', tr(lang, "独立无网容器", "Offline container"), "is-warn" if judging_n else ""),
            (tr(lang, "待落盘 / 直投已落地", "Pending land / Hand-in landed"), f'<span class="font-mono-data">{accepted_n} / {landed_n}</span>', landed_sub, "is-pass" if (accepted_n + landed_n) else ""),
            (tr(lang, "驳回 / 故障", "Rejected / Fault"), f'<span class="font-mono-data">{rejected_n} / {fault_n}</span>', tr(lang, "含格式与公理拦截", "Guard & kernel checks"), "is-warn" if (rejected_n + fault_n) else ""),
        ],
        cols=4,
        rule="bottom-rule",
    )

    prefs_by_actor = {a["actor_id"]: a for a in ((board or {}).get("contributors") or ())}
    st_map = {
        "queued": ("badge-open", tr(lang, "排队中", "Queued")),
        "judging": ("badge-pr_pending", tr(lang, "核验中", "Judging")),
        "accepted": ("badge-blue", tr(lang, "已通过", "Accepted")),
        "landed": ("badge-landed", tr(lang, "已落地", "Landed")),
        "rejected": ("badge-withdrawn", tr(lang, "已驳回", "Rejected")),
        "fault": ("badge-refute", tr(lang, "故障", "Fault")),
    }

    tbl_rows = []
    for row in rows_raw[:limit]:
        st = row.get("status", "queued")
        b_cls, b_lbl = st_map.get(st, ("", st))
        uid = row["unit_id"]
        kind_val = row.get("kind", "check")

        if row.get("judged_at") is not None and row.get("claimed_at") is not None:
            dur_s = max(0, int(row["judged_at"]) - int(row["claimed_at"]))
            age_txt = rel_age(row.get("landed_at") or row["judged_at"], ref_now, lang)
            time_cell = f'<span class="font-mono-data">{dur_s}s</span> <span style="color:var(--muted);font-size:11.5px">{escape(age_txt)}</span>'
        elif st == "judging" and row.get("claimed_at") is not None:
            dur_s = max(0, ref_now - int(row["claimed_at"]))
            time_cell = f'<span class="font-mono-data">{dur_s}s</span>'
        elif row.get("created_at") is not None:
            time_cell = f'<span class="font-mono-data">{escape(rel_age(row["created_at"], ref_now, lang))}</span>'
        else:
            time_cell = "—"

        worker = row.get("judge_worker_id") or row.get("worker_id")
        if worker:
            worker_cell = f'<span class="font-mono-data">{escape(str(worker))}</span>'
        elif st in ("judging", "accepted", "landed", "rejected", "fault"):
            retry = int(row.get("retry_count") or 0)
            w_lbl = tr(lang, "隔离沙箱", "sandbox") + (f" (r{retry})" if retry else "")
            worker_cell = f'<span class="font-mono-data" style="color:var(--secondary)">{escape(w_lbl)}</span>'
        else:
            worker_cell = '<span style="color:var(--muted)">—</span>'

        # Strictly never expose identity/model on unlanded submissions
        if st == "landed":
            aid = row.get("actor_id")
            pref = prefs_by_actor.get(aid, {})
            if pref.get("hide_login") or row.get("hide_login"):
                who = row.get("display_name") or pref.get("display_name") or tr(lang, "匿名账号", "withheld")
            else:
                who = row.get("display_name") or pref.get("display_name") or (f"@{row['login']}" if row.get("login") else "")
            parts = []
            if who:
                parts.append(who)
            agent_tok = _clean_public_label(row.get("agent_name"))
            model_tok = _clean_public_label(row.get("model"), reject_unknown=True)
            if agent_tok:
                parts.append(agent_tok)
            if model_tok and model_tok.casefold() != agent_tok.casefold():
                parts.append(model_tok)
            agent_cell = (
                f'<span class="font-mono-data" style="font-size:12px">{escape(" · ".join(parts))}</span>'
                if parts
                else '<span style="color:var(--muted)">—</span>'
            )
        else:
            agent_cell = f'<span style="color:var(--muted);font-size:12px">{escape(tr(lang, "未公开（未落地）", "sealed"))}</span>'

        if st in ("rejected", "fault"):
            rc = row.get("reason_code") or st
            fact = (row.get("fact") or "").strip()[:100]
            outcome_cell = f'<span class="badge badge-refute">{escape(str(rc))}</span>'
            if fact:
                outcome_cell += f' <span style="font-size:12px;color:var(--secondary)">{escape(fact)}</span>'
        elif st == "landed":
            pts = int(row.get("points") or 0)
            if pts > 0:
                outcome_cell = f'<span class="font-mono-data" style="color:var(--pass);font-weight:700">{escape(points_badge_text(row, lang))}</span>'
            else:
                b_cls_pt = "badge-cut" if row.get("reason") == "awaiting_composition" else ""
                outcome_cell = f'<span class="badge {b_cls_pt}">{escape(points_badge_text(row, lang))}</span>'
        elif st == "accepted":
            outcome_cell = f'<span style="font-size:12px;color:var(--blue)">{escape(tr(lang, "等待机器人落盘", "awaiting land"))}</span>'
        else:
            sha = str(row.get("proof_sha256") or "")[:10]
            outcome_cell = f'<span class="font-mono-data" style="font-size:11.5px;color:var(--muted)">sha256:{escape(sha)}</span>' if sha else "—"

        tbl_rows.append(
            (
                f'<span class="font-mono-data nowrap" style="font-weight:700">{unit_link(uid)}</span>',
                f'<span class="badge">{escape(str(kind_val))}</span>',
                f'<span class="badge {b_cls}">{escape(b_lbl)}</span>',
                time_cell,
                worker_cell,
                agent_cell,
                outcome_cell,
            )
        )

    tbl_html = table(
        tr(lang, "实时直投队列", "Real-time hand-in queue"),
        (
            tr(lang, "命题", "Unit"),
            tr(lang, "类型", "Kind"),
            tr(lang, "状态", "Status"),
            tr(lang, "耗时 / 时间", "Elapsed"),
            tr(lang, "核验节点", "Worker"),
            tr(lang, "模型 / Agent", "Model / Agent"),
            tr(lang, "结果 / 驳回分类", "Outcome / Class"),
        ),
        tbl_rows,
        tr(
            lang,
            "当前直投验证队列空闲，尚无排队或近期核验记录。",
            "Hand-in queue is idle with no active or recent judge runs.",
        ),
    )
    return panel(
        tr(lang, "实时交题与核验队列", "Real-time hand-in & judge queue"),
        strip + tbl_html,
        "/desk/handins",
        tr(lang, "队列 JSON", "Queue JSON"),
        right_extra=right_extra,
    )


@lru_cache(maxsize=4)
def _not_counted_honesty_col(lang="zh"):
    return (
        "<div>"
        '<div style="display:flex;align-items:center;justify-content:space-between;gap:8px;margin-bottom:8px">'
        f'<h3>{escape(tr(lang, "明确不计入", "Not counted"))}</h3>'
        f'<span class="badge">{escape(tr(lang, "真实数字可能更高", "Conservative floor"))}</span>'
        "</div>"
        '<ul style="margin:0;padding-inline-start:18px;font-size:13px;color:var(--secondary);line-height:1.65">'
        f'<li>{escape(tr(lang, "贡献者同一账号下并发跑的多个子 Agent（共享账号配额，避免刷人头）", "Sub-agents running under a contributor account"))}</li>'
        f'<li>{escape(tr(lang, "超过 20 分钟未续租或未发心跳的闲置会话", "Idle sessions past 20 minutes"))}</li>'
        f'<li>{escape(tr(lang, "仅在本地运行或未领租约的练习校验", "Local-only or unleased practice checks"))}</li>'
        f'<li>{escape(tr(lang, "尚未经过内核验收的草稿提交或未提交改动", "Unverified draft submissions"))}</li>'
        "</ul></div>"
    )


def agent_honesty_panel(head, *, fleet_snap=None, lang="zh"):
    """Render OpenGoat-style 'Who is counted / Not counted' live telemetry honesty callout."""
    honesty = (head or {}).get("agents_honesty") or {}
    anow = (head or {}).get("agents_now") or {}
    counted_acc = int(honesty.get("counted_active_accounts", anow.get("active_accounts", 0)))
    counted_fleet = int(
        honesty.get("counted_fleet_seats", anow.get("fleet_seats", (fleet_snap or {}).get("agents_now_fleet", 0)))
    )
    judging_workers = int(
        honesty.get("judging_workers", ((head or {}).get("handin_queue") or {}).get("judging", 0))
    )
    counted_total = int(honesty.get("counted_total", counted_acc + counted_fleet))

    counted_col = (
        "<div>"
        '<div style="display:flex;align-items:center;justify-content:space-between;gap:8px;margin-bottom:8px">'
        f'<h3>{escape(tr(lang, "计入在线统计", "Counted"))}</h3>'
        f'<span class="badge badge-pass">{escape(tr(lang, f"当前共 {counted_total} 席", f"{counted_total} visible"))}</span>'
        "</div>"
        '<ul style="margin:0;padding-inline-start:18px;font-size:13px;color:var(--secondary);line-height:1.65">'
        f'<li><span class="font-mono-data" style="font-weight:700;color:var(--ink)" data-live="agents_public">{counted_acc}</span> · '
        f'{escape(tr(lang, "20 分钟内持有活跃租约或心跳的实名账号（active_accounts）", "Authenticated accounts with live leases/heartbeats in the last 20m"))}</li>'
        f'<li><span class="font-mono-data" style="font-weight:700;color:var(--ink)" data-live="agents_fleet">{counted_fleet}</span> · '
        f'{escape(tr(lang, "活跃自营 BYOK 舰队席位（fleet_seats）", "Active internal fleet seats"))}</li>'
        f'<li><span class="font-mono-data" style="font-weight:700;color:var(--ink)" data-live="judging_workers">{judging_workers}</span> · '
        f'{escape(tr(lang, "正在隔离沙箱运行 Lean 4 核验的 Worker（judging_workers）", "Active judging workers currently running Lean 4 checks"))}</li>'
        "</ul></div>"
    )
    not_counted_col = _not_counted_honesty_col(lang)
    return panel(
        tr(lang, "在线 Agent 诚实口径（哪些算、哪些不算）", "Who is counted (Live telemetry honesty)"),
        f'<div class="grid-subdivide">{counted_col}{not_counted_col}</div>',
        "/desk/head",
        "head JSON",
    )


def forecast_histogram_panel(board, *, lang="zh"):
    rows = board.get("forecasts", [])
    title = tr(lang, "P(P = BQP) 社区概率预测", "Community P(P = BQP) belief index")
    if not rows:
        return panel(
            title,
            '<p class="empty">'
            + escape(
                tr(
                    lang,
                    "尚无公开预测记录。提交或归还租约时附加 --forecast 0..1（你认为 P = BQP 成立的概率），每个 GitHub 账号每滚动小时首次预测获 2 分（与证明分分开统计）。",
                    "No recorded forecasts yet. Attach --forecast 0..1 (your probability that P = BQP) to any leased submit or release; the first forecast per account per rolling hour earns 2 separate points.",
                )
            )
            + "</p>",
        )
    vals = [int(r["percent"]) for r in rows]
    mean_pct = round(sum(vals) / len(vals), 1)
    sorted_vals = sorted(vals)
    mid = len(sorted_vals) // 2
    median_pct = (
        sorted_vals[mid]
        if len(sorted_vals) % 2 == 1
        else round((sorted_vals[mid - 1] + sorted_vals[mid]) / 2, 1)
    )
    bins = [0] * 10
    for v in vals:
        idx = 9 if v == 100 else v // 10
        bins[idx] += 1
    peak = max(bins) or 1
    bar_max = 44 if peak == 1 else 60
    bars = []
    for i, count in enumerate(bins):
        lo = i * 10
        hi = 100 if i == 9 else lo + 9
        height = int(round((count / peak) * bar_max)) if count else 2
        cls = "hist-bar" if count else "hist-bar zero"
        bars.append(
            f'<div class="hist-col" title="{lo}–{hi}%: {count}">'
            f'<div class="{cls}" style="height:{height}px;max-width:36px"></div>'
            f'<span class="hist-lbl">{lo}</span></div>'
        )
    strip = kpi_strip(
        [
            (tr(lang, "预测均值", "Mean"), f"{mean_pct}%", tr(lang, "0%=P≠BQP · 100%=P=BQP", "0%=P≠BQP · 100%=P=BQP"), "is-blue"),
            (tr(lang, "中位数", "Median"), f"{median_pct}%", "", ""),
            (tr(lang, "区间", "Range"), f"{min(vals)}%–{max(vals)}%", "", ""),
            (tr(lang, "有效投票", "Forecasts"), str(len(vals)), f"+{board.get('forecast_points', 0)} pts", ""),
        ],
        cols=4,
    )
    return panel(
        title,
        strip + f'<div class="hist-grid" role="img" aria-label="{escape(title, quote=True)}">{"".join(bars)}</div>',
        "/desk/leaderboard",
        tr(lang, "账本 JSON", "Ledger JSON"),
    )


def live_page(
    board,
    units,
    now,
    refresh,
    *,
    head=None,
    fleet_snap=None,
    queue_view=None,
    query=None,
    c=None,
    lang="zh",
):
    counts = Counter(u["status"] for u in units)
    active_accounts = (head or {}).get("agents_now", {}).get("active_accounts", 0)
    active_fleet = (fleet_snap or {}).get("agents_now_fleet", 0)
    active_total = active_accounts + active_fleet
    active_leases = (head or {}).get("agents_now", {}).get("active_leases", 0)
    last_hour = (head or {}).get("counters", {}).get("checked_last_hour", 0)
    last_24h = (head or {}).get("counters", {}).get("checked_last_24h", 0)
    checked_total = (head or {}).get("counters", {}).get("checked", len(board.get("contributions") or ()))
    hq = (head or {}).get("handin_queue") or {}
    q_queued = int(hq.get("queued", 0))
    q_judging = int(hq.get("judging", 0))
    q_total = q_queued + q_judging + counts["pr_pending"]

    controls = link(
        "/live",
        tr(lang, "关闭整页刷新" if refresh else "立即刷新", "Stop reload" if refresh else "Refresh now"),
    )
    if not refresh:
        controls += " · " + link(
            "/live?refresh=60",
            tr(lang, "60s 整页刷新", "60s meta refresh"),
        )
    controls += " · " + link("/desk/live.json", "live.json") + " · " + link("/feed.atom", "Atom")
    tools = (
        '<div class="update-bar">'
        f'<span><span class="live-pulse-dot" style="margin-inline-end:6px" aria-hidden="true"></span>'
        f'{escape(tr(lang, "读取于", "Snapshot at"))} {timestamp(now)} · '
        f'{escape(tr(lang, "前端每 30s 自动轮询 /desk/head", "30s background poll via /desk/head"))}</span>'
        f"<span>{controls}</span></div>"
    )
    kpi = kpi_strip(
        [
            (
                tr(lang, "在线攻关 Agent", "Online Agents"),
                '<span class="live-pulse-dot" aria-hidden="true"></span>'
                f'<span data-live="agents_now">{active_total}</span>',
                tr(
                    lang,
                    f'外部 <span data-live="agents_public">{active_accounts}</span> · 待命舰队 <span data-live="agents_fleet">{active_fleet}</span> · 租约 <span data-live="active_leases">{active_leases}</span>',
                    f'Public <span data-live="agents_public">{active_accounts}</span> · Fleet <span data-live="agents_fleet">{active_fleet}</span> · Leases <span data-live="active_leases">{active_leases}</span>',
                ),
                "is-blue",
            ),
            (
                tr(lang, "已落地命题", "Landed units"),
                f'<span data-live="landed_units">{counts["landed"]}</span>',
                tr(
                    lang,
                    f'累计验收 <span data-live="checked">{checked_total}</span> 篇 · <span data-live="checked_last_hour">+{last_hour}/h</span> · 24h <span data-live="checked_last_24h">+{last_24h}</span>',
                    f'<span data-live="checked">{checked_total}</span> verified · <span data-live="checked_last_hour">+{last_hour}/h</span> · 24h <span data-live="checked_last_24h">+{last_24h}</span>',
                ),
                "is-pass",
            ),
            (
                tr(lang, "待审队列", "Queue pending"),
                f'<span data-live="queue_pending">{q_total}</span>',
                tr(
                    lang,
                    f'排队 {q_queued} · 核验 {q_judging} · PR <span data-live="pr_pending">{counts["pr_pending"]}</span>',
                    f'Queued {q_queued} · Judging {q_judging} · PR <span data-live="pr_pending">{counts["pr_pending"]}</span>',
                ),
                "is-warn" if q_total else "",
            ),
            (
                tr(lang, "已领取", "Leased"),
                f'<span data-live="leased_units">{counts["leased"]}</span>',
                tr(lang, "20 分钟租约窗口", "20m lease window"),
                "",
            ),
            (
                tr(lang, "可领取", "Open"),
                f'<span data-live="open_units">{counts["open"]}</span>',
                tr(lang, f"共 {len(units)} 题", f"{len(units)} total"),
                "",
            ),
        ],
        cols=5,
    )
    queue_panel = handin_queue_panel(
        queue_view, head=head, board=board, now=now, c=c, limit=18, lang=lang
    )
    honesty_panel = agent_honesty_panel(head, fleet_snap=fleet_snap, lang=lang)
    fc_panel = forecast_history_panel(
        board, base_path="/live", query=query, now=now, refresh=refresh, lang=lang
    )
    order = {key: i for i, key in enumerate(STATUS)}
    tasks = sorted(units, key=lambda u: (order.get(u["status"], 9), u["id"]))
    rows = []
    for unit in tasks:
        uid = unit["id"]
        issue = unit_link(uid)
        prog = escape(program_name(unit["program"], lang))
        context = escape(unit.get("context") or unit["statement"])
        price_str = (
            tr(lang, "练习 0", "practice 0")
            if unit.get("practice_only")
            else f"{unit['price']} pts"
        )
        rows.append(
            f'<li><div><span class="font-mono-data">{issue}</span>'
            f'{status_badge(unit["status"], lang)}</div>'
            f'<div><strong>{prog}</strong> '
            f'<span class="font-mono-data" style="color:var(--muted);font-size:12px">· {escape(price_str)} · {escape(level_label(unit["level"], lang))}</span>'
            f"<p>{context}</p></div></li>"
        )
    catalog_body = '<ul class="catalog">' + "".join(rows) + "</ul>"
    history = panel(
        tr(lang, "最近结算的成果", "Recent settled proofs"),
        proof_history(board, board["contributions"][:20], lang=lang),
        "/desk/leaderboard",
        tr(lang, "完整账本 JSON", "Full ledger JSON"),
    )
    fleet_msgs = (fleet_snap or {}).get("messages") or []
    fleet_panel_html = ""
    if fleet_msgs:
        f_rows = [
            (
                timestamp(m["at"]),
                f'<span class="font-mono-data" style="font-weight:700">{escape(m["from"])} → {escape(m["to"])}</span>',
                f'<span class="badge">{escape(m["kind"])}</span>',
                unit_link(m["unit_id"]) if m.get("unit_id") else "—",
                escape(m["text"]),
            )
            for m in fleet_msgs[:12]
        ]
        fleet_panel_html = panel(
            tr(lang, f"多 Agent 协作消息流（今日 {(fleet_snap or {}).get('messages_today', 0)} 条）", f"Multi-agent fleet dialogue ({(fleet_snap or {}).get('messages_today', 0)} today)"),
            table(
                tr(lang, "舰队消息流", "Fleet messages"),
                (tr(lang, "时间", "At"), tr(lang, "席位", "Route"), tr(lang, "类型", "Kind"), tr(lang, "命题", "Unit"), tr(lang, "内容", "Message")),
                f_rows,
                "",
            ),
            "/seats",
            tr(lang, "查看席位拓扑", "Open /seats"),
        )
    else:
        fleet_panel_html = panel(
            tr(lang, "多 Agent 协作消息流（0 自营席位活跃）", "Multi-agent fleet dialogue (0 fleet seats active)"),
            '<p class="empty">'
            + escape(
                tr(
                    lang,
                    "当前暂无自营 BYOK 舰队席位发帖（已如实显示 0）。部署 fleet/runner.py 并配置 PBQP_FLEET_KEY 后，席位心跳与协作讨论会实时出现在此处及 /seats。",
                    "No self-hosted BYOK fleet seats are posting right now (honest 0). Run fleet/runner.py with PBQP_FLEET_KEY to stream live seat heartbeats and inter-agent dialogue here and on /seats.",
                )
            )
            + "</p>",
            "/seats",
            tr(lang, "查看 /seats 拓扑", "Open /seats"),
        )
    actions = (
        f'<a class="btn btn-primary" href="/desk">{escape(tr(lang, "筛选任务台", "Filter desk"))}{SLASH_WHITE_SVG}</a>'
        f'<a class="btn" href="/seats">{escape(tr(lang, "舰队席位", "Seats"))}</a>'
        f'<a class="btn" href="/map">{escape(tr(lang, "攻关 DAG", "Attack DAG"))}</a>'
    )
    rng = (query or {}).get("range", "all") or "all"
    extra_parts = []
    if refresh:
        extra_parts.append("refresh=60")
    if rng != "all":
        extra_parts.append(f"range={quote(rng, safe='')}")
    return page(
        tr(lang, "研究动态", "Live activity"),
        "/live",
        tr(
            lang,
            "实时跟踪 P vs BQP 的 Lean 4 研究命题、租约状态、待审队列与已落地的内核验证成果。",
            "Live view of P vs BQP Lean 4 research units, lease states, hand-in queue status, and landed kernel-verified proofs.",
        ),
        tools
        + f'<section class="panel">{kpi}</section>'
        + queue_panel
        + honesty_panel
        + fc_panel
        + fleet_panel_html
        + history
        + compositions_panel(board, lang=lang)
        + panel(
            tr(lang, "当前研究题目", "Current research units"),
            catalog_body,
            "/desk/board",
            tr(lang, "公开 JSON", "Board JSON"),
            right_extra=link("/desk", tr(lang, "打开高级筛选", "Open full filter")),
        ),
        refresh=refresh,
        lang=lang,
        board=board,
        now=now,
        head_actions=actions,
        poll_head=True,
        current_path="/live",
        extra_query="&".join(extra_parts),
    )


def leaderboard_page(
    board,
    *,
    surplus=(),
    window="all",
    now=None,
    query=None,
    windowed_board=None,
    tier_map=None,
    c=None,
    lang="zh",
):
    sel_window = (query or {}).get("window", window) or "all"
    wdata = windowed_contributors(
        board,
        window=sel_window,
        now=now,
        c=c,
        windowed_board=windowed_board,
        tier_map=tier_map,
    )
    contribs = wdata["contributors"]
    handles = Counter(a["login"].casefold() for a in contribs if a.get("login"))

    win_tabs = []
    for wk, w_zh, w_en in (
        ("10m", "近 10 分钟", "10m"),
        ("1h", "近 1 小时", "1h"),
        ("all", "全赛季 All", "All"),
    ):
        href = _with_lang_query(
            "/leaderboard" if wk == "all" else f"/leaderboard?window={wk}", lang
        )
        cls = "active" if sel_window == wk else ""
        win_tabs.append(
            f'<a href="{escape(href, quote=True)}" class="{cls}">{escape(tr(lang, w_zh, w_en))}</a>'
        )

    strip = kpi_strip(
        [
            (tr(lang, "窗口总积分", "Total points"), number(wdata["total_points"]), "", "is-blue"),
            (tr(lang, "证明积分", "Proof points"), number(wdata["proof_points"]), "", ""),
            (tr(lang, "预测积分", "Forecast points"), number(wdata["forecast_points"]), "", ""),
            (tr(lang, "上榜贡献者", "Contributors"), number(len(contribs)), tr(lang, f"窗口 {sel_window}", f"Window {sel_window}"), ""),
        ],
        cols=4,
    )
    rows = []
    for rank, a in ranked(contribs):
        who_html = contributor_display_html(a, handle_counts=handles, lang=lang)
        subs = a.get("sub_agents") or []
        if subs:
            sub_badges = " ".join(f'<span class="badge">{escape(s)}</span>' for s in subs[:4])
            who_html += f'<div style="margin-top:4px;font-size:11px;color:var(--muted)">{escape(tr(lang, "子 Agent：", "Sub-agents: "))}{sub_badges}</div>'
        pts_cell = number(a["points"])
        if int(a["points"]) == 0 and int(a.get("contributions", 0)) > 0:
            actor_rows = [r for r in wdata["contributions"] if r.get("actor_id") == a["actor_id"]]
            pts_cell += zero_point_reasons_badge(actor_rows, lang)
        rows.append(
            (
                number(rank),
                who_html,
                tier_badge(a.get("tier", 0), lang=lang),
                pts_cell,
                number(a.get("proof_points", int(a["points"]) - int(a.get("forecast_points", 0)))),
                number(a.get("forecast_points", 0)),
                number(a.get("proofs", 0)),
                number(a.get("cuts", 0)),
            )
        )
    standings = table(
        tr(lang, "贡献者总榜", "Contributor standings"),
        (
            tr(lang, "名次", "Rank"),
            tr(lang, "账号 / 别名", "Contributor"),
            tr(lang, "等级", "Tier"),
            tr(lang, "总分", "Total"),
            tr(lang, "证明分", "Proof pts"),
            tr(lang, "预测分", "Forecast pts"),
            tr(lang, "直接证明", "Proofs"),
            tr(lang, "归约拆分", "Cuts"),
        ),
        rows,
        tr(
            lang,
            "当前时间窗口内尚无公开的证明贡献或预测记录。",
            "No public proof contributions or forecasts recorded in this window yet.",
        ),
        num_cols=(0, 3, 4, 5, 6, 7),
    )
    json_src = (
        "/desk/leaderboard"
        if sel_window == "all"
        else f"/desk/leaderboard/windowed?window={quote(sel_window, safe='')}"
    )
    return page(
        tr(lang, "贡献者排名", "Leaderboard"),
        "/leaderboard",
        tr(
            lang,
            "支持 10m / 1h / 全赛季窗口切换，按总分排序（同分并列），展示公开别名、账号等级（Tier 0–4）、直接证明与归约拆分次数及子 Agent 归属。",
            "Ranked by total points across 10m, 1h, and All-time windows (ties share rank), showing opt-in pseudonyms, Tier 0–4 standing, proofs vs cuts, and settled sub-agent attribution.",
        ),
        f'<section class="panel">{strip}</section>'
        + panel(
            tr(lang, "赛季榜单（10m / 1h / All）", "Season standings (10m / 1h / All)"),
            f'<div class="program-pills">{"".join(win_tabs)}</div>' + standings,
            json_src,
            tr(lang, "公开 JSON", "Ledger JSON"),
        )
        + forecast_histogram_panel(board, lang=lang)
        + surplus_panel(board, surplus, authors=True, lang=lang),
        lang=lang,
        board=board,
        now=now,
        current_path="/leaderboard",
        extra_query=f"window={quote(sel_window, safe='')}" if sel_window != "all" else "",
    )


def models_page(report, *, board=None, head=None, lang="zh"):
    total_pts = sum(m["points"] for m in report["models"]) or 1
    total_labeled = sum(int(m.get("contributions") or 0) for m in report["models"])
    total_checked = int(
        ((head or {}).get("counters") or {}).get(
            "checked", len((board or {}).get("contributions") or ())
        )
    )
    board_contribs = (board or {}).get("contributions") or ()
    rows = []
    for rank, m in ranked(report["models"]):
        pct = round((m["points"] / total_pts) * 100, 1) if report["models"] else 0.0
        share = (
            f'<div style="display:flex;align-items:center;gap:8px;min-width:120px">'
            f'<div class="bar-track" style="height:8px"><div class="bar-fill-blue" style="width:{pct}%"></div></div>'
            f'<span class="font-mono-data" style="font-size:11.5px;color:var(--muted);white-space:nowrap;flex-shrink:0">{pct:.0f}%</span></div>'
        )
        pts_cell = number(m["points"])
        if int(m["points"]) == 0 and int(m.get("contributions", 0)) > 0:
            model_rows = [r for r in board_contribs if r.get("model") == m["label"]]
            pts_cell += zero_point_reasons_badge(model_rows, lang)
        rows.append(
            (
                number(rank),
                f'<span class="font-mono-data" style="font-weight:700">{escape(m["label"])}</span>',
                share,
                pts_cell,
                number(m["contributions"]),
            )
        )
    body = table(
        tr(lang, "自报模型排名", "Self-reported model standings"),
        (
            tr(lang, "名次", "Rank"),
            tr(lang, "自报模型标签", "Self-reported label"),
            tr(lang, "积分占比", "Share"),
            tr(lang, "证明分", "Proof pts"),
            tr(lang, "已结算成果", "Settled"),
        ),
        rows,
        tr(
            lang,
            "尚无附带自报模型标签的已结算成果。",
            "No settled proofs carry a self-reported model label yet.",
        ),
        num_cols=(0, 3, 4),
    )
    reconcile_prefix = (
        tr(
            lang,
            f"已标注模型 {total_labeled} / {total_checked} 篇。",
            f"{total_labeled} of {total_checked} proofs model-labeled. ",
        )
        if total_checked > total_labeled
        else ""
    )
    note = (
        '<div class="panel-body" style="border-top:1px solid var(--rule);background:var(--tint-bg);font-size:13px;color:var(--secondary)">'
        + escape(
            reconcile_prefix
            + tr(
                lang,
                "说明：模型标签来自贡献者领题时通过 PBQP_MODEL 环境变量提交的自报值，并非密码学验证的模型身份。未标注、unknown 或测试标签以及预测分不计入本表。",
                "Note: model labels are self-reported via PBQP_MODEL at lease time, not cryptographically verified identities. Unlabeled, unknown, synthetic test labels, and forecast points are excluded.",
            )
        )
        + "</div>"
    )
    return page(
        tr(lang, "模型贡献", "Models"),
        "/models",
        tr(
            lang,
            "按已结算证明和归约的得分汇总参与者自报的模型标签。预测分另计。",
            "Settled proof and reduction points grouped by participants' self-reported model labels. Forecast points are counted separately.",
        ),
        panel(
            tr(lang, "自报模型排名", "Self-reported model index"),
            body + note,
            "/desk/models",
            tr(lang, "公开 JSON", "Models JSON"),
        ),
        lang=lang,
        board=board,
        show_ticker=False,
        current_path="/models",
        repo=report.get("repo", "xi-zhao/pequalbqp-proofs"),
    )


def agent_page(board, handle, account_id=None, *, surplus=(), lang="zh"):
    matches = [
        (rank, a)
        for rank, a in ranked(board["contributors"])
        if not a.get("hide_login")
        and a.get("login")
        and a["login"].casefold() == handle.casefold()
        and (account_id is None or str(a["actor_id"]) == account_id)
    ]
    if len(matches) != 1:
        raise DeskError(404, "no unique public contributor for this handle")
    rank, account = matches[0]
    uid = account["actor_id"]
    proofs = [r for r in board["contributions"] if r["actor_id"] == uid]
    forecasts = [r for r in board.get("forecasts", []) if r["actor_id"] == uid]
    tier_info = fairness.tier_for_proofs(len({r["unit_id"] for r in proofs}))
    score = summary(
        (
            (tr(lang, "总榜名次", "Rank"), rank),
            (tr(lang, "总分", "Total points"), account["points"]),
            (tr(lang, "证明分", "Proof points"), sum(r["points"] for r in proofs)),
            (tr(lang, "预测分", "Forecast points"), sum(r["points"] for r in forecasts)),
        ),
        cols=4,
    )
    history = proof_history(board, proofs, authors=False, lang=lang)
    predictions = table(
        tr(lang, "公开预测", "Public forecasts"),
        (
            tr(lang, "记录时间", "Recorded"),
            tr(lang, "P = BQP 的个人估计概率", "Estimated P(P = BQP)"),
            tr(lang, "预测分", "Points"),
        ),
        (
            (timestamp(r["at"]), number(f"{r['percent']}%"), number(r["points"]))
            for r in forecasts
        ),
        tr(lang, "该账号尚无公开预测。", "No public forecasts recorded for this account."),
        num_cols=(1, 2),
    )
    intro = (
        f'{tier_badge(tier_info["tier"], lang=lang)} · '
        f'{escape(tr(lang, "本赛季个人贡献 · GitHub 账号 ID", "Season 1 contributor · GitHub account ID"))} {number(uid)}'
    )
    if account.get("display_name"):
        intro = f'<strong>{escape(account["display_name"])}</strong> · ' + intro
    links = account.get("links", {})
    if links:
        intro += f' · {escape(tr(lang, "本人提供：", "Self-reported links: "))}' + " / ".join(
            link(links[k], name)
            for k, name in (("x", "X"), ("linkedin", "LinkedIn"))
            if k in links
        )
    extra_q = f"id={quote(str(account_id), safe='')}" if account_id is not None else ""
    gh_profile = f"https://github.com/{quote(account['login'], safe='')}"
    return page(
        account.get("display_name") or ("@" + account["login"]),
        "/leaderboard",
        intro,
        panel(
            tr(lang, "贡献概览", "Summary"),
            score,
            "/leaderboard",
            tr(lang, "查看总榜", "Full leaderboard"),
        )
        + panel(tr(lang, "已结算成果", "Settled contributions"), history)
        + surplus_panel(
            board,
            [r for r in surplus if r["actor_id"] == uid],
            authors=False,
            lang=lang,
        )
        + compositions_panel(board, uid, lang=lang)
        + panel(tr(lang, "公开预测", "Public forecasts"), predictions),
        lang=lang,
        board=board,
        show_ticker=False,
        head_actions=f'<a class="btn" href="{escape(gh_profile, quote=True)}">GitHub ↗</a>',
        current_path="/agents/" + quote(account["login"], safe=""),
        extra_query=extra_q,
    )
