"""CLI papercut reporting with aggressive scrubbing of paths, tokens, and env secrets."""

from __future__ import annotations

import os
from pathlib import Path
import re

from ..core import DeskClient, build_info, clean, clean_line, screen_text

_SCRUB_RULES = (
    (re.compile(r"-----BEGIN [A-Z0-9 ]*PRIVATE KEY-----[\s\S]*?-----END [A-Z0-9 ]*PRIVATE KEY-----"), "[REDACTED_PRIVATE_KEY]"),
    (re.compile(r"-----BEGIN [A-Z0-9 ]*PRIVATE KEY-----"), "[REDACTED_PRIVATE_KEY]"),
    (re.compile(r"gh[pousr]_[A-Za-z0-9_]{8,}"), "[REDACTED_TOKEN]"),
    (re.compile(r"github_pat_[A-Za-z0-9_]{10,}"), "[REDACTED_TOKEN]"),
    (re.compile(r"(?<![A-Za-z0-9_-])sk-(?:ant-|proj-|svcacct-)?[A-Za-z0-9_-]{12,}"), "[REDACTED_TOKEN]"),
    (re.compile(r"\bAIza[0-9A-Za-z_-]{20,}"), "[REDACTED_TOKEN]"),
    (re.compile(r"\bxox[baprs]-[0-9A-Za-z-]{10,}"), "[REDACTED_TOKEN]"),
    (re.compile(r"\b(?:AKIA|ASIA)[0-9A-Z]{12,}\b"), "[REDACTED_KEY]"),
    (re.compile(r"\bAuthorization\s*:\s*(?:Bearer|Basic|Token)\s+\S+", re.I), "Authorization: [REDACTED]"),
    (re.compile(r"\bBearer\s+[A-Za-z0-9._~+/-]{8,}={0,2}", re.I), "Bearer [REDACTED]"),
    (re.compile(r"\bLease\s*:\s*[a-f0-9]{32}\b", re.I), "Lease: [REDACTED]"),
    (re.compile(r"\b([A-Za-z0-9_]*(?:TOKEN|SECRET|KEY|PASSWORD|PASS)[A-Za-z0-9_]*)\s*=\s*([^\s\"']+|\"[^\"]*\"|'[^']*')", re.I), r"\1=[REDACTED]"),
    (re.compile(r"/(?:Users|home)/[A-Za-z0-9._-]+(?:/[^\s\"')]*)?"), "[REDACTED_PATH]"),
    (re.compile(r"[A-Za-z]:\\Users\\[A-Za-z0-9._-]+(?:\\[^\s\"')]*)?"), "[REDACTED_PATH]"),
)

_SENSITIVE_ENV_RE = re.compile(r"(?:TOKEN|SECRET|KEY|PASSWORD|PASS|AUTH|COOKIE)", re.I)


def scrub_text(raw: str) -> tuple[str, int]:
    """Aggressively redact local home paths, bearer tokens, private keys, and env secrets."""
    text = raw
    redactions = 0

    home_str = str(Path.home())
    for candidate in {home_str, os.environ.get("HOME", "").strip()}:
        if candidate and len(candidate) > 1 and candidate in text:
            text = text.replace(candidate, "[REDACTED_PATH]")
            redactions += 1

    for k, v in os.environ.items():
        if v and len(v) >= 8 and _SENSITIVE_ENV_RE.search(k) and v in text:
            text = text.replace(v, "[REDACTED_ENV]")
            redactions += 1

    for pattern, repl in _SCRUB_RULES:
        text, n = pattern.subn(repl, text)
        redactions += n

    # Final safeguard: ensure scrubbed output also passes desk screen_text rules.
    ok, _ = screen_text(text)
    if not ok:
        text = re.sub(r"/(?:Users|home)/\S+", "[REDACTED_PATH]", text)
        text = re.sub(r"[A-Za-z]:\\Users\\\S+", "[REDACTED_PATH]", text)
        redactions += 1

    return text, redactions


def run_papercut(args, client: DeskClient) -> tuple[str, dict, str]:
    info = build_info()
    cli_version = str(info.get("version", "2.0.0"))
    verb_scrubbed, n_verb = scrub_text(args.verb)
    summary_scrubbed, n_sum = scrub_text(args.summary)
    summary_clean = clean_line(summary_scrubbed, 200)
    detail_clean = None
    n_det = 0
    if args.detail is not None:
        detail_scrubbed, n_det = scrub_text(args.detail)
        detail_clean = clean(detail_scrubbed, 2000).strip() or None

    total_redactions = n_verb + n_sum + n_det
    if args.dry_run:
        data = {
            "dry_run": True,
            "cli_version": cli_version,
            "verb": clean_line(verb_scrubbed, 40),
            "summary": summary_clean,
            "detail": detail_clean,
            "redactions": total_redactions,
        }
        human = (
            f"PAPERCUT DRY-RUN (redactions={total_redactions}):\n"
            f"  verb: {data['verb']}\n"
            f"  summary: {data['summary']}"
            + (f"\n  detail: {data['detail']}" if data["detail"] else "")
        )
        return "papercut", data, human

    payload: dict = {
        "cli_version": cli_version,
        "verb": clean_line(verb_scrubbed, 40),
        "summary": summary_clean,
    }
    if detail_clean is not None:
        payload["detail"] = detail_clean
    res = client.request_json("/desk/papercut", body=payload, auth=True)
    res["redactions"] = total_redactions
    return "papercut", res, f"Papercut {res['id']} submitted for '{res['verb']}' (redactions={total_redactions})."
