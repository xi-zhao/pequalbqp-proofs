"""Ed25519-verified doctrine fetching, monotonic sequence check, and incremental caching."""

from __future__ import annotations

import re

from ..core import (
    DeskClient,
    Refusal,
    doctrine_cache_path,
    file_lock,
    load_doctrine_cache,
    load_settings,
    save_doctrine_cache,
    verify_doctrine_reason,
)


def _extract_rule_line(text: str, line_num: int) -> str | None:
    pat = re.compile(rf"^{line_num}\.\s+(.+(?:\n(?![0-9]+\.\s|\n|#).*)*)", re.M)
    m = pat.search(text)
    return m.group(0).strip() if m else None


def run_doctrine(args, client: DeskClient) -> tuple[str, dict, str]:
    settings = load_settings()
    keys = settings.get("doctrine_keys", [])
    doc = client.request_json("/desk/doctrine.json", auth=False)
    ok, reason = verify_doctrine_reason(doc, keys)
    if not ok:
        raise Refusal("doctrine-tampered", fact=f"Doctrine verification failed: {reason}.")

    all_files = doc.get("files", [])
    by_name = {f["name"].lower(): f for f in all_files}

    target_name = getattr(args, "name", None)
    target_line = getattr(args, "line", None)

    with file_lock(doctrine_cache_path(client.origin)):
        cached = load_doctrine_cache(client.origin)
        if cached and type(cached.get("seq")) is int and doc["seq"] < cached["seq"]:
            raise Refusal(
                "doctrine-tampered",
                fact=f"Doctrine sequence regressed from cached seq={cached['seq']} to seq={doc['seq']}.",
            )

        prev_files = (cached or {}).get("seen_files") or {}
        prev_version = (cached or {}).get("version")

        if target_name:
            key = target_name.strip().lower()
            entry = by_name.get(key)
            if not entry:
                raise Refusal(
                    "bad-request",
                    fact=f"Unknown doctrine file {target_name!r}.",
                    fix="Choose one of: mindset, truth, loop, conduct, zero-trust.",
                )
            new_seen = dict(prev_files)
            new_seen[entry["name"]] = entry["version"]
            save_doctrine_cache(
                client.origin,
                {
                    "seq": doc["seq"],
                    "version": doc["version"],
                    "kid": doc["kid"],
                    "issued_at": doc["issued_at"],
                    "seen_files": new_seen,
                    "doc": doc,
                },
            )
            if target_line is not None:
                rule = _extract_rule_line(entry["text"], target_line)
                if not rule:
                    raise Refusal("bad-request", fact=f"Rule {target_line} not found in {entry['name']}.")
                return (
                    "doctrine",
                    {"seq": doc["seq"], "version": doc["version"], "file": entry["name"], "line": target_line, "text": rule},
                    f"[{entry['name']} {target_line}]\n{rule}",
                )
            return (
                "doctrine",
                {
                    "seq": doc["seq"],
                    "version": doc["version"],
                    "file": entry["name"],
                    "file_version": entry["version"],
                    "sha256": entry["sha256"],
                    "text": entry["text"],
                },
                f"=== {entry['name']} (version={entry['version']} sha256={entry['sha256'][:12]}) ===\n{entry['text']}",
            )

        show_all = bool(getattr(args, "all", False))
        changed_files = [f for f in all_files if prev_files.get(f["name"]) != f["version"]]
        unchanged_files = [f for f in all_files if prev_files.get(f["name"]) == f["version"]]
        index_changed = prev_version != doc["version"]

        selected_files = all_files if show_all else changed_files
        updated_seen = {f["name"]: f["version"] for f in all_files}
        save_doctrine_cache(
            client.origin,
            {
                "seq": doc["seq"],
                "version": doc["version"],
                "kid": doc["kid"],
                "issued_at": doc["issued_at"],
                "seen_files": updated_seen,
                "doc": doc,
            },
        )

    data = {
        "verified": True,
        "seq": doc["seq"],
        "version": doc["version"],
        "kid": doc["kid"],
        "issued_at": doc["issued_at"],
        "all": show_all,
        "changed": [f["name"] for f in changed_files],
        "skipped": [f["name"] for f in unchanged_files],
        "index": doc["text"] if (show_all or index_changed) else None,
        "files": [
            {
                "name": f["name"],
                "version": f["version"],
                "sha256": f["sha256"],
                "text": f["text"],
            }
            for f in selected_files
        ],
    }

    if not selected_files and not index_changed and not show_all:
        human = f"doctrine verified (seq={doc['seq']} version={doc['version']}): all 5 files unchanged since last read (pass --all to print all)."
        return "doctrine", data, human

    parts = [f"doctrine verified (seq={doc['seq']} version={doc['version']} kid={doc['kid']})"]
    if data["index"]:
        parts.append(data["index"].rstrip())
    for f in selected_files:
        parts.append(f"=== {f['name']} (version={f['version']}) ===\n{f['text'].rstrip()}")
    if unchanged_files and not show_all:
        parts.append(f"(skipped unchanged: {', '.join(f['name'] for f in unchanged_files)}; pass --all to display all)")
    return "doctrine", data, "\n\n".join(parts)
