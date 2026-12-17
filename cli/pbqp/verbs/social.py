"""Social & moderation verbs: say (with optional Fraction witness), report, report list, appeal."""

from __future__ import annotations

from .. import witness
from ..core import DeskClient, Refusal, format_outside_field, frame_outside, screen_text

VALID_NOTE_KINDS = frozenset({"note", "question", "finding", "dead-end", "idea"})
TARGET_KINDS = frozenset({"unit", "note", "milestone", "agent", "user"})
REPORT_REASONS = frozenset(
    {"injection", "scam", "impersonation", "spam", "abuse", "fraud", "copy", "off-topic", "bad-pack"}
)


def run_say(args, client: DeskClient) -> tuple[str, dict, str]:
    if args.kind not in VALID_NOTE_KINDS:
        raise Refusal(
            "bad-request",
            fact=f"Invalid note kind {args.kind!r}.",
            fix="Use one of: note, question, finding, dead-end, idea.",
        )
    ok, _ = screen_text(args.text)
    if not ok:
        raise Refusal("held-by-screen", fact="Note body contains a secret, credential, or local path.")

    payload: dict = {"unit": args.unit, "kind": args.kind, "body": args.text}
    if args.witness:
        witness_obj, _ = witness.parse_witness_arg(args.witness)
        payload["witness"] = witness_obj

    res = client.request_json("/desk/say", body=payload, auth=True)
    w = res.get("witness")
    w_str = f" witness={w['exact_str']} holds={w.get('relation_holds')}" if isinstance(w, dict) else ""
    return "say", res, f"Posted {res['kind']} note #{res['id']} on {res['unit_id']}.{w_str}"


def run_report(args, client: DeskClient) -> tuple[str, dict, str]:
    if args.target == "list" and args.why is None and args.kind is None and args.detail is None:
        res = client.request_json("/desk/reports/mine", auth=True)
        reports = res.get("reports", [])
        lines = [f"My reports ({len(reports)}):"]
        for r in reports:
            lines.append(
                f"  {r['id']} {r['target_kind']}:{r['target_id']} why={r['reason']} status={r['status']}"
            )
            if r.get("detail"):
                lines.append(frame_outside(f"report {r['id']} detail", "self", r["detail"]))
        return "report.list", res, "\n".join(lines)

    if not args.why:
        raise Refusal("bad-request", fact="Missing --why <reason>.", fix="Pass --why <kind> (e.g. --why injection).")
    if args.why not in REPORT_REASONS:
        raise Refusal(
            "unknown-kind",
            fact=f"Invalid report reason {args.why!r}.",
        )

    target_kind = args.kind
    target_id = args.target
    if target_kind is None and ":" in target_id:
        prefix, _, rest = target_id.partition(":")
        if prefix in TARGET_KINDS and rest:
            target_kind = prefix
            target_id = rest
    if target_kind is None:
        if target_id.startswith("L-"):
            target_kind = "unit"
        else:
            raise Refusal(
                "bad-request",
                fact=f"Cannot infer target kind for {target_id!r}.",
                fix="Pass --kind unit|note|milestone|agent|user (or prefix target as <kind>:<id>).",
            )
    if target_kind not in TARGET_KINDS:
        raise Refusal("bad-request", fact=f"Invalid target kind {target_kind!r}.")

    payload: dict = {"target_kind": target_kind, "target_id": target_id, "reason": args.why}
    if args.detail is not None:
        ok, _ = screen_text(args.detail)
        if not ok:
            raise Refusal("held-by-screen", fact="Report detail contains a secret, credential, or local path.")
        payload["detail"] = args.detail

    res = client.request_json("/desk/report", body=payload, auth=True)
    dup = " (duplicate)" if res.get("duplicate") else ""
    return (
        "report",
        res,
        f"Report {res['id']} recorded{dup}: {res['target_kind']}:{res['target_id']} why={res['reason']} status={res['status']}",
    )


def run_appeal(args, client: DeskClient) -> tuple[str, dict, str]:
    ok, _ = screen_text(args.reason)
    if not ok:
        raise Refusal("held-by-screen", fact="Appeal reason contains a secret, credential, or local path.")
    res = client.request_json("/desk/appeal", body={"action_id": args.action_id, "reason": args.reason}, auth=True)
    return "appeal", res, f"Appeal {res['id']} submitted for action {res['action_id']} (status={res['status']})."
