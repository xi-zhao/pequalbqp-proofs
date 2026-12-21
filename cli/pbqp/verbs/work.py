"""Proof workflow verbs: setup, board, show, status, next/take, renew, check, submit, wait, milestone, drop, forecast."""

from __future__ import annotations

from decimal import Decimal, ROUND_HALF_UP
import hashlib
import json
from pathlib import Path
import random
import re
import sys
import time

from .. import sandbox, witness
from ..core import (
    DeskClient,
    Refusal,
    active_model_name,
    clean_line,
    file_lock,
    format_outside_field,
    frame_outside,
    lease_path,
    list_leases,
    load_check,
    load_lease,
    load_origin_state,
    load_settings,
    load_token,
    origin_state_path,
    prune_stale_leases,
    remove_lease,
    resolve_lease_id,
    save_lease,
    save_origin_state,
    screen_text,
)

_HEX_64 = re.compile(r"[0-9a-f]{64}")
_TERMINAL_HANDIN_STATUSES = frozenset({"rejected", "fault", "landed"})


def _fetch_account_me(client: DeskClient) -> dict | None:
    if not load_token(client.origin):
        return None
    try:
        return client.request_json("/desk/agents/me", auth=True)
    except Refusal as exc:
        if exc.code == "not-signed-in":
            return None
        raise


def _record_last_handin(
    origin: str,
    handin_id: str,
    status: str | None,
    *,
    agent_name: str | None = None,
) -> None:
    with file_lock(origin_state_path(origin)):
        st = load_origin_state(origin)
        if agent_name:
            last_handins = dict(st.get("last_handins") or {})
            last_handins[agent_name] = {"id": handin_id, "status": status}
            st["last_handins"] = last_handins
            if not st.get("agent_name") or st.get("agent_name") == agent_name:
                st["last_handin_id"] = handin_id
                st["last_handin_status"] = status
        else:
            st["last_handin_id"] = handin_id
            st["last_handin_status"] = status
        save_origin_state(origin, st)


def _parse_forecast_value(raw: str, *, bare_one_is_probability: bool = True) -> tuple[dict, int]:
    s = raw.strip()
    is_pct_suffix = s.endswith("%")
    if is_pct_suffix:
        s = s[:-1].strip()
    try:
        dec = Decimal(s)
    except Exception:
        raise Refusal(
            "bad-request",
            fact=f"Invalid forecast value {raw!r}.",
            fix="Pass a probability 0.0..1.0 (e.g. 0.65) or integer percent 0..100.",
        ) from None
    if not dec.is_finite():
        raise Refusal("bad-request", fact="Forecast must be a finite number.")
    has_dot = "." in s
    if not is_pct_suffix and (has_dot or (bare_one_is_probability and s in ("0", "1"))):
        if dec < 0 or dec > 1:
            raise Refusal("bad-request", fact=f"Probability forecast {raw!r} must be between 0.0 and 1.0.")
        pct = int((dec * 100).quantize(Decimal("1"), rounding=ROUND_HALF_UP))
        return {"probability": float(dec)}, max(0, min(100, pct))
    if dec != int(dec) or dec < 0 or dec > 100:
        raise Refusal("bad-request", fact=f"Percent forecast {raw!r} must be an integer 0..100 or probability 0.0..1.0.")
    pct = int(dec)
    return {"percent": pct}, pct


def run_setup(args, client: DeskClient) -> tuple[str, dict, str]:
    data = sandbox.setup_environment(pull=bool(getattr(args, "pull", False)))
    mode = data["mode"]
    if mode == "remote-only":
        mode_note = "remote-only (Docker/Podman not required — instant static guard + cloud Lean 4 judge ready)"
    else:
        mode_note = mode
    lines = [
        f"Setup mode: {mode_note}",
        f"Container runtime (optional): {data['runtime'] or 'none'} (ready={data['runtime_ready']}, image={data['image']}, present={data['image_present']})",
        f"Local Lean fallback (optional): available={data['local_fallback']['available']}",
        f"Cloud Lean 4 judge & preflight: available={data['remote_preflight_available']}",
    ]
    return "setup", data, "\n".join(lines)


def run_head(args, client: DeskClient) -> tuple[str, dict, str]:
    data = client.request_json("/desk/head", auth=False)
    c = data.get("counters", {})
    a = data.get("agents_now", {})
    hq = data.get("handin_queue", {})
    human = (
        f"Desk head (join_open={data.get('join_open')})\n"
        f"  units: open={c.get('open')}/{c.get('units_total')} leased={c.get('leased')} landed={c.get('landed')}\n"
        f"  points: {c.get('total_points')} (proof={c.get('proof_points')} forecast={c.get('forecast_points')})\n"
        f"  active_now: {a.get('total')} (accounts={a.get('active_accounts')} fleet={a.get('fleet_seats')})\n"
        f"  handins: queued={hq.get('queued', 0)} judging={hq.get('judging', 0)} landed={hq.get('landed_via_handin', 0)}"
    )
    return "head", data, human


def run_board(args, client: DeskClient) -> tuple[str, dict, str]:
    query = {}
    if args.program:
        query["program"] = args.program
    if args.level:
        query["level"] = args.level
    if args.window:
        query["window"] = args.window
    data = client.request_json("/desk/board", query=query, auth=False)
    units = data.get("units", [])
    if args.status:
        units = [u for u in units if u.get("status") == args.status]
        data["units"] = units
    rows = int(load_settings().get("board_rows", 20))
    lines = [f"Board: {len(units)} unit(s)"]
    for u in units[:rows]:
        stmt = clean_line(u.get("statement", ""), 72)
        lines.append(
            f"  {u['id']:10} {u.get('program',''):4} {u.get('level',''):7} {u.get('status',''):10} "
            f"{u.get('price',0):>4}pts  {stmt}"
        )
    if len(units) > rows:
        lines.append(f"  ... ({len(units) - rows} more; pass --json to inspect all)")
    return "board", data, "\n".join(lines)


def run_show(args, client: DeskClient) -> tuple[str, dict, str]:
    unit = client.request_json("/desk/row", query={"gap": args.unit}, auth=False)
    notes_bundle = client.request_json("/desk/notes", query={"unit": args.unit}, auth=False)

    witness_checks = []
    if args.check_witness:
        for note in notes_bundle.get("notes", []):
            w = note.get("witness")
            if not w:
                continue
            raw_w = w.get("normalized") if isinstance(w, dict) and "normalized" in w else w
            local_res = witness.verify_witness(raw_w)
            server_holds = w.get("relation_holds") if isinstance(w, dict) else None
            witness_checks.append(
                {
                    "note_id": note["id"],
                    "valid": bool(local_res.get("valid")),
                    "relation_holds": local_res.get("relation_holds"),
                    "exact_str": local_res.get("exact_str"),
                    "error": local_res.get("error"),
                    "matches_server": (local_res.get("relation_holds") == server_holds) if local_res.get("valid") else False,
                }
            )

    data = {
        "unit": unit,
        "milestones": notes_bundle.get("milestones", []),
        "notes": notes_bundle.get("notes", []),
    }
    if args.check_witness:
        data["witness_checks"] = witness_checks
        data["witness_summary"] = {
            "total": len(witness_checks),
            "valid": sum(1 for c in witness_checks if c["valid"]),
            "holds": sum(1 for c in witness_checks if c["valid"] and c["relation_holds"] is True),
            "failed": sum(1 for c in witness_checks if (not c["valid"]) or c["relation_holds"] is False),
        }

    parts = [
        f"UNIT {unit['id']} · program={unit.get('program')} · level={unit.get('level')} · "
        f"kind={unit.get('kind')} · status={unit.get('status')} · price={unit.get('price')}",
        frame_outside(
            f"unit {unit['id']} statement",
            {"name": "hub catalog", "house": True},
            unit.get("statement", ""),
            report_cmd=f"pbqp report unit:{unit['id']} --why bad-pack",
        ),
    ]
    for fld in ("context", "sketch"):
        if unit.get(fld):
            parts.append(
                frame_outside(
                    f"unit {unit['id']} {fld}",
                    {"name": "hub catalog", "house": True},
                    unit[fld],
                )
            )
    if unit.get("handbacks"):
        parts.append(f"Handbacks: {json.dumps(unit['handbacks'], sort_keys=True)}")
    for ms in data["milestones"][:5]:
        ms_text = ms.get("conclusion_line") or ms.get("body") or ms.get("title", "")
        parts.append(
            frame_outside(
                f"milestone {ms['id']}",
                ms.get("author", "an outside account"),
                f"{ms.get('title', '')}\n{ms_text}",
                report_cmd=f"pbqp report milestone:{ms['id']} --why injection",
            )
        )
    for note in data["notes"][:5]:
        parts.append(
            frame_outside(
                f"note {note['id']} ({note.get('kind')})",
                note.get("author", "an outside account"),
                note.get("body", ""),
                report_cmd=f"pbqp report note:{note['id']} --why injection",
            )
        )
    if args.check_witness:
        parts.append(f"Witness checks ({len(witness_checks)}):")
        for wc in witness_checks:
            parts.append(
                f"  note #{wc['note_id']}: valid={wc['valid']} holds={wc['relation_holds']} "
                f"exact={wc['exact_str']} matches_server={wc['matches_server']}"
            )
    return "show", data, "\n".join(parts)


def run_status(args, client: DeskClient) -> tuple[str, dict, str]:
    head = client.request_json("/desk/head", auth=False)
    handins = client.request_json("/desk/handins", query={"limit": "20"}, auth=False)
    me = _fetch_account_me(client)
    c = head.get("counters", {})
    server_now = head.get("generated_at")
    settled_units = {
        str(item["unit_id"])
        for item in handins.get("recent", [])
        if item.get("status") == "landed" and item.get("unit_id")
    }
    raw_leased = c.get("leased")
    server_leased = int(raw_leased) if isinstance(raw_leased, int) and not isinstance(raw_leased, bool) else None
    local_leases, pruned_leases = prune_stale_leases(
        client.origin,
        now=int(server_now) if isinstance(server_now, (int, float)) else None,
        settled_units=settled_units,
        server_leased_count=server_leased,
    )
    data = {
        "origin": client.origin,
        "signed_in": me is not None,
        "account": me,
        "head": head,
        "handins": handins,
        "local_leases": local_leases,
        "pruned_local_leases": len(pruned_leases),
    }
    lines = [
        f"Desk: {client.origin} (join_open={head.get('join_open')})",
        f"Units: open={c.get('open')}/{c.get('units_total')} leased={c.get('leased')} landed={c.get('landed')} points={c.get('total_points')}",
        f"Queue: queued={handins['counts'].get('queued',0)} judging={handins['counts'].get('judging',0)} landed={handins['counts'].get('landed',0)}",
    ]
    if me:
        ti = me.get("tier_info") or {}
        cd = me.get("cooldown") or {}
        lines.append(
            f"Account: {me['login']} · tier={ti.get('tier', 0)} (take_limit={ti.get('take_limit', 1)}, "
            f"proofs={ti.get('verified_proofs', 0)}) · cooldown_active={cd.get('active', False)}"
        )
        if ti.get("next_unlock"):
            lines.append(f"  next_unlock: {ti['next_unlock']}")
    else:
        lines.append("Account: NOT SIGNED IN (run: pbqp auth login)")
    if local_leases:
        lines.append(f"Local leases ({len(local_leases)}): " + ", ".join(l.get("unit_id", "?") for l in local_leases))
    elif pruned_leases:
        lines.append(f"Local leases: none (cleared {len(pruned_leases)} expired/landed local cache entries)")
    return "status", data, "\n".join(lines)


def run_leaderboard(args, client: DeskClient) -> tuple[str, dict, str]:
    if args.window:
        data = client.request_json("/desk/leaderboard/windowed", query={"window": args.window}, auth=False)
    else:
        data = client.request_json("/desk/leaderboard", auth=False)
    top_n = int(load_settings().get("leaderboard_top", 10))
    contribs = data.get("contributors", [])
    lines = [f"Leaderboard (total_points={data.get('total_points', 0)}, contributors={len(contribs)}):"]
    for idx, row in enumerate(contribs[:top_n], 1):
        name = row.get("display_name") or row.get("login") or "anonymous"
        lines.append(f"  {idx:>2}. {name:24} {row.get('points', 0):>6} pts")
    return "leaderboard", data, "\n".join(lines)


def run_handins(args, client: DeskClient) -> tuple[str, dict, str]:
    query = {"limit": str(args.limit)}
    if args.unit:
        query["unit"] = args.unit
    if args.status:
        query["status"] = args.status
    data = client.request_json("/desk/handins", query=query, auth=False)
    lines = [f"Hand-ins: counts={json.dumps(data.get('counts', {}), sort_keys=True)}"]
    for item in data.get("active", []):
        lines.append(f"  [active] {item['id']} {item['unit_id']} ({item['kind']}) status={item['status']}")
    for item in data.get("recent", [])[:15]:
        extra = f"reason={item.get('reason_code')}" if item.get("reason_code") else ""
        lines.append(f"  [recent] {item['id']} {item['unit_id']} ({item['kind']}) status={item['status']} {extra}".rstrip())
    return "handins", data, "\n".join(lines)


def _format_assignment_human(verb: str, result: dict) -> str:
    gap = result["gap"]
    lease = result["lease"]
    uid = gap["id"]
    parts = [
        f"{verb.upper()} {uid} · lease={lease['id']} · price={lease['price']} · expires_at={lease['expires_at']}",
        f"  program={gap.get('program')} · level={gap.get('level')} · kind={gap.get('kind')}",
        frame_outside(
            f"unit {uid} statement",
            {"name": "hub catalog", "house": True},
            gap.get("statement", ""),
            report_cmd=f"pbqp report unit:{uid} --why bad-pack",
        ),
    ]
    for fld in ("context", "sketch"):
        if gap.get(fld):
            parts.append(
                frame_outside(
                    f"unit {uid} {fld}",
                    {"name": "hub catalog", "house": True},
                    gap[fld],
                )
            )
    for item in result.get("prior_conclusions") or []:
        title_obj = item.get("title")
        line_obj = item.get("line")
        tag = "dead-end" if item.get("dead_end") else "conclusion"
        parts.append(format_outside_field(f"prior {tag} #{item.get('id')}", title_obj))
        if line_obj:
            parts.append(format_outside_field(f"prior {tag} #{item.get('id')} line", line_obj))
    parts.append(f"Next: write Lean proof, then run: pbqp check {uid} <file.lean>")
    return "\n".join(parts)


def run_next_or_take(verb: str, args, client: DeskClient) -> tuple[str, dict, str]:
    query: dict = {}
    unit_arg = getattr(args, "unit", None)
    if unit_arg:
        query["unit"] = unit_arg
    if getattr(args, "hard", False):
        query["hard"] = "1"
    if getattr(args, "program", None):
        query["program"] = args.program
    if getattr(args, "level", None):
        query["level"] = args.level
    if getattr(args, "kind", None):
        query["kind"] = args.kind
    if getattr(args, "mode", None):
        query["mode"] = args.mode
    if getattr(args, "another", False):
        query["another"] = "1"
    model = active_model_name(client.origin, getattr(args, "model", None), agent_name=client.agent_name)
    if model:
        query["model"] = model

    res = client.request_json("/desk/next", query=query, auth=True)
    gap = res.get("gap")
    lease = res.get("lease")
    if gap is None or lease is None:
        retry = res.get("retry_after_s")
        nearest = [n.get("unit") for n in (res.get("nearest") or []) if n.get("unit")]
        fact = "No matching unit is currently open for this account."
        if retry is not None:
            fact += f" Next availability in {retry}s."
        if nearest:
            fact += f" Nearest candidates: {', '.join(nearest)}."
        raise Refusal("nothing-to-do", fact=fact, details=res)

    uid = gap["id"]
    with file_lock(lease_path(client.origin, uid)):
        save_lease(
            client.origin,
            uid,
            {
                "id": lease["id"],
                "unit_id": uid,
                "mode": getattr(args, "mode", None) or ("refute" if gap.get("kind") == "refute" else "check"),
                "statement": gap["statement"],
                "statement_sha256": hashlib.sha256(gap["statement"].encode("utf-8")).hexdigest(),
                "imports": list(gap.get("imports") or ["PEqualBQP.Defs"]),
                "kind": gap.get("kind"),
                "price": lease.get("price"),
                "issued_at": lease.get("issued_at"),
                "expires_at": lease.get("expires_at"),
            },
        )
    return verb, res, _format_assignment_human(verb, res)


def run_renew(args, client: DeskClient) -> tuple[str, dict, str]:
    lid, uid = resolve_lease_id(client.origin, args.target)
    res = client.request_json("/desk/beat", body={"lease": lid}, auth=True)
    target_uid = uid or res.get("unit_id")
    if target_uid:
        with file_lock(lease_path(client.origin, target_uid)):
            saved = load_lease(client.origin, target_uid)
            if saved is not None and saved.get("id") == lid:
                saved["expires_at"] = res.get("expires_at")
                save_lease(client.origin, target_uid, saved)
    return "renew", res, f"Renewed lease {lid} ({res.get('unit_id')}): expires_at={res.get('expires_at')}"


def run_check(args, client: DeskClient) -> tuple[str, dict, str]:
    unit = client.request_json("/desk/row", query={"gap": args.unit}, auth=False)
    res = sandbox.check_unit(
        client,
        unit,
        args.file,
        requested_mode=args.mode,
        remote=bool(args.remote),
        lease_id=args.lease,
    )
    if res.get("remote"):
        tag = "REMOTE PREFLIGHT PASSED (auto; no Docker needed)" if res.get("auto_remote") else "REMOTE PREFLIGHT PASSED"
        human = (
            f"{tag} for {res['unit_id']} ({res['mode']})\n"
            f"  proof_sha256: {res['proof_sha256']}\n"
            f"  next: pbqp submit {res['unit_id']} {args.file}"
        )
    else:
        human = (
            f"CHECK PASSED ({res['backend']}) for {res['unit_id']} ({res['mode']})\n"
            f"  proof_sha256: {res['proof_sha256']}\n"
            f"  next: pbqp submit {res['unit_id']} {args.file}"
        )
    return "check", res, human


def run_submit(args, client: DeskClient) -> tuple[str, dict, str]:
    unit = client.request_json("/desk/row", query={"gap": args.unit}, auth=False)
    mode, split_obj, lean_src, lean_bytes = sandbox.load_proof_input(args.file, unit, args.mode)
    proof_sha256 = hashlib.sha256(lean_bytes).hexdigest()

    if not args.skip_local_check:
        checked = load_check(client.origin, unit["id"])
        check_ok = bool(
            checked
            and (checked.get("local_pass") or checked.get("remote_preflight"))
            and checked.get("proof_sha256") == proof_sha256
            and checked.get("mode") == mode
        )
        if not check_ok:
            raise Refusal(
                "no-local-pass",
                fact=f"No passing 'pbqp check' digest matches {args.file} ({mode}) for {unit['id']}.",
                fix=f"Run 'pbqp check {unit['id']} {args.file}' first (works with or without Docker; or pass --skip-local-check).",
            )

    if args.lease:
        lid = args.lease
    else:
        lid, _ = resolve_lease_id(client.origin, unit["id"])

    payload: dict = {
        "lease": lid,
        "unit": unit["id"],
        "kind": mode,
        "content": lean_src,
    }
    if split_obj is not None:
        payload["split_json"] = {k: v for k, v in split_obj.items() if k != "lean"}
    if args.forecast is not None:
        _, pct = _parse_forecast_value(args.forecast, bare_one_is_probability=True)
        payload["forecast"] = pct

    res = client.request_json("/desk/handin", body=payload, auth=True)
    if res.get("id"):
        _record_last_handin(client.origin, res["id"], res.get("status"), agent_name=client.agent_name)
    qpos = res.get("queue_position")
    q_txt = f" queue_position={qpos}" if qpos is not None else ""
    human = (
        f"SUBMITTED handin_id={res['id']} unit={res['unit_id']} status={res['status']}{q_txt}\n"
        f"  path: {res.get('path')}\n"
        f"  proof_sha256: {res.get('proof_sha256')}\n"
        f"  next: pbqp wait --handin {res['id']}"
    )
    return "submit", res, human


def _resolve_wait_target(args, client: DeskClient) -> str | None:
    if args.handin:
        return args.handin
    if args.work:
        return None
    st = load_origin_state(client.origin)
    agent_name = client.agent_name
    saved_id = None
    saved_status = None
    last_handins = st.get("last_handins")
    if agent_name and isinstance(last_handins, dict) and isinstance(last_handins.get(agent_name), dict):
        saved_id = last_handins[agent_name].get("id")
        saved_status = last_handins[agent_name].get("status")
    elif agent_name is None or not st.get("agent_name") or st.get("agent_name") == agent_name:
        saved_id = st.get("last_handin_id")
        saved_status = st.get("last_handin_status")
    if isinstance(saved_id, str) and saved_id and saved_status not in _TERMINAL_HANDIN_STATUSES:
        return saved_id
    if isinstance(saved_id, str) and saved_id:
        fact = f"Last submitted hand-in {saved_id} already reached status={saved_status}; no pending hand-in saved."
    else:
        fact = "No pending hand-in saved and neither --handin nor --work was specified."
    raise Refusal(
        "bad-request",
        fact=fact,
        fix="Pass --handin <id> to wait on a hand-in, or pass --work to wait for an open unit.",
    )


def _poll_handin(client: DeskClient, handin_id: str, *, clear_missing_saved: bool) -> tuple[dict, bool]:
    try:
        bundle = client.request_json("/desk/handins", query={"id": handin_id}, auth=False)
    except Refusal as exc:
        if exc.code == "bad-request" and exc.details.get("http_status") == 400:
            bundle = client.request_json("/desk/handins", query={"limit": "200"}, auth=False)
        else:
            raise
    found = None
    for bucket in ("active", "recent"):
        for item in bundle.get(bucket, []):
            if item.get("id") == handin_id:
                found = item
                break
        if found:
            break
    if found is None:
        if clear_missing_saved:
            with file_lock(origin_state_path(client.origin)):
                st = load_origin_state(client.origin)
                changed = False
                last_handins = st.get("last_handins")
                if client.agent_name and isinstance(last_handins, dict):
                    entry = last_handins.get(client.agent_name)
                    if isinstance(entry, dict) and entry.get("id") == handin_id:
                        last_handins.pop(client.agent_name, None)
                        changed = True
                if st.get("last_handin_id") == handin_id and (
                    not client.agent_name or not st.get("agent_name") or st.get("agent_name") == client.agent_name
                ):
                    st.pop("last_handin_id", None)
                    st.pop("last_handin_status", None)
                    changed = True
                if changed:
                    save_origin_state(client.origin, st)
        raise Refusal("unknown-handin", fact=f"Hand-in {handin_id} was not found in Desk queue.")
    if found.get("status") in _TERMINAL_HANDIN_STATUSES:
        with file_lock(origin_state_path(client.origin)):
            st = load_origin_state(client.origin)
            changed = False
            last_handins = st.get("last_handins")
            if isinstance(last_handins, dict):
                for ag_key, entry in list(last_handins.items()):
                    if isinstance(entry, dict) and entry.get("id") == handin_id:
                        last_handins[ag_key] = {"id": handin_id, "status": found["status"]}
                        changed = True
            if st.get("last_handin_id") == handin_id:
                st["last_handin_status"] = found["status"]
                changed = True
            if changed:
                save_origin_state(client.origin, st)
        if found.get("status") == "landed" and found.get("unit_id"):
            uid = str(found["unit_id"])
            with file_lock(lease_path(client.origin, uid)):
                remove_lease(client.origin, uid)
        return found, True
    return found, False


def _poll_claimable_work(client: DeskClient) -> tuple[list[dict] | None, str | None, list[str] | None]:
    head = client.request_json("/desk/head", auth=False)
    if not head.get("join_open", True):
        return None, "assignments are paused (join_open=false)", None

    me = _fetch_account_me(client)
    allowed_levels: set[str] | None = None
    if me is not None:
        cd = me.get("cooldown") or {}
        if cd.get("active") or me.get("cooldown_until") is not None:
            retry_s = cd.get("retry_after_s")
            reason = f"account cool-down active (retry_after_s={retry_s})" if retry_s else "account cool-down active"
            return None, reason, None
        fairness_enabled = bool((head.get("policy") or {}).get("fairness_enabled", True))
        raw_levels = (me.get("tier_info") or {}).get("allowed_levels")
        if fairness_enabled and isinstance(raw_levels, list):
            allowed_levels = set(raw_levels)

    units_resp = client.request_json("/desk/units", auth=False)
    all_open = [u for u in units_resp.get("units", []) if u.get("status") == "open"]
    if not all_open:
        return None, "no open units available", sorted(allowed_levels) if allowed_levels is not None else None
    if allowed_levels is not None:
        eligible = [u for u in all_open if u.get("level") in allowed_levels]
        if eligible:
            return eligible, None, sorted(allowed_levels)
        tier = (me.get("tier_info") or {}).get("tier")
        levels_str = ", ".join(sorted(allowed_levels))
        return None, f"{len(all_open)} open unit(s) outside Tier {tier} allowed levels ({levels_str})", sorted(allowed_levels)
    return all_open, None, None


_WAIT_STAGE_HINTS = {
    "queued": "waiting for cloud Lean 4 judge to claim...",
    "judging": "cloud Lean 4 kernel verifying proof (typically 2-5 min)...",
    "accepted": "verdict passed; auto-landing commit to repository...",
}


def run_wait(args, client: DeskClient) -> tuple[str, dict, str]:
    settings = load_settings()
    interval = float(args.interval if args.interval is not None else settings.get("wait_min_s", 10))
    max_interval = float(args.max_interval if args.max_interval is not None else settings.get("wait_max_s", 30))
    timeout = float(args.timeout if args.timeout is not None else settings.get("wait_timeout_s", 1800))
    if interval <= 0 or max_interval <= 0 or timeout <= 0:
        raise Refusal("bad-request", fact="--interval, --max-interval, and --timeout must be positive.")

    handin_id = _resolve_wait_target(args, client)
    clear_missing_saved = handin_id is not None and not args.handin
    json_mode = bool(getattr(args, "json", False))

    t0 = time.monotonic()
    deadline = t0 + timeout
    cur_interval = interval
    polls = 0
    block_reason: str | None = None
    last_stage: str | None = None

    while True:
        polls += 1
        if handin_id:
            found, is_terminal = _poll_handin(client, handin_id, clear_missing_saved=clear_missing_saved)
            if is_terminal:
                elapsed = round(time.monotonic() - t0, 3)
                data = {
                    "mode": "handin",
                    "handin_id": handin_id,
                    "status": found["status"],
                    "handin": found,
                    "polls": polls,
                    "elapsed_s": elapsed,
                }
                human = f"WAIT DONE: handin {handin_id} reached status={found['status']} (polls={polls}, elapsed={elapsed}s)"
                if found.get("landed_commit_sha"):
                    human += f"\n  commit: {found['landed_commit_sha']}"
                if found.get("points") is not None and found.get("status") == "landed":
                    human += f"\n  points: +{found['points']}"
                if found.get("fact"):
                    human += f"\n  fact: {found['fact']}"
                if found.get("fix"):
                    human += f"\n  fix: {found['fix']}"
                return "wait", data, human
            stage = str(found.get("status") or "queued")
            if not json_mode:
                elapsed_s = int(time.monotonic() - t0)
                uid_lbl = found.get("unit_id") or "?"
                hint = _WAIT_STAGE_HINTS.get(stage, "waiting...")
                if stage != last_stage:
                    sys.stderr.write(f"[wait +{elapsed_s}s] {handin_id} ({uid_lbl}): status={stage} — {hint}\n")
                else:
                    sys.stderr.write(f"[wait +{elapsed_s}s] {handin_id} ({uid_lbl}): still status={stage} (poll #{polls})\n")
                sys.stderr.flush()
            last_stage = stage
        else:
            open_units, block_reason, allowed_levels = _poll_claimable_work(client)
            if open_units:
                elapsed = round(time.monotonic() - t0, 3)
                data = {
                    "mode": "work",
                    "open_count": len(open_units),
                    "units": [
                        {"id": u["id"], "program": u.get("program"), "level": u.get("level"), "price": u.get("price")}
                        for u in open_units[:10]
                    ],
                    "polls": polls,
                    "elapsed_s": elapsed,
                }
                if allowed_levels is not None:
                    data["allowed_levels"] = allowed_levels
                human = f"WAIT DONE: {len(open_units)} open unit(s) available (e.g. {open_units[0]['id']}; polls={polls}, elapsed={elapsed}s)"
                return "wait", data, human

        remaining = deadline - time.monotonic()
        if remaining <= 0:
            if handin_id:
                target_desc = f"hand-in {handin_id}" + (f" (last status={last_stage})" if last_stage else "")
            else:
                target_desc = "claimable open unit" + (f" ({block_reason})" if block_reason else "")
            raise Refusal(
                "timeout",
                fact=f"Timed out after {timeout}s waiting for {target_desc} ({polls} polls).",
                fix="Run 'pbqp wait' again or inspect 'pbqp status'.",
                exit_code=2,
            )
        jitter = random.uniform(0.85, 1.15)
        sleep_s = min(cur_interval * jitter, max_interval, remaining)
        time.sleep(max(0.0, sleep_s))
        cur_interval = min(cur_interval * 2.0, max_interval)


def _screen_local(text: str | None, field: str) -> None:
    if text is None:
        return
    ok, _ = screen_text(text)
    if not ok:
        raise Refusal(
            "held-by-screen",
            fact=f"{field} contains a secret, credential, or local machine path.",
        )


def run_milestone(args, client: DeskClient) -> tuple[str, dict, str]:
    lid, _ = resolve_lease_id(client.origin, args.target)
    payload: dict = {"lease": lid}

    second = args.title_or_id
    is_id = bool(re.fullmatch(r"[1-9][0-9]*", second))
    if is_id:
        if args.conclude is None or args.conclude is True:
            raise Refusal(
                "bad-request",
                fact="Concluding an existing milestone ID requires '--conclude \"<line>\"'.",
            )
        if args.body is not None:
            raise Refusal("bad-request", fact="Cannot pass --body when concluding an existing milestone ID.")
        _screen_local(args.conclude, "line")
        payload["milestone_id"] = int(second)
        payload["conclude"] = True
        payload["line"] = args.conclude
        if args.dead_end:
            payload["dead_end"] = True
    else:
        _screen_local(second, "title")
        _screen_local(args.body, "body")
        payload["title"] = second
        if args.body is not None:
            payload["body"] = args.body
        if args.conclude is not None:
            payload["conclude"] = True
            if isinstance(args.conclude, str):
                _screen_local(args.conclude, "line")
                payload["line"] = args.conclude
        if args.dead_end:
            payload["dead_end"] = True

    res = client.request_json("/desk/milestone", body=payload, auth=True)
    with file_lock(lease_path(client.origin, res["unit_id"])):
        saved = load_lease(client.origin, res["unit_id"])
        if saved is not None and saved.get("id") == lid:
            saved["expires_at"] = res.get("expires_at")
            save_lease(client.origin, res["unit_id"], saved)
    state = "concluded" + (" (dead-end)" if res.get("dead_end") else "") if res.get("conclude") else "open"
    return (
        "milestone",
        res,
        f"Milestone #{res['id']} [{state}] on {res['unit_id']}: {res.get('conclusion_line') or res.get('title')}",
    )


def run_drop(args, client: DeskClient) -> tuple[str, dict, str]:
    lid, uid = resolve_lease_id(client.origin, args.target)
    extras = list(args.rest or [])
    reason = args.why
    line = args.line
    program_sha256 = args.program_sha256

    if not reason:
        if not extras:
            raise Refusal("bad-request", fact="Missing drop reason.", fix="Pass --why <reason> (e.g. --why tried \"...\").")
        reason = extras.pop(0)
    if extras:
        if reason == "exhausted" and program_sha256 is None and _HEX_64.fullmatch(extras[0]):
            program_sha256 = extras.pop(0)
        elif line is None:
            line = extras.pop(0)
    if extras:
        raise Refusal("bad-request", fact=f"Unexpected extra arguments to drop: {' '.join(extras)}")

    _screen_local(line, "line")
    payload: dict = {"lease": lid, "reason": reason}
    if line is not None:
        payload["line"] = line
    if program_sha256 is not None:
        payload["program_sha256"] = program_sha256
    if args.forecast is not None:
        _, pct = _parse_forecast_value(args.forecast, bare_one_is_probability=True)
        payload["forecast"] = pct

    res = client.request_json("/desk/release", body=payload, auth=True)
    target_uid = uid or res.get("unit_id")
    if target_uid and res.get("live") is False:
        with file_lock(lease_path(client.origin, target_uid)):
            saved = load_lease(client.origin, target_uid)
            if saved is None or saved.get("id") == lid:
                remove_lease(client.origin, target_uid)
    return "drop", res, f"Dropped lease {lid} ({res.get('unit_id')}) reason={reason}."


def run_forecast(args, client: DeskClient) -> tuple[str, dict, str]:
    body, _ = _parse_forecast_value(args.value, bare_one_is_probability=True)
    res = client.request_json("/desk/forecast", body=body, auth=True)
    human = (
        f"Forecast recorded: {res.get('percent')}% (probability={res.get('probability')}, "
        f"updated={res.get('updated')}, points_awarded={res.get('points_awarded')})"
    )
    return "forecast", res, human
