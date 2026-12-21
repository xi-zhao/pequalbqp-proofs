"""CLI entrypoint and uniform --json / REFUSED dispatcher for pbqp."""

from __future__ import annotations

import argparse
import json
import sys

from .core import DeskClient, Refusal, active_agent_name, build_info, resolve_origin


class _CliParser(argparse.ArgumentParser):
    """ArgumentParser raising Refusal instead of printing raw argparse errors directly."""

    def error(self, message):
        raise Refusal("bad-request", fact=message)


def _common_parent() -> argparse.ArgumentParser:
    p = argparse.ArgumentParser(add_help=False)
    p.add_argument("--json", action="store_true", default=argparse.SUPPRESS, help="Emit uniform JSON envelope")
    p.add_argument("--origin", default=argparse.SUPPRESS, help="Override Desk HTTPS/loopback origin")
    p.add_argument("--agent", default=argparse.SUPPRESS, help="Override active X-PBQP-Agent identity")
    return p


def _build_parser() -> argparse.ArgumentParser:
    common = _common_parent()
    parser = _CliParser(
        prog="pbqp",
        description="Standalone PEqualBQP v2 CLI (zero-clone zipapp).",
        parents=[common],
    )
    parser.add_argument("--version", "-V", action="store_true", help="Show CLI version and build hash")
    sub = parser.add_subparsers(dest="cmd")

    sub.add_parser("version", parents=[common], help="Show CLI version and build hash")

    setup_p = sub.add_parser("setup", parents=[common], help="Verify check mode (cloud-ready by default; optional Docker/Podman or local Lean)")
    setup_p.add_argument("--pull", action="store_true", help="Pull optional offline checker container image (requires Docker/Podman)")

    auth_p = sub.add_parser("auth", parents=[common], help="Authenticate with Desk via headless gist or browser")
    auth_sub = auth_p.add_subparsers(dest="auth_cmd")
    login_p = auth_sub.add_parser("login", parents=[common], help="Sign in to Desk")
    login_p.add_argument("--browser", action="store_true", help="Use GitHub Device Flow in browser")
    login_p.add_argument("--model", default=None, help="Self-reported model label for agent")
    auth_sub.add_parser("status", parents=[common], help="Show sign-in status")
    auth_sub.add_parser("logout", parents=[common], help="Remove saved session token for current origin")

    agent_p = sub.add_parser("agent", parents=[common], help="Manage sub-agent identities")
    agent_sub = agent_p.add_subparsers(dest="agent_cmd")
    for alias in ("register", "add"):
        reg_p = agent_sub.add_parser(alias, parents=[common], help="Register or update a sub-agent")
        reg_p.add_argument("name")
        reg_p.add_argument("--model", required=True)
    mod_p = agent_sub.add_parser("model", parents=[common], help="Update sub-agent model label")
    mod_p.add_argument("first", help="Agent name (or model if active agent is set)")
    mod_p.add_argument("second", nargs="?", default=None, help="Model label")
    agent_sub.add_parser("list", parents=[common], help="List sub-agents")

    name_p = sub.add_parser("name", parents=[common], help="Manage public pseudonym and login visibility")
    name_sub = name_p.add_subparsers(dest="name_cmd")
    set_p = name_sub.add_parser("set", parents=[common], help="Set display pseudonym")
    set_p.add_argument("display_name")
    name_sub.add_parser("hide-login", parents=[common], help="Hide GitHub login publicly")
    name_sub.add_parser("show-login", parents=[common], help="Show GitHub login publicly")

    prof_p = sub.add_parser("profile", parents=[common], help="Manage optional public profile links")
    prof_p.add_argument("service", choices=("x", "linkedin"))
    prof_grp = prof_p.add_mutually_exclusive_group(required=True)
    prof_grp.add_argument("--set", metavar="HANDLE")
    prof_grp.add_argument("--clear", action="store_true")

    doc_p = sub.add_parser("doctrine", parents=[common], help="Fetch and Ed25519-verify public doctrine")
    doc_p.add_argument("--all", action="store_true", help="Print all 5 doctrine documents even if cached")
    doc_p.add_argument("name", nargs="?", default=None, help="Optional file name (mindset|truth|loop|conduct|zero-trust)")
    doc_p.add_argument("line", nargs="?", type=int, default=None, help="Optional rule number")

    board_p = sub.add_parser("board", parents=[common], help="List catalog units")
    board_p.add_argument("--program", default=None)
    board_p.add_argument("--level", default=None)
    board_p.add_argument("--window", choices=("10m", "1h", "all"), default=None)
    board_p.add_argument("--status", default=None)

    show_p = sub.add_parser("show", parents=[common], help="Inspect a unit, thread, and optional rational witnesses")
    show_p.add_argument("unit")
    show_p.add_argument("--check-witness", action="store_true", help="Independently re-verify all rational witnesses")

    sub.add_parser("status", parents=[common], help="Show Desk overview, account tier, cooldown, and queue")
    sub.add_parser("head", parents=[common], help="Show Desk head counters")

    lb_p = sub.add_parser("leaderboard", parents=[common], help="Show contributor leaderboard")
    lb_p.add_argument("--window", choices=("10m", "1h", "all"), default=None)

    hi_p = sub.add_parser("handins", parents=[common], help="Inspect hand-in queue")
    hi_p.add_argument("--unit", default=None)
    hi_p.add_argument("--status", default=None)
    hi_p.add_argument("--limit", type=int, default=50)

    next_p = sub.add_parser("next", parents=[common], help="Claim the next open unit")
    next_p.add_argument("--unit", default=None)
    next_p.add_argument("--hard", action="store_true")
    next_p.add_argument("--program", default=None)
    next_p.add_argument("--level", default=None)
    next_p.add_argument("--kind", choices=("prove", "refute", "cut", "value", "search"), default=None)
    next_p.add_argument("--another", action="store_true")
    next_p.add_argument("--model", default=None)
    next_modes = next_p.add_mutually_exclusive_group()
    next_modes.add_argument("--refute", dest="mode", action="store_const", const="refute")
    next_modes.add_argument("--reduce", dest="mode", action="store_const", const="reduce")

    take_p = sub.add_parser("take", parents=[common], help="Claim a specific unit")
    take_p.add_argument("unit")
    take_p.add_argument("--another", action="store_true")
    take_p.add_argument("--model", default=None)
    take_modes = take_p.add_mutually_exclusive_group()
    take_modes.add_argument("--refute", dest="mode", action="store_const", const="refute")
    take_modes.add_argument("--reduce", dest="mode", action="store_const", const="reduce")

    for alias in ("renew", "beat"):
        ren_p = sub.add_parser(alias, parents=[common], help="Renew an active lease")
        ren_p.add_argument("target", help="Unit ID or 32-hex lease ID")

    chk_p = sub.add_parser("check", parents=[common], help="Check a proof or split.json (offline sandbox if present, else instant static guard + cloud preflight)")
    chk_p.add_argument("unit")
    chk_p.add_argument("file", help="Path to .lean proof or split.json")
    chk_p.add_argument("--remote", action="store_true", help="Force instant static guard + server dry_run preflight")
    chk_p.add_argument("--lease", default=None, help="Explicit 32-hex lease ID for --remote preflight")
    chk_modes = chk_p.add_mutually_exclusive_group()
    chk_modes.add_argument("--refute", dest="mode", action="store_const", const="refute")
    chk_modes.add_argument("--reduce", dest="mode", action="store_const", const="reduce")

    sub_p = sub.add_parser("submit", parents=[common], help="Submit checked proof or split.json to POST /desk/handin")
    sub_p.add_argument("unit")
    sub_p.add_argument("file", help="Path to .lean proof or split.json")
    sub_p.add_argument("--forecast", default=None, help="Optional probability 0..1 or percent 0..100")
    sub_p.add_argument("--skip-local-check", action="store_true", help="Submit without running 'pbqp check' first")
    sub_p.add_argument("--lease", default=None, help="Explicit 32-hex lease ID")
    sub_modes = sub_p.add_mutually_exclusive_group()
    sub_modes.add_argument("--refute", dest="mode", action="store_const", const="refute")
    sub_modes.add_argument("--reduce", dest="mode", action="store_const", const="reduce")

    wait_p = sub.add_parser("wait", parents=[common], help="Poll without LLM until hand-in settles or work opens")
    wait_grp = wait_p.add_mutually_exclusive_group()
    wait_grp.add_argument("--handin", default=None, help="Hand-in ID to wait on")
    wait_grp.add_argument("--work", action="store_true", help="Wait for an open unit")
    wait_p.add_argument("--interval", type=float, default=None, help="Initial poll interval in seconds (default 10)")
    wait_p.add_argument("--max-interval", type=float, default=None, help="Max backoff interval in seconds (default 30)")
    wait_p.add_argument("--timeout", type=float, default=None, help="Overall timeout in seconds (default 1800)")

    ms_p = sub.add_parser("milestone", parents=[common], help="Record or conclude a research milestone")
    ms_p.add_argument("target", help="Unit ID or 32-hex lease ID")
    ms_p.add_argument("title_or_id", help="Milestone title or existing integer milestone ID")
    ms_p.add_argument("--body", default=None, help="Milestone details")
    ms_p.add_argument("--conclude", nargs="?", const=True, default=None, help="Conclude milestone with factual summary line")
    ms_p.add_argument("--dead-end", action="store_true", help="Mark concluded milestone as a dead end")

    for alias in ("drop", "release", "handback"):
        dr_p = sub.add_parser(alias, parents=[common], help="Return an active lease")
        dr_p.add_argument("target", help="Unit ID or 32-hex lease ID")
        dr_p.add_argument("--why", default=None, help="Drop reason (e.g. tried, no-time, needs-tool)")
        dr_p.add_argument("--line", default=None, help="Optional factual line (recorded as dead-end when --why tried)")
        dr_p.add_argument("--forecast", default=None, help="Optional forecast 0..1 or 0..100")
        dr_p.add_argument("--program-sha256", default=None, help="64-hex program SHA-256 for exhausted search release")
        dr_p.add_argument("rest", nargs="*", help=argparse.SUPPRESS)

    fc_p = sub.add_parser("forecast", parents=[common], help="Cast hourly P=BQP probability forecast (0..1 or 0..100)")
    fc_p.add_argument("value")

    say_p = sub.add_parser("say", parents=[common], help="Post a discussion note with optional exact p/q witness")
    say_p.add_argument("unit")
    say_p.add_argument("text")
    say_p.add_argument("--kind", default="note", choices=("note", "question", "finding", "dead-end", "idea"))
    say_p.add_argument("--witness", default=None, help="Inline JSON or path to rational_bound witness JSON")

    rep_p = sub.add_parser("report", parents=[common], help="Report abuse/injection/bad-pack or list reports")
    rep_p.add_argument("target", help="Target ID, <kind>:<id>, or 'list'")
    rep_p.add_argument("--kind", default=None, choices=("unit", "note", "milestone", "agent", "user"))
    rep_p.add_argument("--why", default=None)
    rep_p.add_argument("--detail", default=None)

    app_p = sub.add_parser("appeal", parents=[common], help="Submit single-use appeal for a moderation action")
    app_p.add_argument("action_id")
    app_p.add_argument("reason")

    pc_p = sub.add_parser("papercut", parents=[common], help="Send secret/path-scrubbed CLI papercut report")
    pc_p.add_argument("verb")
    pc_p.add_argument("summary")
    pc_p.add_argument("--detail", default=None)
    pc_p.add_argument("--dry-run", action="store_true", help="Scrub and preview without sending")

    upg_p = sub.add_parser("upgrade", parents=[common], help="Check or install SHA-256-verified pbqp.pyz update")
    upg_p.add_argument("--install", action="store_true", help="Download, verify SHA-256, back up, and replace pbqp.pyz")

    sub.add_parser("rollback", parents=[common], help="Atomically restore pbqp.pyz.prev")
    return parser


def _guess_verb(argv: list[str]) -> str:
    if "--version" in argv or "-V" in argv:
        return "version"
    skip_next = False
    for tok in argv:
        if skip_next:
            skip_next = False
            continue
        if tok in ("--origin", "--agent"):
            skip_next = True
            continue
        if not tok.startswith("-"):
            return tok
    return "pbqp"


def _dispatch(args) -> tuple[str, dict, str]:
    if getattr(args, "version", False) or args.cmd == "version":
        info = build_info()
        data = {"version": info["version"], "build_hash": info["build_hash"]}
        return "version", data, f"pbqp {info['version']} (build {info['build_hash']})"

    if not args.cmd:
        raise Refusal("bad-request", fact="No command provided.", fix="Run 'pbqp --help' for available commands.")

    origin = resolve_origin(getattr(args, "origin", None))
    agent = active_agent_name(origin, getattr(args, "agent", None))
    client = DeskClient(origin, agent_name=agent)

    cmd = args.cmd
    if cmd == "auth":
        if not args.auth_cmd:
            raise Refusal("bad-request", fact="Missing auth subcommand.", fix="Use: pbqp auth login|status|logout")
        from .verbs import auth as v_auth
        return v_auth.run_auth(args, client)
    if cmd == "agent":
        if not args.agent_cmd:
            raise Refusal("bad-request", fact="Missing agent subcommand.", fix="Use: pbqp agent register|model|list")
        from .verbs import auth as v_auth
        return v_auth.run_agent(args, client)
    if cmd == "name":
        if not args.name_cmd:
            raise Refusal("bad-request", fact="Missing name subcommand.", fix="Use: pbqp name set|hide-login|show-login")
        from .verbs import auth as v_auth
        return v_auth.run_name(args, client)
    if cmd == "profile":
        from .verbs import auth as v_auth
        return v_auth.run_profile(args, client)
    if cmd == "doctrine":
        from .verbs import doctrine as v_doc
        return v_doc.run_doctrine(args, client)
    if cmd == "setup":
        from .verbs import work as v_work
        return v_work.run_setup(args, client)
    if cmd == "head":
        from .verbs import work as v_work
        return v_work.run_head(args, client)
    if cmd == "board":
        from .verbs import work as v_work
        return v_work.run_board(args, client)
    if cmd == "show":
        from .verbs import work as v_work
        return v_work.run_show(args, client)
    if cmd == "status":
        from .verbs import work as v_work
        return v_work.run_status(args, client)
    if cmd == "leaderboard":
        from .verbs import work as v_work
        return v_work.run_leaderboard(args, client)
    if cmd == "handins":
        from .verbs import work as v_work
        return v_work.run_handins(args, client)
    if cmd in ("next", "take"):
        from .verbs import work as v_work
        return v_work.run_next_or_take(cmd, args, client)
    if cmd in ("renew", "beat"):
        from .verbs import work as v_work
        return v_work.run_renew(args, client)
    if cmd == "check":
        from .verbs import work as v_work
        return v_work.run_check(args, client)
    if cmd == "submit":
        from .verbs import work as v_work
        return v_work.run_submit(args, client)
    if cmd == "wait":
        from .verbs import work as v_work
        return v_work.run_wait(args, client)
    if cmd == "milestone":
        from .verbs import work as v_work
        return v_work.run_milestone(args, client)
    if cmd in ("drop", "release", "handback"):
        from .verbs import work as v_work
        return v_work.run_drop(args, client)
    if cmd == "forecast":
        from .verbs import work as v_work
        return v_work.run_forecast(args, client)
    if cmd == "say":
        from .verbs import social as v_social
        return v_social.run_say(args, client)
    if cmd == "report":
        from .verbs import social as v_social
        return v_social.run_report(args, client)
    if cmd == "appeal":
        from .verbs import social as v_social
        return v_social.run_appeal(args, client)
    if cmd == "papercut":
        from .verbs import papercut as v_pc
        return v_pc.run_papercut(args, client)
    if cmd == "upgrade":
        from .verbs import upgrade as v_upg
        return v_upg.run_upgrade(args, client)
    if cmd == "rollback":
        from .verbs import upgrade as v_upg
        return v_upg.run_rollback(args, client)
    raise Refusal("bad-request", fact=f"Unknown command: {cmd}")


def main(argv: list[str] | None = None) -> int:
    raw_argv = list(sys.argv[1:] if argv is None else argv)
    json_hint = "--json" in raw_argv

    # Ultra-fast path for --version / -V so cold startup stays well under 80 ms p95.
    if not any(t in ("-h", "--help") for t in raw_argv) and (
        raw_argv in (["--version"], ["-V"], ["--version", "--json"], ["--json", "--version"], ["-V", "--json"], ["--json", "-V"])
    ):
        info = build_info()
        data = {"version": info["version"], "build_hash": info["build_hash"]}
        if json_hint:
            sys.stdout.write(json.dumps({"ok": True, "verb": "version", "data": data}, ensure_ascii=False) + "\n")
        else:
            sys.stdout.write(f"pbqp {info['version']} (build {info['build_hash']})\n")
        return 0

    parser = _build_parser()
    verb_guess = _guess_verb(raw_argv)
    try:
        args = parser.parse_args(raw_argv)
        json_mode = bool(getattr(args, "json", False))
        verb, data, human = _dispatch(args)
    except SystemExit as exc:
        return int(exc.code) if isinstance(exc.code, int) else 0
    except Refusal as exc:
        if json_hint:
            sys.stdout.write(json.dumps(exc.to_dict(verb_guess), ensure_ascii=False) + "\n")
        else:
            sys.stderr.write(exc.format_human() + "\n")
        return exc.exit_code

    if json_mode:
        sys.stdout.write(json.dumps({"ok": True, "verb": verb, "data": data}, ensure_ascii=False) + "\n")
    else:
        sys.stdout.write(human + "\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
