"""CLI entrypoint for `python3 -m packer` (wrapped by `tools/pbqp-pack.sh`)."""

from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import sys

from fleet.budget import BudgetLedger

from .catalog import get_unit_candidate, list_reducible_candidates
from .models import RubricThresholds
from .pipeline import run_cut_pipeline, verify_staged_pack
from .providers import RoleEndpoint
from .publisher import publish_staged_pack

ROOT = Path(__file__).resolve().parents[1]
DEFAULT_DESK_URL = "https://desk.onemorebench.com"
DEFAULT_CONFIG_PATH = ROOT / "packer" / "config.example.json"


def _load_config(path: Path | None) -> dict:
    cfg_path = path or DEFAULT_CONFIG_PATH
    if not cfg_path.is_file():
        raise FileNotFoundError(f"packer config not found: {cfg_path}")
    return json.loads(cfg_path.read_text(encoding="utf-8"))


def _build_ledger(cfg: dict, state_path: Path | None) -> BudgetLedger:
    b = cfg.get("budget") or {}
    path = state_path or Path(
        os.environ.get("PBQP_PACKER_BUDGET_FILE", str(Path.home() / ".cache" / "pbqp-packer" / "budget.json"))
    )
    return BudgetLedger(
        path,
        max_usd_per_day=float(b.get("max_usd_per_day", 10.0)),
        max_tokens_per_day=int(b.get("max_tokens_per_day", 500_000)),
        max_calls_per_day=int(b.get("max_calls_per_day", 60)),
        input_usd_per_1m=float(b.get("input_usd_per_1m", 0.0)),
        output_usd_per_1m=float(b.get("output_usd_per_1m", 0.0)),
    )


def _cmd_inspect(args: argparse.Namespace) -> int:
    desk_url = args.desk_url or os.environ.get("PBQP_DESK_URL") or DEFAULT_DESK_URL
    units = list_reducible_candidates(
        Path(args.repo_root),
        desk_url=desk_url,
        offline=args.offline,
        program=args.program or None,
        include_landed=args.include_landed,
        hard_only=args.hard_only,
    )
    if args.json:
        print(json.dumps([u.to_dict() for u in units], indent=2, ensure_ascii=False))
        return 0
    print(f"{'ID':10} {'PROG':4} {'LEVEL':6} {'STATUS':7} {'PRICE':5} {'CUTS':5} {'STATEMENT'}")
    print("-" * 96)
    for u in units:
        stmt = u.statement if len(u.statement) <= 50 else u.statement[:47] + "..."
        print(
            f"{u.id:10} {u.program:4} {u.level:6} {u.status:7} {u.price:5d} "
            f"{u.existing_cuts}/3   {stmt}"
        )
    return 0


def _cmd_run(args: argparse.Namespace) -> int:
    repo = Path(args.repo_root).resolve()
    cfg = _load_config(Path(args.config) if args.config else None)
    desk_url = args.desk_url or os.environ.get("PBQP_DESK_URL") or cfg.get("desk_url") or DEFAULT_DESK_URL

    coder = RoleEndpoint.from_dict("coder", cfg["coder"])
    if args.review_file:
        reviewer = RoleEndpoint(
            role="reviewer",
            provider="file",
            model=args.reviewer_model or "external-reviewer",
            response_file=args.review_file,
        )
    else:
        reviewer = RoleEndpoint.from_dict("reviewer", cfg["reviewer"])

    if args.unit:
        unit = get_unit_candidate(repo, args.unit, desk_url=desk_url, offline=args.offline)
    else:
        candidates = list_reducible_candidates(
            repo,
            desk_url=desk_url,
            offline=args.offline,
            program=args.program or "end",
            hard_only=args.hard_only,
        )
        eligible = [c for c in candidates if c.slots_remaining > 0]
        if not eligible:
            print("No open reducible units with free cut slots found.", file=sys.stderr)
            return 1
        unit = eligible[0]

    base_rubric = RubricThresholds.from_dict(cfg.get("rubric"))
    thresholds = RubricThresholds(
        min_value=args.min_value if args.min_value is not None else base_rubric.min_value,
        min_verifiability=(
            args.min_verifiability
            if args.min_verifiability is not None
            else base_rubric.min_verifiability
        ),
        min_hardness=args.min_hardness if args.min_hardness is not None else base_rubric.min_hardness,
        max_child_chars=(
            args.max_child_chars if args.max_child_chars is not None else base_rubric.max_child_chars
        ),
    )

    ledger = _build_ledger(cfg, Path(args.budget_file) if args.budget_file else None)
    if args.out_dir:
        out_dir = Path(args.out_dir)
    else:
        cfg_out = Path(cfg.get("out_dir") or ".pbqp-packs")
        out_dir = cfg_out if cfg_out.is_absolute() else (repo / cfg_out)

    result = run_cut_pipeline(
        repo,
        unit,
        coder=coder,
        reviewer=reviewer,
        out_dir=out_dir,
        slot=args.slot,
        ledger=ledger,
        allow_same_model=args.allow_same_model,
        thresholds=thresholds,
        check_nontrivial=not args.skip_trivial_probe,
        max_revisions=args.max_revisions,
        max_repairs=args.max_repairs,
        checker_timeout_s=args.checker_timeout,
    )
    payload = {
        "state": result.state.value,
        "pack_dir": str(result.pack_dir) if result.pack_dir else None,
        "error": result.error,
        "package": result.package.to_dict() if result.package else None,
    }
    print(json.dumps(payload, indent=2, ensure_ascii=False))
    return 0 if result.package is not None else 1


def _cmd_verify_pack(args: argparse.Namespace) -> int:
    pkg, verdict = verify_staged_pack(
        Path(args.repo_root).resolve(),
        Path(args.pack_dir),
        checker_timeout_s=args.checker_timeout,
        allow_existing=args.allow_existing,
    )
    print(
        json.dumps(
            {
                "verified": True,
                "parent_id": pkg.parent_id,
                "rel_path": pkg.rel_path,
                "file_sha256": pkg.file_sha256,
                "status_line": verdict.status_line,
                "children": [c.to_dict() for c in verdict.children],
            },
            indent=2,
            ensure_ascii=False,
        )
    )
    return 0


def _cmd_publish(args: argparse.Namespace) -> int:
    desk_url = args.desk_url or os.environ.get("PBQP_DESK_URL") or DEFAULT_DESK_URL
    outcome = publish_staged_pack(
        Path(args.repo_root).resolve(),
        Path(args.pack_dir),
        desk_url=desk_url,
        confirm=args.confirm,
        same_repo=args.same_repo,
        unleased=args.unleased,
        skip_recheck=args.skip_recheck,
        checker_timeout_s=args.checker_timeout,
        offline=args.offline,
    )
    print(
        json.dumps(
            {
                "mode": outcome.mode,
                "parent_id": outcome.parent_id,
                "rel_path": outcome.rel_path,
                "file_sha256": outcome.file_sha256,
                "desk_url": outcome.desk_url,
                "commands": outcome.commands,
                "message": outcome.message,
            },
            indent=2,
            ensure_ascii=False,
        )
    )
    return 0


def build_parser() -> argparse.ArgumentParser:
    p = argparse.ArgumentParser(
        prog="python3 -m packer",
        description="Multi-model Lean 4 `--kind cut` decomposer, verifier, and safe publisher for PEqualBQP.",
    )
    p.add_argument("--repo-root", default=str(ROOT), help="Path to pequalbqp-proofs checkout.")
    sub = p.add_subparsers(dest="cmd", required=True)

    p_ins = sub.add_parser("inspect", help="List open reducible units and live cut-slot headroom.")
    p_ins.add_argument("--desk-url", default="", help="Proof Desk base URL.")
    p_ins.add_argument("--program", default="", help="Filter by program (e.g. end, sim, deq).")
    p_ins.add_argument("--hard-only", action="store_true", help="Show only hard/open frontier units.")
    p_ins.add_argument("--offline", action="store_true", help="Skip live Desk query; read local catalog only.")
    p_ins.add_argument("--include-landed", action="store_true", help="Include landed units.")
    p_ins.add_argument("--json", action="store_true", help="Emit JSON output.")

    p_run = sub.add_parser("run", help="Synthesize, Lean-certify, red-team, and stage a cut package (dry-run).")
    p_run.add_argument("--config", default="", help="Packer JSON config path.")
    p_run.add_argument("--unit", default="", help="Target parent unit ID (e.g. L-end-7). Auto-selects if omitted.")
    p_run.add_argument("--program", default="end", help="Auto-selection program filter when --unit is omitted.")
    p_run.add_argument("--hard-only", action="store_true", help="Auto-select only from hard/open frontier units.")
    p_run.add_argument("--slot", type=int, default=None, help="Explicit reduction slot 1..999.")
    p_run.add_argument("--desk-url", default="", help="Proof Desk base URL.")
    p_run.add_argument("--offline", action="store_true", help="Read local catalog only.")
    p_run.add_argument("--out-dir", default="", help="Staging directory for verified cut packages.")
    p_run.add_argument("--budget-file", default="", help="Override daily budget ledger JSON path.")
    p_run.add_argument("--review-file", default="", help="Load Red-Team JSON verdict from a local file.")
    p_run.add_argument("--reviewer-model", default="", help="Reviewer model label when using --review-file.")
    p_run.add_argument("--allow-same-model", action="store_true", help="Explicitly override heterogeneous reviewer guard.")
    p_run.add_argument("--min-value", type=int, default=None, help="Minimum value_score 1..5 per child (default 4).")
    p_run.add_argument("--min-verifiability", type=int, default=None, help="Minimum verifiability_score 1..5 per child (default 4).")
    p_run.add_argument("--min-hardness", type=int, default=None, help="Minimum hardness_score 1..5 per child (default 4).")
    p_run.add_argument("--max-child-chars", type=int, default=None, help="Max canonical printed chars per child (default 1200).")
    p_run.add_argument("--skip-trivial-probe", action="store_true", help="Skip Lean 4 one-line tactic triviality probe.")
    p_run.add_argument("--max-revisions", type=int, default=2, help="Max red-team revision rounds.")
    p_run.add_argument("--max-repairs", type=int, default=3, help="Max Lean compile/checker repair rounds.")
    p_run.add_argument("--checker-timeout", type=float, default=1200.0, help="Lean checker timeout in seconds.")

    p_ver = sub.add_parser("verify-pack", help="Deterministically re-verify a staged CutPackage with Lean 4.")
    p_ver.add_argument("pack_dir", help="Path to staged package directory.")
    p_ver.add_argument("--checker-timeout", type=float, default=1200.0)
    p_ver.add_argument("--allow-existing", action="store_true", help="Allow matching file already present in repo.")

    p_pub = sub.add_parser("publish", help="Dry-run or explicitly publish a staged CutPackage via tools/pbqp.sh.")
    p_pub.add_argument("pack_dir", help="Path to staged package directory.")
    p_pub.add_argument("--desk-url", default="", help="Proof Desk base URL.")
    p_pub.add_argument("--confirm", action="store_true", help="Execute live take/check/submit (dry-run if omitted).")
    p_pub.add_argument("--same-repo", action="store_true", help="Pass --same-repo to tools/pbqp.sh.")
    p_pub.add_argument("--unleased", action="store_true", help="Submit unleased (0 proof points).")
    p_pub.add_argument("--skip-recheck", action="store_true", help="Skip re-running Lean kernel check before publish.")
    p_pub.add_argument("--offline", action="store_true", help="Skip live Desk eligibility check (dry-run only).")
    p_pub.add_argument("--checker-timeout", type=float, default=1200.0)

    return p


def main(argv: list[str] | None = None) -> int:
    parser = build_parser()
    args = parser.parse_args(argv)
    if args.cmd == "inspect":
        return _cmd_inspect(args)
    if args.cmd == "run":
        return _cmd_run(args)
    if args.cmd == "verify-pack":
        return _cmd_verify_pack(args)
    if args.cmd == "publish":
        return _cmd_publish(args)
    parser.error(f"unknown command: {args.cmd}")
    return 2


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except Exception as exc:
        print(f"ERROR: {type(exc).__name__}: {exc}", file=sys.stderr)
        raise SystemExit(1)
