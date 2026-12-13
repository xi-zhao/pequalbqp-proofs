"""Safe explicit operator publisher for staged CutPackage bundles (dry-run by default)."""

from __future__ import annotations

from dataclasses import dataclass
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
from typing import Any

from .catalog import get_unit_candidate
from .models import CutPackage, PackState, transition_state
from .pipeline import verify_staged_pack


@dataclass(frozen=True)
class PublishOutcome:
    mode: str  # "dry_run" | "published"
    parent_id: str
    rel_path: str
    file_sha256: str
    desk_url: str
    commands: tuple[list[str], ...]
    message: str


def _pbqp_cmd(repo_root: Path, *args: str) -> list[str]:
    return [str(Path(repo_root) / "tools" / "pbqp.sh"), *args]


def publish_staged_pack(
    repo_root: Path,
    pack_dir: Path,
    *,
    desk_url: str,
    confirm: bool = False,
    same_repo: bool = False,
    unleased: bool = False,
    skip_recheck: bool = False,
    checker_timeout_s: float = 1200.0,
    board: dict[str, Any] | None = None,
    offline: bool = False,
    run_cmd=subprocess.run,
) -> PublishOutcome:
    """Publish a STAGED CutPackage to the Proof Desk via `tools/pbqp.sh`.

    Without `confirm=True`, performs all preflight validations (hash integrity, optional
    kernel re-check, Desk slot availability) and returns a dry-run plan without mutating
    git, `.pbqp-state`, or the remote Desk.
    """
    repo = Path(repo_root).resolve()
    pack_dir = Path(pack_dir).resolve()
    meta_path = pack_dir / "package.json"
    if not meta_path.is_file():
        raise FileNotFoundError(f"missing package.json in {pack_dir}")
    pkg = CutPackage.from_dict(json.loads(meta_path.read_text(encoding="utf-8")))
    if pkg.state != PackState.STAGED:
        raise ValueError(f"refusing to publish pack in state {pkg.state.value}; expected STAGED")
    if not pkg.kernel.accepted:
        raise ValueError("refusing to publish pack whose kernel verdict is not accepted")
    if pkg.red_team.decision != "APPROVE":
        raise ValueError(f"refusing to publish pack with red-team decision {pkg.red_team.decision}")

    lean_src = pack_dir / Path(pkg.rel_path).name
    if not lean_src.is_file():
        raise FileNotFoundError(f"missing staged Lean file {lean_src}")
    actual_sha = hashlib.sha256(lean_src.read_bytes()).hexdigest()
    if actual_sha != pkg.file_sha256:
        raise ValueError(f"staged Lean bytes SHA-256 mismatch ({actual_sha} != {pkg.file_sha256})")

    # Verify live Desk eligibility (unless caller explicitly runs offline dry-run).
    unit = get_unit_candidate(
        repo,
        pkg.parent_id,
        desk_url=None if offline else desk_url,
        board=board,
        offline=offline,
    )
    if unit.status == "landed":
        raise RuntimeError(f"parent unit {pkg.parent_id} is already landed on the Desk")
    if unit.slots_remaining <= 0:
        raise RuntimeError(f"parent unit {pkg.parent_id} has no cut slots remaining ({unit.existing_cuts}/3)")

    if not skip_recheck:
        verify_staged_pack(repo, pack_dir, checker_timeout_s=checker_timeout_s)

    take_args = ["take", pkg.parent_id, "--reduce"]
    if same_repo:
        take_args.append("--same-repo")
    check_args = ["check", pkg.parent_id, "--reduce"]
    submit_args = ["submit", pkg.parent_id, "--reduce", "--send"]
    if same_repo:
        submit_args.append("--same-repo")
    if unleased:
        submit_args.append("--unleased")

    commands: tuple[list[str], ...] = (
        ([] if unleased else [_pbqp_cmd(repo, *take_args)])
        + [_pbqp_cmd(repo, *check_args), _pbqp_cmd(repo, *submit_args)]
    )

    if not confirm:
        return PublishOutcome(
            mode="dry_run",
            parent_id=pkg.parent_id,
            rel_path=pkg.rel_path,
            file_sha256=pkg.file_sha256,
            desk_url=desk_url,
            commands=tuple(commands),
            message=(
                f"Dry run verified for {pkg.parent_id} ({pkg.rel_path}, {len(pkg.kernel.children)} children). "
                "Re-run with --confirm to lease, check, and open the PR."
            ),
        )

    env = dict(os.environ)
    env["PBQP_DESK_URL"] = desk_url
    elan_bin = str(Path.home() / ".elan" / "bin")
    if elan_bin not in env.get("PATH", "").split(os.pathsep):
        env["PATH"] = elan_bin + os.pathsep + env.get("PATH", "")

    dest = repo / pkg.rel_path
    if os.path.lexists(dest):
        raise FileExistsError(f"target file {dest} already exists in repo")

    if not unleased:
        run_cmd(_pbqp_cmd(repo, *take_args), cwd=str(repo), env=env, check=True)
    else:
        run_cmd(_pbqp_cmd(repo, "take", pkg.parent_id, "--reduce"), cwd=str(repo), env={k: v for k, v in env.items() if k != "PBQP_DESK_URL"}, check=True)

    # Copy exact verified bytes into the selected reduction file (taking care to match .pbqp-state meta).
    meta_file = repo / ".pbqp-state" / f"{pkg.parent_id}.json"
    selected_dest = dest
    if meta_file.is_file():
        saved = json.loads(meta_file.read_text(encoding="utf-8"))
        saved_rel = saved.get("file")
        if isinstance(saved_rel, str) and saved_rel != pkg.rel_path:
            raise RuntimeError(
                f"Desk `take --reduce` selected {saved_rel}, which differs from staged module {pkg.rel_path}. "
                "Re-stage for the allocated slot before publishing."
            )
    shutil.copyfile(lean_src, selected_dest)

    run_cmd(_pbqp_cmd(repo, *check_args), cwd=str(repo), env=env, check=True)
    run_cmd(_pbqp_cmd(repo, *submit_args), cwd=str(repo), env=env, check=True)

    next_state = transition_state(pkg.state, PackState.PUBLISHED)
    updated = pkg.to_dict()
    updated["state"] = next_state.value
    meta_path.write_text(json.dumps(updated, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")

    return PublishOutcome(
        mode="published",
        parent_id=pkg.parent_id,
        rel_path=pkg.rel_path,
        file_sha256=pkg.file_sha256,
        desk_url=desk_url,
        commands=tuple(commands),
        message=f"Published {pkg.parent_id} ({pkg.rel_path}) to {desk_url}.",
    )
