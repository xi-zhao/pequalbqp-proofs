"""Self-upgrade (SHA-256 verified) and atomic rollback verbs for pbqp.pyz."""

from __future__ import annotations

import hashlib
import io
import os
from pathlib import Path
import re
import tempfile
import zipfile

from ..core import DeskClient, Refusal, build_info, file_lock, load_settings

_HEX_64 = re.compile(r"[0-9a-f]{64}")


def resolve_pyz_target() -> Path:
    """Resolve the active pbqp.pyz archive path on disk."""
    override = os.environ.get("PBQP_PYZ_PATH", "").strip()
    if override:
        return Path(override).expanduser()
    here = Path(__file__).resolve()
    for p in here.parents:
        if p.name.endswith(".pyz") and p.is_file():
            return p
    prefix = os.environ.get("PBQP_PREFIX", "").strip()
    base = Path(prefix).expanduser() if prefix else (Path.home() / ".local")
    return base / "share" / "pbqp" / "pbqp.pyz"


def _atomic_write(dest: Path, raw: bytes, *, mode: int = 0o755) -> None:
    dest.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(dir=dest.parent, delete=False) as f:
        tmp = Path(f.name)
        try:
            os.fchmod(f.fileno(), mode)
            f.write(raw)
            f.flush()
            os.replace(tmp, dest)
        finally:
            tmp.unlink(missing_ok=True)


def run_upgrade(args, client: DeskClient) -> tuple[str, dict, str]:
    info = build_info()
    current_ver = str(info.get("version", "2.0.0"))
    manifest = client.request_json("/pbqp/version.json", auth=False)
    if manifest.get("schema") != "pbqp-cli-version/1":
        raise Refusal("bad-request", fact=f"Unexpected version manifest schema: {manifest.get('schema')!r}.")
    expected_sha = manifest.get("sha256")
    if not isinstance(expected_sha, str) or not _HEX_64.fullmatch(expected_sha):
        raise Refusal("bad-request", fact="Version manifest is missing a valid 64-hex sha256.")

    latest_ver = str(manifest.get("version", ""))
    target = resolve_pyz_target()
    current_sha = hashlib.sha256(target.read_bytes()).hexdigest() if target.is_file() else None

    if not args.install:
        data = {
            "installed": False,
            "current_version": current_ver,
            "current_sha256": current_sha,
            "latest_version": latest_ver,
            "latest_sha256": expected_sha,
            "bytes": manifest.get("bytes"),
            "update_available": (current_sha != expected_sha) or (latest_ver != current_ver),
            "target": str(target),
        }
        human = (
            f"pbqp {current_ver} (sha256={(current_sha or 'none')[:12]}) · "
            f"latest {latest_ver} (sha256={expected_sha[:12]}) · "
            f"update_available={data['update_available']}\n"
            f"  install: pbqp upgrade --install"
        )
        return "upgrade", data, human

    dl = str(manifest.get("download_url") or "/pbqp/pbqp.pyz")
    if not dl.startswith("/"):
        if not dl.startswith(client.origin + "/"):
            raise Refusal(
                "network-error",
                fact=f"Refusing download_url outside configured origin {client.origin}: {dl}",
            )
        dl = dl[len(client.origin):]

    max_bytes = int(load_settings().get("max_pyz_bytes", 8 * 1024 * 1024))
    status, _, pyz_bytes = client.request_raw(dl, auth=False, accept="application/octet-stream", max_bytes=max_bytes)
    if not (200 <= status < 300):
        raise Refusal("network-error", fact=f"Failed to download {dl} (HTTP {status}).")

    got_sha = hashlib.sha256(pyz_bytes).hexdigest()
    if got_sha != expected_sha:
        raise Refusal(
            "sha256-mismatch",
            fact=f"Downloaded pbqp.pyz sha256 {got_sha} != expected {expected_sha}; nothing was modified.",
        )

    if not zipfile.is_zipfile(io.BytesIO(pyz_bytes)):
        raise Refusal("sha256-mismatch", fact="Downloaded payload is not a valid Python zipapp archive.")

    target.parent.mkdir(parents=True, exist_ok=True)
    prev_path = target.with_name(target.name + ".prev")
    backed_up = False

    # Write staged new file first, back up previous archive atomically, then atomically replace target.
    with file_lock(target):
        with tempfile.NamedTemporaryFile(dir=target.parent, prefix=".pbqp-new-", delete=False) as f:
            new_tmp = Path(f.name)
            try:
                os.fchmod(f.fileno(), 0o755)
                f.write(pyz_bytes)
                f.flush()
                if target.is_file():
                    _atomic_write(prev_path, target.read_bytes(), mode=0o755)
                    backed_up = True
                os.replace(new_tmp, target)
            finally:
                new_tmp.unlink(missing_ok=True)

    data = {
        "installed": True,
        "version": latest_ver,
        "sha256": got_sha,
        "bytes": len(pyz_bytes),
        "path": str(target),
        "backup": str(prev_path) if backed_up else None,
    }
    return (
        "upgrade",
        data,
        f"Upgraded pbqp to {latest_ver} at {target} (sha256={got_sha[:12]}).",
    )


def run_rollback(args, client: DeskClient) -> tuple[str, dict, str]:
    target = resolve_pyz_target()
    prev_path = target.with_name(target.name + ".prev")
    with file_lock(target):
        if not prev_path.is_file():
            raise Refusal("rollback-unavailable", fact=f"No backup found at {prev_path}.")

        prev_bytes = prev_path.read_bytes()
        cur_bytes = target.read_bytes() if target.is_file() else None
        restored_sha = hashlib.sha256(prev_bytes).hexdigest()

        with tempfile.NamedTemporaryFile(dir=target.parent, prefix=".pbqp-rb-", delete=False) as f:
            rb_tmp = Path(f.name)
            try:
                os.fchmod(f.fileno(), 0o755)
                f.write(prev_bytes)
                f.flush()
                if cur_bytes is not None:
                    _atomic_write(prev_path, cur_bytes, mode=0o755)
                os.replace(rb_tmp, target)
            finally:
                rb_tmp.unlink(missing_ok=True)

    data = {
        "rolled_back": True,
        "sha256": restored_sha,
        "bytes": len(prev_bytes),
        "path": str(target),
        "previous_saved_at": str(prev_path),
    }
    return (
        "rollback",
        data,
        f"Rolled back {target} (sha256={restored_sha[:12]}).",
    )
