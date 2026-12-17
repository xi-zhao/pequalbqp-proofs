#!/usr/bin/env python3
"""Deterministic, pure-stdlib builder for standalone pbqp.pyz zipapp."""

from __future__ import annotations

import argparse
import hashlib
import io
import json
from pathlib import Path
import sys
import zipfile

ROOT = Path(__file__).resolve().parents[1]
CLI_SRC = ROOT / "cli" / "pbqp"
FIXED_ZIP_TIME = (2026, 1, 1, 0, 0, 0)
MAX_PYZ_BYTES = 300 * 1024

_ROOT_MAIN = b"""from pbqp.__main__ import main
import sys

if __name__ == "__main__":
    raise SystemExit(main())
"""


def _load_doctrine_keys() -> list[dict]:
    if str(ROOT) not in sys.path:
        sys.path.insert(0, str(ROOT))
    from desk.doctrine_keys import DOCTRINE_KEYS

    return [dict(entry) for entry in DOCTRINE_KEYS]


def build_pyz_bytes(
    *,
    cli_dir: Path = CLI_SRC,
    doctrine_keys: list[dict] | None = None,
    version_override: str | None = None,
) -> tuple[bytes, dict]:
    """Assemble deterministic pbqp.pyz bytes in memory without writing to disk."""
    if not cli_dir.is_dir():
        raise FileNotFoundError(f"Missing CLI source directory: {cli_dir}")

    keys = _load_doctrine_keys() if doctrine_keys is None else list(doctrine_keys)
    members: dict[str, bytes] = {}

    for path in sorted(cli_dir.rglob("*")):
        if not path.is_file() or "__pycache__" in path.parts or path.suffix in (".pyc", ".pyo"):
            continue
        rel = path.relative_to(cli_dir).as_posix()
        if rel == "_build.json":
            continue
        raw = path.read_bytes()
        if rel == "settings.json":
            settings = json.loads(raw.decode("utf-8"))
            settings["doctrine_keys"] = keys
            if version_override:
                settings["version"] = str(version_override)
            raw = (json.dumps(settings, indent=2, ensure_ascii=False) + "\n").encode("utf-8")
        members[f"pbqp/{rel}"] = raw

    settings_obj = json.loads(members["pbqp/settings.json"].decode("utf-8"))
    version = str(settings_obj.get("version", "2.0.0"))

    digest = hashlib.sha256()
    for arcname in sorted(members):
        digest.update(arcname.encode("utf-8"))
        digest.update(b"\x00")
        digest.update(members[arcname])
        digest.update(b"\x00")
    build_hash = digest.hexdigest()[:12]

    members["pbqp/_build.json"] = (
        json.dumps({"version": version, "build_hash": build_hash}, sort_keys=True) + "\n"
    ).encode("utf-8")
    members["__main__.py"] = _ROOT_MAIN

    buf = io.BytesIO()
    buf.write(b"#!/usr/bin/env python3\n")
    with zipfile.ZipFile(buf, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=9) as zf:
        for arcname in sorted(members):
            zi = zipfile.ZipInfo(filename=arcname, date_time=FIXED_ZIP_TIME)
            zi.compress_type = zipfile.ZIP_DEFLATED
            zi.create_system = 3
            zi.external_attr = 0o644 << 16
            zf.writestr(zi, members[arcname])

    pyz_bytes = buf.getvalue()
    if len(pyz_bytes) >= MAX_PYZ_BYTES:
        raise RuntimeError(f"pbqp.pyz size {len(pyz_bytes)} exceeds {MAX_PYZ_BYTES} bytes limit")

    sha256_hex = hashlib.sha256(pyz_bytes).hexdigest()
    meta = {
        "schema": "pbqp-cli-version/1",
        "version": version,
        "build_hash": build_hash,
        "sha256": sha256_hex,
        "bytes": len(pyz_bytes),
        "download_url": "/pbqp/pbqp.pyz",
    }
    return pyz_bytes, meta


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Build deterministic standalone pbqp.pyz zipapp.")
    parser.add_argument("--out", default=None, help="Output file path for pbqp.pyz")
    parser.add_argument("--print-sha256", action="store_true", help="Print SHA-256 and metadata JSON")
    args = parser.parse_args(argv)

    pyz_bytes, meta = build_pyz_bytes()
    if args.out:
        out_path = Path(args.out)
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_bytes(pyz_bytes)
        out_path.chmod(0o755)
    if args.print_sha256 or not args.out:
        print(json.dumps(meta, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
