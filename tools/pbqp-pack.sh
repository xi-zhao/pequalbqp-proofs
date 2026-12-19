#!/usr/bin/env bash
# Wrapper for the PEqualBQP multi-model `--kind cut` decomposer and safe publisher.
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
export PATH="$HOME/.elan/bin:$PATH"
export PYTHONPATH="$ROOT${PYTHONPATH:+:$PYTHONPATH}"

exec python3 -m packer --repo-root "$ROOT" "$@"
