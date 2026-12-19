#!/usr/bin/env bash
# Local Codex CLI (`codex exec`) provider bridge for PEqualBQP fleet/packer.
# Reads the prompt from stdin and emits only the final assistant response on stdout.
set -euo pipefail

CODEX_BIN="${CODEX_BIN:-$(command -v codex || true)}"
if [ -z "$CODEX_BIN" ] && [ -x "${HOME}/.local/bin/codex" ]; then
  CODEX_BIN="${HOME}/.local/bin/codex"
fi
if [ -z "$CODEX_BIN" ]; then
  echo "ERROR: codex binary not found on PATH or ~/.local/bin/codex" >&2
  exit 127
fi

PROMPT_FILE="$(mktemp)"
OUT_FILE="$(mktemp)"
trap 'rm -f "$PROMPT_FILE" "$OUT_FILE"' EXIT

cat >"$PROMPT_FILE"
if [ ! -s "$PROMPT_FILE" ]; then
  exit 0
fi

ARGS=(
  exec
  --skip-git-repo-check
  --sandbox read-only
  --ephemeral
  --color never
  --disable responses_websockets
  -o "$OUT_FILE"
)

if [ -n "${CODEX_MODEL:-}" ]; then
  ARGS+=(-m "${CODEX_MODEL}")
fi
if [ -n "${CODEX_REASONING_EFFORT:-}" ]; then
  ARGS+=(-c "model_reasoning_effort=\"${CODEX_REASONING_EFFORT}\"")
fi

"$CODEX_BIN" "${ARGS[@]}" - <"$PROMPT_FILE" >/dev/null
cat "$OUT_FILE"
