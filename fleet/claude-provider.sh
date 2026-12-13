#!/usr/bin/env bash
# Local Claude Code CLI (`claude -p`) provider bridge for PEqualBQP fleet/packer.
# Reads the prompt from stdin and emits plain text on stdout (zero embedded secrets).
set -euo pipefail

CLAUDE_BIN="${CLAUDE_BIN:-$(command -v claude || true)}"
if [ -z "$CLAUDE_BIN" ] && [ -x "${HOME}/.local/bin/claude" ]; then
  CLAUDE_BIN="${HOME}/.local/bin/claude"
fi
if [ -z "$CLAUDE_BIN" ]; then
  echo "ERROR: claude binary not found on PATH or ~/.local/bin/claude" >&2
  exit 127
fi

PROMPT_FILE="$(mktemp)"
trap 'rm -f "$PROMPT_FILE"' EXIT

cat >"$PROMPT_FILE"
if [ ! -s "$PROMPT_FILE" ]; then
  exit 0
fi

ARGS=(
  -p
  --output-format text
)
if [ -n "${CLAUDE_MODEL:-}" ]; then
  ARGS+=(--model "${CLAUDE_MODEL}")
fi
if [ -n "${CLAUDE_EFFORT:-}" ]; then
  ARGS+=(--effort "${CLAUDE_EFFORT}")
fi

exec "$CLAUDE_BIN" "${ARGS[@]}" <"$PROMPT_FILE"
