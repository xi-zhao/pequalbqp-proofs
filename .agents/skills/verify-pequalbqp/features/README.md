# PEqualBQP verification map

This directory is the maintained source for verifying the user-facing behavior of PEqualBQP (`xi-zhao/pequalbqp-proofs`). Read this index before driving the Desk or CLI, then follow the matching feature file as the recipe.

## Baseline preconditions

- Launch an isolated Proof Desk instance with `python3 .agents/skills/verify-pequalbqp/scripts/verify-pbqp.py launch --run-id <run_id>` (add `--mock-github-gist` only when verifying the authenticated hand-in workflow).
- Record `BASE_URL`, `PYZ_PATH`, `PYZ_SHA256`, and `EVIDENCE_DIR` from the JSON printed by `launch`.
- Run `python3 .agents/skills/verify-pequalbqp/scripts/verify-pbqp.py doctor --run-id <run_id>` and require exit code `0` (`pid-alive`, `port-owner`, `disposable-db`, `git-head`, `desk-head`, `ui-shell`, `pyz-integrity`).
- Confirm the empty-initialized disposable SQLite ledger reports at least 61 catalog units (`units/season-1.json`) and committed landed proofs from `HEAD`.
- Open browser journeys at `${BASE_URL}/?lang=zh` (or `?lang=en`) so label assertions do not depend on `Accept-Language` or prior cookies.
- Never drive an instance that was not started by this verification run, and never point verification CLI commands at `~/.config/pbqp`.

## Driving conventions

- Start every recipe from the baseline state unless its preconditions state otherwise.
- Prefer ARIA roles, `aria-label`, `aria-current`, `aria-pressed`, `hreflang`, and explicit element IDs over visual coordinates.
- Treat every command and quoted name as literal. Resolve `ORCA="${ORCA_CLI_COMMAND:-orca}"` before running browser commands.
- Wait for visible state changes with `"$ORCA" wait --page "$PAGE_ID" --text ...` or `--selector ...`, never fixed sleeps.
- Drive the standalone CLI through `verify-pbqp.py cli --run-id <run_id> -- ...` so `PBQP_CONFIG_DIR`, `PBQP_DESK_URL`, `HOME`, and `PBQP_CONTAINER_RUNTIME=none` remain isolated.
- Pass `--noproxy 127.0.0.1` when calling loopback endpoints directly with `curl`.
- Tear down the instance and close run-created browser tabs in cleanup. Never delete proof artifacts inside `EVIDENCE_DIR`.

## Proof and skip reporting

- Capture both the action and the resulting state, not only a final screen.
- UI proof includes a full text/ARIA snapshot, a PNG screenshot with PEqualBQP Desk identity visible, and a console log capture with zero uncaught errors.
- CLI proof includes the command, stdout, stderr, exit code, and relevant isolated state under `PBQP_CONFIG_DIR`.
- Mutation and dry-run proof includes a read-only second view or SQLite row-count check proving side effects occurred (or did not occur for dry-run paths).
- Record the feature ID and entry point used alongside every artifact.
- Report an unreachable path with the attempted command and the unmet precondition.
- Do not mark a skipped entry point as verified through another path.

## Feature entry contract

Each feature file starts with an H1 title and one paragraph describing the user-visible behavior. It then uses exactly four H2 sections in this order.

1. `Sub-features` lists short IDs with one line for each behavior.
2. `How to get to it (user POV)` lists every user entry point.
3. `Driving it with <harness>` starts with `Preconditions:` and uses labeled bullets pairing each user action with an exact command and observable result.
4. `Gotchas` lists traps that can waste or invalidate a verification run.

Keep implementation details out of the map. Name only user paths, stable handles, required state, commands, and observable proof.

## Features

- [Desk navigation, locale, and DAG views](./desk-navigation-and-locale.md) covers the 7-item top navigation bar, ZH/EN switching with `pbqp_lang` cookie persistence, blueprint grid toggle, overview SVG attack DAG, `/map` zoom controls, and `/status`.
- [Desk task filtering and unit detail](./desk-filter-and-unit-detail.md) covers `/desk` track pills, multi-axis dropdown and keyword filtering, empty states, copy-take buttons, and inspecting open vs. landed `/units/<id>` pages.
- [Standalone CLI distribution and signed doctrine](./cli-distribution-and-doctrine.md) covers `/pbqp/version.json`, SHA-256 verified `/pbqp/pbqp.pyz`, `/pbqp/install.sh`, `/join.txt`, `/swarm.txt`, offline RFC 8032 Ed25519 `pbqp doctrine`, read-only CLI verbs, and secret-scrubbing `pbqp papercut --dry-run`.
- [Zero-Docker CLI setup and instant static guard](./cli-zero-docker-static-guard.md) covers `pbqp setup` in `remote-only` mode with no Docker runtime, instant local static refusal of `sorry`/`admit`/`axiom`/forbidden tokens/missing theorem declarations, and fail-closed unauthenticated refusals.
- [Authenticated hand-in, judge settlement, and leaderboard](./authenticated-handin-and-judge-flow.md) covers boundary-mocked gist sign-in, sub-agent registration, `pbqp take`, zero-write `pbqp check --remote`, `pbqp submit` without `--skip-local-check`, HMAC-signed judge claim/verdict settlement, `pbqp wait` stale-lease pruning, and `/leaderboard` credit parity.
