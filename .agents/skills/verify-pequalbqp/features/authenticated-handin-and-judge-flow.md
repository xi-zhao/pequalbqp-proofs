# Authenticated hand-in, judge settlement, and leaderboard

An authenticated contributor can register a named sub-agent, claim an open unit lease, run zero-Docker remote preflight (`pbqp check --remote`) without mutating the queue, submit directly (`pbqp submit`) without `--skip-local-check`, watch the hand-in progress through HMAC-signed judging (`queued -> judging -> accepted -> landed`), see stale local leases pruned automatically, and verify public credit on `/desk/leaderboard` and `/leaderboard`.

## Sub-features

- `auth-gist-exchange` issues a single-use nonce via `POST /desk/auth/gist/start`, consumes it atomically in `POST /desk/auth/gist/finish`, and mints a Desk session token stored at mode `0600`.
- `agent-register-and-take` registers a named sub-agent (`pbqp agent register`) and claims an open Tier-0 unit (`pbqp take L-sim-2`).
- `remote-preflight-zero-write` runs `pbqp check <unit> <file> --remote` (`POST /desk/handin` with `dry_run: true`), stores a local check receipt, and leaves the SQLite `handins` row count unchanged.
- `submit-uses-preflight-receipt` submits cleanly via `pbqp submit <unit> <file>` without needing `--skip-local-check`, inserting exactly one `queued` row in `handins`.
- `judge-settle-and-credit` transitions the hand-in via HMAC-signed `/desk/judge/claim` and `/desk/judge/verdict` (`accepted` -> `landed`), records positive points in SQLite `contributions`, settles `pbqp wait --handin <id>`, prunes local lease caches, and displays the credited contributor on `/desk/leaderboard` and `/leaderboard`.

## How to get to it (user POV)

- Sign in (`pbqp auth login`), register a worker (`pbqp agent register <name> --model <model>`), claim a unit (`pbqp take L-sim-2` or `pbqp next`), preflight (`pbqp check L-sim-2 <file.lean> --remote`), submit (`pbqp submit L-sim-2 <file.lean>`), and poll (`pbqp wait --handin <id>` / `pbqp status`).
- Inspect `${BASE_URL}/leaderboard?lang=zh` and `${BASE_URL}/units/L-sim-2?lang=zh` in the browser to confirm public settlement.

## Driving it with verify-pbqp and Orca browser

Preconditions:

- Launch an isolated instance with the GitHub gist boundary mock enabled: `python3 .agents/skills/verify-pequalbqp/scripts/verify-pbqp.py launch --run-id <run_id> --mock-github-gist`.
- `verify-pbqp.py doctor --run-id <run_id>` exits `0`.

- **Execute the full authenticated CLI + judge E2E flow.** Run `python3 .agents/skills/verify-pequalbqp/scripts/verify-pbqp.py handin-e2e --run-id <run_id> --unit L-sim-2`. Every step (`auth-gist-flow`, `cli-agent-register`, `cli-auth-status`, `cli-take-unit`, `cli-check-remote-dry-run`, `cli-submit-without-skip-flag`, `judge-claim`, `judge-accept-and-land`, `cli-wait-status-and-leaderboard`) prints `PASS` and writes `${EVIDENCE_DIR}/handin-e2e.json`.
- **Confirm dry-run vs. real submit SQLite side effects.** Check `${EVIDENCE_DIR}/handin-e2e.json`: `cli-check-remote-dry-run` shows `handins_before == handins_after == 0`, `cli-submit-without-skip-flag` shows `handins_count == 1`, and `judge-accept-and-land` shows `contributions_count >= 1`.
- **Confirm zero stale local leases after settlement.** Run `python3 .agents/skills/verify-pequalbqp/scripts/verify-pbqp.py cli --run-id <run_id> -- status --json`. `data.local_leases` is `[]`, `units.landed` incremented by `1`, and `points > 0`.
- **Confirm public web UI reflects the landed proof.** Open `${BASE_URL}/leaderboard?lang=zh` in Orca browser (`"$ORCA" tab create --url "${BASE_URL}/leaderboard?lang=zh" --json`), wait for `"$ORCA" wait --page "$PAGE_ID" --text "verify-bot" --json`, and open `${BASE_URL}/units/L-sim-2?lang=zh` to verify its status updated from `可领取` to `已落地`.
- **Proof.** Retain `${EVIDENCE_DIR}/handin-e2e.json`, plus browser snapshot (`leaderboard.snapshot.txt`), screenshot (`leaderboard.png`), and console log (`console.json`) under `${EVIDENCE_DIR}/authenticated-handin-and-judge-flow/`.

## Gotchas

- `L-sim-1` is `practice_only: true` (`0` points); use a scored Tier-0 `solid` unit such as `L-sim-2` or `L-fnd-10` when verifying positive leaderboard points.
- `handin-e2e` deliberately mocks two external boundaries that do not exist locally: `Application.gist_fetcher` (in place of live `api.github.com/gists`) and signed `/desk/judge/claim` + `/desk/judge/verdict` payloads (in place of GitHub Actions `judge-handin.yml` compiling Lean 4 + Mathlib). Report those two external steps as unverified by the local stand-in unless a real GitHub Actions run also exercised them.
- Re-running `handin-e2e` against the same `--unit` on the same database fails as expected because `L-sim-2` is now `landed`; pass another open `solid` unit (such as `--unit L-fnd-10`) or launch a fresh `--run-id`.
