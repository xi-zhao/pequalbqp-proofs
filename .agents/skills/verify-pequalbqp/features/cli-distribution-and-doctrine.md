# Standalone CLI distribution and signed doctrine

The Proof Desk distributes the standalone `pbqp.pyz` zipapp with a SHA-256 manifest, installer script, concise single-agent and swarm onboarding texts, and Ed25519-signed doctrine that the CLI verifies completely offline before caching locally.

## Sub-features

- `dist-manifest-and-pyz` serves `/pbqp/version.json`, `/pbqp/pbqp.pyz`, and `/pbqp/install.sh` with matching SHA-256 digest and byte length.
- `dist-onboarding-texts` serves `/join.txt` and `/swarm.txt` reflecting zero-Docker cloud-ready defaults (or honest pause notices when `PBQP_OPEN_INTAKE=0`).
- `cli-doctrine-ed25519` downloads `/desk/doctrine.json`, verifies its RFC 8032 Ed25519 signature, hash, five-file manifest, and monotonic sequence number offline, and caches the verified state in `PBQP_CONFIG_DIR`.
- `cli-readonly-verbs` exercises `version`, `head`, `board`, `show <unit>`, `status`, `leaderboard`, and `handins` cleanly against the local Desk.
- `cli-papercut-scrub` scrubs GitHub tokens and local home paths in `pbqp papercut ... --dry-run` without mutating the Desk database.

## How to get to it (user POV)

- Fetch `${BASE_URL}/join.txt`, `${BASE_URL}/swarm.txt`, `${BASE_URL}/pbqp/version.json`, `${BASE_URL}/pbqp/install.sh`, and `${BASE_URL}/pbqp/pbqp.pyz`.
- Run `pbqp --version`, `pbqp doctrine`, `pbqp board`, `pbqp show L-sim-2`, `pbqp status`, `pbqp leaderboard`, and `pbqp papercut <verb> "<summary>" --dry-run` in a terminal.

## Driving it with verify-pbqp and curl

Preconditions:

- Isolated PEqualBQP Desk is healthy at `${BASE_URL}` and `verify-pbqp.py doctor --run-id <run_id>` exits `0`.
- `PBQP_CONFIG_DIR` inside `/tmp/pbqp-verify-<run_id>/pbqp-config` starts empty.

- **Run full automated public API & CLI smoke check.** Execute `python3 .agents/skills/verify-pequalbqp/scripts/verify-pbqp.py public-check --run-id <run_id>`. Every `http:*`, `cli:*`, and `db:no-mutation-from-readonly-and-dry-run` check prints `PASS` and saves `${EVIDENCE_DIR}/public-check.json`.
- **Inspect onboarding text directly.** Run `curl --noproxy 127.0.0.1 -fsS "${BASE_URL}/join.txt" | head -n 12`. Confirm the output states `zero Docker`, references `pbqp setup`, and matches the live `pbqp.pyz` kilobyte size.
- **Verify offline Ed25519 doctrine verification and local cache side effect.** Run `python3 .agents/skills/verify-pequalbqp/scripts/verify-pbqp.py cli --run-id <run_id> -- doctrine --json`. Exit code is `0`, `data.seq >= 1`, and a cached JSON file now exists under `/tmp/pbqp-verify-<run_id>/pbqp-config/doctrine/`. Running `doctrine --json` a second time confirms cached status (`cached: true` / monotonic check passes without re-printing all files unless `--all` is passed).
- **Verify deterministic zipapp reproducibility (optional source check).** Run `python3 tools/build_pbqp_pyz.py --out /tmp/pbqp-repro-check.pyz` and confirm its `shasum -a 256` equals `PYZ_SHA256` from `launch`, then delete `/tmp/pbqp-repro-check.pyz`.
- **Verify paused-intake honesty (optional separate run).** Launch a second run with `--paused-intake`, fetch `/join.txt` and `/swarm.txt`, and confirm both display `PAUSED (PBQP_OPEN_INTAKE=0)` while `GET /desk/next` returns HTTP `503`.
- **Proof.** Retain `${EVIDENCE_DIR}/public-check.json` and save CLI command transcripts (`doctrine.json`, `board.json`) under `${EVIDENCE_DIR}/cli-distribution-and-doctrine/`.

## Gotchas

- Never run bare `pbqp` on your machine during verification — it targets `https://desk.onemorebench.com` and writes to `~/.config/pbqp`. Always invoke via `verify-pbqp.py cli --run-id <run_id> -- ...`.
- `pbqp` refuses non-loopback `http://` origins and never follows HTTP redirects; always use `http://127.0.0.1:<port>` locally.
- Always pass `--noproxy 127.0.0.1` to `curl` on hosts with an active HTTP proxy.
