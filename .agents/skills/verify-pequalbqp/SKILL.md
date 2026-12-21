---
name: verify-pequalbqp
description: "Launch an isolated local PEqualBQP Proof Desk (threaded WSGI + empty disposable SQLite + downloaded pbqp.pyz + isolated PBQP_CONFIG_DIR), verify it with doctor checks, drive the real bilingual web UI via Orca built-in browser, zero-Docker pbqp CLI, and HTTP/judge APIs, capture proof artifacts, and tear down cleanly without deleting evidence. Use whenever verifying desk/, cli/pbqp/, onboarding guides, hand-in queue, or UI changes in xi-zhao/pequalbqp-proofs."
---

# Verify PEqualBQP

PEqualBQP (`xi-zhao/pequalbqp-proofs`) has three user-facing surfaces served from one isolated local Desk stack:

1. **Proof Desk Web UI (`desk/`)**: server-rendered bilingual (`zh` / `en`) research console (`/`, `/live`, `/desk`, `/programs`, `/leaderboard`, `/models`, `/how`, `/units/<id>`, `/map`, `/search`, `/graveyard`, `/reproduce`, `/status`) with zero-dependency client interactivity (`desk/pages.js`).
2. **Standalone Zero-Docker CLI (`cli/pbqp/` distributed as `/pbqp/pbqp.pyz`)**: stdlib Python 3.9+ zipapp built in-memory by `desk/cli_dist.py` that verifies signed doctrine offline (RFC 8032 Ed25519), runs in `remote-only` mode without Docker, enforces an instant local static guard, and drives the direct hand-in queue.
3. **Proof Desk HTTP & Judge Protocol API (`desk/server.py`, `desk/public.py`, `desk/handins.py`)**: public discovery feeds (`/desk/head`, `/desk/stats`, `/desk/units`, `/desk/leaderboard`, `/desk/models`, `/desk/handins`, `/desk/doctrine.json`, `/join.txt`, `/swarm.txt`, `/feed.atom`, `/pbqp/version.json`, `/pbqp/install.sh`) plus authenticated contributor and HMAC-signed judge endpoints (`/desk/auth/gist/*`, `/desk/next`, `/desk/handin`, `/desk/judge/claim`, `/desk/judge/verdict`).

Every verification run creates its own isolated loopback port, disposable SQLite database, ephemeral signing secrets, downloaded `pbqp.pyz`, and private `PBQP_CONFIG_DIR` under `/tmp/pbqp-verify-<run_id>/` (mode `0700`). Concurrent runs work side by side and never touch `~/.config/pbqp` or any production ledger.

Read [`features/README.md`](./features/README.md) before driving a feature.

## Launch

Start an isolated instance from the repository root with the bundled stdlib-only helper:

```bash
python3 .agents/skills/verify-pequalbqp/scripts/verify-pbqp.py launch --run-id verify-01
```

What `launch` does:

1. Creates `/tmp/pbqp-verify-verify-01/` (mode `0700`) with a disposable empty SQLite path (`season-1.sqlite`), an isolated CLI config dir (`pbqp-config/`), and three distinct random 64-hex ephemeral keys (`receipt_key`, `judge_key`, `fleet_key`) stored in `secrets.json` (mode `0600`, never printed to stdout).
2. Starts a threaded WSGI server wrapping `desk.server.configured()` on a free `127.0.0.1:<port>` (auto-resolving a Python `>= 3.10` interpreter for `desk/` even when the helper is invoked with macOS system Python 3.9). `Ledger.__init__` initializes the schema from the empty DB, loads the committed Season 1 catalog (`units/season-1.json`, `>= 61` base units) and committed landed proofs (`git ls-tree HEAD -- lean/PEqualBQP/Outside/`), and seeds fairness metadata.
3. Waits until all four usability gates pass: `GET /desk/stats` returns `200` (`schema == "pbqp-stats/1"`, `season == 1`), `GET /desk/head` returns `200` (`units_total >= 61`), `GET /?lang=zh` returns `200 text/html` containing `PEqualBQP`, and `GET /pbqp/pbqp.pyz` downloads cleanly with SHA-256 and byte length matching `GET /pbqp/version.json`.
4. Writes the downloaded zipapp to `/tmp/pbqp-verify-verify-01/pbqp.pyz` and prints a JSON state summary containing `run_id`, `pid`, `port`, `base_url`, `db_path`, `config_dir`, `pyz_path`, `pyz_sha256`, `log_path`, `evidence_dir` (default `/tmp/pbqp-verify-evidence/<run_id>`), and `git_head`.

Optional flags:

- `--mock-github-gist`: attaches a local mock ONLY to `Application.gist_fetcher` (the external `api.github.com/gists/<id>` network boundary) so you can run authenticated `POST /desk/auth/gist/start` -> `finish` and full `handin-e2e` flows without calling GitHub. Default launch uses zero mocks.
- `--paused-intake`: launches with `PBQP_OPEN_INTAKE=0` so you can verify `/join.txt` pause notices and HTTP `503` on `/desk/next`.
- `--port <n>` / `--evidence-dir <path>`: pin a specific loopback port or proof output directory.

Teardown is in **Cleanup** below. Always run cleanup even after a failed pass.

## Doctor

Run this read-only check before driving any feature and whenever behavior looks unexpected:

```bash
python3 .agents/skills/verify-pequalbqp/scripts/verify-pbqp.py doctor --run-id verify-01
```

`doctor` exits `0` only when all seven checks pass:

- `pid-alive`: the recorded server PID is running.
- `port-owner`: `lsof` confirms the recorded PID owns the listening loopback port.
- `disposable-db`: the SQLite ledger exists inside `/tmp/pbqp-verify-<run_id>/`.
- `git-head`: the repository `HEAD` matches the commit that launched the instance.
- `desk-head`: `GET /desk/head` returns `200`, `schema == "pbqp-head/1"`, `units_total >= 61`, and `join_open` matches the launch setting.
- `ui-shell`: `GET /?lang=zh` returns `200 text/html` containing `PEqualBQP`.
- `pyz-integrity`: the local downloaded `pbqp.pyz` SHA-256 matches live `GET /pbqp/version.json`.

Never drive an instance that failed `doctor` or was not started by this verification run.

## Drive

### Web UI (Orca built-in browser)

Resolve the Orca CLI once (use `$ORCA_CLI_COMMAND` when set, otherwise `orca`):

```bash
ORCA="${ORCA_CLI_COMMAND:-orca}"
```

Open an isolated browser tab against the launched `BASE_URL` with an explicit `?lang=zh` or `?lang=en` query parameter (which also sets the `pbqp_lang` cookie):

```bash
"$ORCA" tab create --url "${BASE_URL}/?lang=zh" --json
```

Record `result.browserPageId` as `PAGE_ID`. Drive the Desk with stable accessible handles and IDs rather than pixel coordinates:

- Inspect interactive controls and refs: `"$ORCA" snapshot --page "$PAGE_ID" --interactive`
- Read full rendered page text and roles: `"$ORCA" snapshot --page "$PAGE_ID"`
- Wait for visible state transitions (never fixed sleeps): `"$ORCA" wait --page "$PAGE_ID" --text "<expected>" --json` or `--selector "<css>"`
- Click by ref or selector: `"$ORCA" click --page "$PAGE_ID" --element @eN --json` or `--selector 'nav[aria-label="主要导航"] a[href="/desk"]'`
- Fill inputs or selects: `"$ORCA" fill --page "$PAGE_ID" --selector '#f-query' --value "L-sim-2" --json`
- Check browser console errors after every journey: `"$ORCA" console --page "$PAGE_ID" --limit 50 --json`

Key stable UI handles in `desk/pages.py`, `desk/site_views.py`, and `desk/pages.js`:

- Top navigation (`nav[aria-label="主要导航"]` in `zh`, `nav[aria-label="Primary navigation"]` in `en`): `/` (`总览` / `Overview`), `/live` (`实况` / `Live`), `/desk` (`任务台` / `Desk`), `/programs` (`战线` / `Programs`), `/leaderboard` (`榜单` / `Board`), `/models` (`模型` / `Models`), `/how` (`机制` / `How`), active link has `aria-current="page"`.
- Masthead utilities: blueprint grid toggle `button#pbqp-grid-toggle` (`aria-pressed="true"|"false"`) and language link `a[hreflang="en"]` / `a[hreflang="zh"]`.
- Overview single onboarding card: prompt `#pbqp-agent-prompt` and primary copy button `button#pbqp-copy-prompt`.
- Overview & `/map` attack DAG: orthogonal SVG links `a.dag-node[href="/units/<id>"]`, and zoom controls on `/map` (`button[data-dag-zoom="in|out|reset"]`).
- `/desk` instant client-side filter bar: `.program-pills a`, `select#f-program`, `select#f-status`, `select#f-level`, `select#f-kind`, `input#f-query`, live counter `#f-count`, table `#pbqp-desk-table`, empty row `#pbqp-desk-empty`, and copy buttons `button.copy-btn[data-copy="pbqp take <id>"]`.
- `/search` instant filter table: `input#g-search`, live counter `#g-count`, rows `tr[data-search-row]`.

### Standalone `pbqp.pyz` CLI (Zero-Docker isolated mode)

Run the downloaded zipapp through the helper so `PBQP_CONFIG_DIR`, `PBQP_DESK_URL`, `HOME`, and `PBQP_CONTAINER_RUNTIME=none` stay strictly isolated from the developer's `~/.config/pbqp`:

```bash
python3 .agents/skills/verify-pequalbqp/scripts/verify-pbqp.py cli --run-id verify-01 -- version --json
python3 .agents/skills/verify-pequalbqp/scripts/verify-pbqp.py cli --run-id verify-01 -- setup --json
python3 .agents/skills/verify-pequalbqp/scripts/verify-pbqp.py cli --run-id verify-01 -- doctrine --json
python3 .agents/skills/verify-pequalbqp/scripts/verify-pbqp.py cli --run-id verify-01 -- board --json
```

### Public HTTP API & Authenticated Hand-In E2E

Run the bundled read-only / dry-run public verification suite:

```bash
python3 .agents/skills/verify-pequalbqp/scripts/verify-pbqp.py public-check --run-id verify-01
```

On an instance launched with `--mock-github-gist`, run the full authenticated contributor + HMAC judge pipeline:

```bash
python3 .agents/skills/verify-pequalbqp/scripts/verify-pbqp.py handin-e2e --run-id verify-01 --unit L-sim-2
```

For ad-hoc `curl` calls against loopback, always pass `--noproxy 127.0.0.1`.

## Evidence

Save every proof artifact inside the run's `evidence_dir` (default `/tmp/pbqp-verify-evidence/<run_id>/`), grouped by feature directory such as `/tmp/pbqp-verify-evidence/<run_id>/desk-filter-and-unit-detail/`.

Proof standards:

- Exercise the real user path (real browser navigation/filtering, real downloaded `pbqp.pyz` CLI invocations, real HTTP endpoints). Never mutate SQLite directly to fabricate a pass.
- Capture both the action and the resulting state:
  - **Web UI journeys**: save a full ARIA/text snapshot (`snapshot --page "$PAGE_ID" > "${EVIDENCE_DIR}/<feature>/state.snapshot.txt"`), a PNG screenshot (`"$ORCA" screenshot --page "$PAGE_ID" --json`, copy `result.path` to `"${EVIDENCE_DIR}/<feature>/screen.png"` and inspect it visually), and console output (`console --page "$PAGE_ID" --limit 50 --json`) confirming zero uncaught page errors.
  - **CLI journeys**: record the exact command, stdout, stderr, and exit code, plus any local state written inside isolated `PBQP_CONFIG_DIR` (for example `doctrine/*.json` or pruned `leases/`).
  - **API & mutation journeys**: verify side effects directly on the disposable SQLite database. For `POST /desk/handin` with `dry_run: true` (`pbqp check --remote`) and `pbqp papercut --dry-run`, explicitly prove zero row delta in `handins` and `papercuts` rather than trusting the flag name.
- **Boundary mocks disclosure**: `--mock-github-gist` mocks ONLY `Application.gist_fetcher` (`api.github.com/gists/<id>`), and `handin-e2e` simulates the GitHub Actions Lean 4 judge worker by signing real `POST /desk/judge/claim` and `/desk/judge/verdict` calls with the ephemeral `judge_key`. State clearly in reports that real GitHub OAuth/Gist and Lean 4 Mathlib kernel compilation (`judge-handin.yml`) are external targets not executed by the local stand-in.

## Cleanup

Close any browser tabs created by the run and stop the isolated server with the helper:

```bash
"$ORCA" tab list --json
"$ORCA" tab close --index "$TAB_INDEX" --json

python3 .agents/skills/verify-pequalbqp/scripts/verify-pbqp.py cleanup --run-id verify-01
```

Rules:

- Never run `pkill` or kill by process name. `cleanup` terminates only the exact PID recorded in `/tmp/pbqp-verify-<run_id>/state.json`.
- `cleanup` removes `/tmp/pbqp-verify-<run_id>/` (disposable SQLite ledger, ephemeral secrets, isolated `pbqp-config/`, downloaded `pbqp.pyz`, logs, and state file).
- `cleanup` never deletes `evidence_dir` (`/tmp/pbqp-verify-evidence/<run_id>/`). Confirm the proof artifacts still exist on disk after cleanup completes.

## Helpers

| Script | Purpose | Example |
|---|---|---|
| `.agents/skills/verify-pequalbqp/scripts/verify-pbqp.py` | Isolated Desk launch, 7-gate doctor, isolated `pbqp.pyz` CLI runner, public/dry-run suite, boundary-mocked hand-in E2E, and PID-scoped cleanup | `python3 .agents/skills/verify-pequalbqp/scripts/verify-pbqp.py launch --run-id verify-01` |
| `tools/build_pbqp_pyz.py` | Builds deterministic `pbqp.pyz` directly from `cli/pbqp/` for byte-reproducibility checks | `python3 tools/build_pbqp_pyz.py --out /tmp/pbqp-repro.pyz` |
| `tools/validate_catalog.py` | Validates `units/season-1.json` catalog schema and theorem statements offline | `python3 -I tools/validate_catalog.py` |
