# Desk task filtering and unit detail

The `/desk` queue lets visitors filter Season 1 Lean 4 units live by track, status, difficulty level, kind, or keyword, copy `pbqp take <unit>` commands, and open individual `/units/<id>` pages to read exact theorem statements, sketches, and proof history.

## Sub-features

- `desk-table-load` renders all catalog units in `#pbqp-desk-table` with `#f-count` matching the visible row count.
- `desk-client-filter` filters rows instantaneously via `#f-program`, `#f-status`, `#f-level`, `#f-kind`, and `#f-query` without page reload.
- `desk-empty-state` displays `#pbqp-desk-empty` and `0` count when a search query matches no units, then restores rows when cleared.
- `desk-copy-take` exposes `button.copy-btn[data-copy="pbqp take <unit>"]` on open units (or switches to inspect links when intake is paused).
- `unit-detail-views` renders both open units (e.g. `/units/L-sim-2`) and landed units (e.g. `/units/L-fnd-1`) with their exact Lean 4 statement and track metadata.

## How to get to it (user POV)

- Click `任务台` (`Desk`) in the top navigation bar or open `${BASE_URL}/desk?lang=zh`.
- Click a track pill (such as `sim` or `fnd`) or open `${BASE_URL}/desk?program=sim&lang=zh`.
- Click any unit ID link (`L-sim-2`, `L-fnd-1`, etc.) in `/desk`, `/search`, or the overview DAG to open `/units/<id>`.

## Driving it with Orca browser

Preconditions:

- Isolated PEqualBQP Desk is healthy at `${BASE_URL}` and `verify-pbqp.py doctor --run-id <run_id>` exits `0`.
- Browser tab opened at `${BASE_URL}/desk?lang=zh` as `PAGE_ID`.

- **Confirm full catalog loaded.** Wait for `#pbqp-desk-table` via `"$ORCA" wait --page "$PAGE_ID" --selector '#pbqp-desk-table' --json` and read `#f-count` from `"$ORCA" snapshot --page "$PAGE_ID"`. At least 61 units appear (`显示 61 / 61 题` on a fresh DB).
- **Filter live by keyword.** Fill `#f-query` with `L-sim-2` via `"$ORCA" fill --page "$PAGE_ID" --selector '#f-query' --value "L-sim-2" --json` and wait via `"$ORCA" wait --page "$PAGE_ID" --text "显示 1 /" --json`. Row `tr[data-unit="L-sim-2"]` stays visible with status `可领取` and a `复制 take` button (`data-copy="pbqp take L-sim-2"`).
- **Verify empty state and reset.** Fill `#f-query` with `zzzz-no-such-unit` and wait for `"$ORCA" wait --page "$PAGE_ID" --text "显示 0 /" --json`; confirm `#pbqp-desk-empty` is visible. Then clear `#f-query` (`--value ""`) and wait for `显示 61 /` to return.
- **Filter by status dropdown.** Select `landed` in `#f-status` via `"$ORCA" fill --page "$PAGE_ID" --selector '#f-status' --value "landed" --json` and confirm `#f-count` drops to the landed subset (`19` on a fresh DB) and `L-fnd-1` remains visible.
- **Open open and landed unit pages.** Reset `#f-status` (`--value ""`), filter `#f-query` to `L-sim-2`, and click `a[href="/units/L-sim-2"]`. Wait for `"$ORCA" wait --page "$PAGE_ID" --text "StabRankLE" --json` to confirm the open theorem statement renders. Then navigate to `${BASE_URL}/units/L-fnd-1?lang=zh` and verify it displays status `已落地`.
- **Proof.** On `/desk?lang=zh` filtered to `L-sim-2` and on `/units/L-sim-2?lang=zh`, save snapshots (`desk-filtered.snapshot.txt`, `unit-L-sim-2.snapshot.txt`), screenshots (`desk-filtered.png`, `unit-L-sim-2.png`), and console logs (`console.json`) inside `${EVIDENCE_DIR}/desk-filter-and-unit-detail/`.

## Gotchas

- `desk/pages.js` applies filters on `input` / `change` events; if `#f-count` shows only a bare integer (`61`) instead of `显示 61 / 61 题`, `/desk/pages.js` failed to load or threw an error — check `"$ORCA" console`.
- Track pills at the top of `/desk` perform full GET navigation (`/desk?program=...`) while `#f-program` filters client-side; both entry points should agree on the visible count.
- On an instance launched with `--paused-intake`, open rows intentionally omit `复制 take` and render an `详情` (`Inspect`) link instead.
