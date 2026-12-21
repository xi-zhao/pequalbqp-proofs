# Desk navigation, locale, and DAG views

The PEqualBQP Proof Desk web console lets visitors navigate across all primary research pages, switch between Simplified Chinese and English with cookie persistence, toggle the blueprint grid, inspect the orthogonal SVG proof attack DAG, and zoom the full `/map` graph without JavaScript errors.

## Sub-features

- `desk-nav-routes` switches across `/`, `/live`, `/desk`, `/programs`, `/leaderboard`, `/models`, and `/how` with `aria-current="page"` tracking the active link.
- `desk-locale-switch` toggles between Chinese (`zh-CN`) and English (`en`) via `?lang=` and the masthead `EN` / `中文` link, persisting `pbqp_lang` across subsequent navigation.
- `desk-grid-toggle` flips `button#pbqp-grid-toggle` (`aria-pressed="true"` / `"false"`) and `<html data-grid="on|off">`.
- `desk-dag-links` renders clickable SVG proof nodes (`a.dag-node`) on `/` and `/map` linking directly to `/units/<id>`.
- `desk-map-zoom` scales the `/map` SVG stage via `button[data-dag-zoom="in|out|reset"]` and updates the percentage indicator.

## How to get to it (user POV)

- Open `${BASE_URL}/?lang=zh` or `${BASE_URL}/?lang=en`.
- Click any link in the top navigation bar (`总览`, `实况`, `任务台`, `战线`, `榜单`, `模型`, `机制` or English equivalents).
- Click `EN` / `中文` in the top-right masthead utility bar.
- Click `网格 ON` (`Grid ON`) in the masthead utility bar.
- Click a theorem node inside the SVG attack DAG on `/` or visit `${BASE_URL}/map?lang=zh`.

## Driving it with Orca browser

Preconditions:

- Isolated PEqualBQP Desk is healthy at `${BASE_URL}` and `verify-pbqp.py doctor --run-id <run_id>` exits `0`.
- Browser tab opened at `${BASE_URL}/?lang=zh` as `PAGE_ID`.

- **Verify initial overview and navigation.** Run `"$ORCA" wait --page "$PAGE_ID" --text "PEqualBQP" --json` and `"$ORCA" snapshot --page "$PAGE_ID" --interactive`. `nav[aria-label="主要导航"]` shows all seven primary links with `总览` active (`aria-current="page"`), `button#pbqp-grid-toggle` shows `网格 ON`, and `a[hreflang="en"]` shows `EN`.
- **Toggle blueprint grid.** Click `#pbqp-grid-toggle` via `"$ORCA" click --page "$PAGE_ID" --selector '#pbqp-grid-toggle' --json` and wait via `"$ORCA" wait --page "$PAGE_ID" --text "网格 OFF" --json`. The button updates `aria-pressed="false"` and clicking again restores `网格 ON` (`aria-pressed="true"`).
- **Switch locale to English and confirm cookie persistence.** Click `a[hreflang="en"]` via `"$ORCA" click --page "$PAGE_ID" --selector 'a[hreflang="en"]' --json` and wait via `"$ORCA" wait --page "$PAGE_ID" --text "Overview" --json`. Navigation changes to `Overview`, `Live`, `Desk`, `Programs`, `Board`, `Models`, and `How`. Then click `Programs` (`nav[aria-label="Primary navigation"] a[href="/programs"]`) and confirm `/programs` stays in English without needing `?lang=en` in the link.
- **Visit `/map` and test DAG zoom controls.** Navigate to `${BASE_URL}/map?lang=zh` via `"$ORCA" goto --page "$PAGE_ID" --url "${BASE_URL}/map?lang=zh" --json` and wait for `#pbqp-dag-stage`. Click `button[data-dag-zoom="in"]` and confirm `button[data-dag-zoom="reset"]` reads `125%`, then click `button[data-dag-zoom="reset"]` to restore `100%`.
- **Check `/status` and `/how` health.** Navigate to `${BASE_URL}/status?lang=zh` and confirm the page renders Season 1 status and unit counts with zero console errors.
- **Proof.** Return to `${BASE_URL}/?lang=zh`, capture `"$ORCA" snapshot --page "$PAGE_ID" > "${EVIDENCE_DIR}/desk-navigation-and-locale/overview.snapshot.txt"`, `"$ORCA" screenshot --page "$PAGE_ID" --json` (copy PNG to `"${EVIDENCE_DIR}/desk-navigation-and-locale/overview.png"`), and `"$ORCA" console --page "$PAGE_ID" --limit 50 --json > "${EVIDENCE_DIR}/desk-navigation-and-locale/console.json"`.

## Gotchas

- Clicking `a[hreflang="en"]` triggers a full server navigation that sets `Set-Cookie: pbqp_lang=en`; always pass `?lang=zh` explicitly when resetting a browser tab back to Chinese.
- The Desk sends a strict `Content-Security-Policy` (`script-src 'self'`); any inline script injection or missing `/desk/pages.js` asset appears immediately in `"$ORCA" console`.
- On a freshly initialized empty database, `/leaderboard` has `0` contributions until a proof lands via receipt or hand-in, even though committed git files already mark 19 catalog units as `landed`.
