---
name: formal-verify-handin-protocol
description: "Formally verify PEqualBQP's direct hand-in queue, 4-slot parallel judge pool, attested fast-forward landing, crash recovery, and single-settlement protocol with Z3. Use before merging any change to desk/handins.py, desk/fairness.py, desk/ledger.py, .github/scripts/judge_worker.py, or .github/workflows/judge-handin.yml."
---

# Formal Verify Hand-In Protocol (`pequalbqp-handin`)

PEqualBQP accepts zero-fork Lean 4 proofs via `POST /desk/handin`, verifies them across a 4-slot unprivileged GitHub Actions judge pool, lands accepted proofs onto protected `main` via attested fast-forward commits (`pequalbqp-lander[bot]`), recovers from worker or landing crashes, and settles points on SQLite. Five source files collaborate across three independent failure domains (`desk/handins.py`, `desk/fairness.py`, `desk/ledger.py`, `.github/scripts/judge_worker.py`, `.github/workflows/judge-handin.yml`).

Unit tests check chosen paths in each module separately. This verifier parses actual constants, Python AST guards, SQL predicates, and GitHub Actions workflow permissions and timeouts directly from all five files, then checks seven safety, conservation, privilege, and timing promises with **Z3** (`4.15.4`, SMT-LIB `QF_LIA`) in ~0.3 seconds.

## Coverage Record

**Sync commit**: `608e01c` (also pinned in `SYNC_COMMIT` inside `.agents/skills/formal-verify-handin-protocol/scripts/verify_handin_formal.py`)

| File | Symbols covered | Lines at `608e01c` | What the verifier extracts |
| --- | --- | --- | --- |
| `desk/handins.py` | `DEFAULT_CLAIM_LEASE_S`, `MAX_CLAIM_LEASE_S`, `ACCEPTED_LAND_TIMEOUT_S`, `MAX_FAULT_RETRIES`, `ALLOWED_TRANSITIONS` | `19–47` | Timeout constants (`4800s`, `5400s`, `5400s`), retry bound (`2`), and terminal state definitions (`fault`, `landed`) |
| `desk/handins.py` | `claim` | `647–730` | Atomic `WHERE id=? AND status='queued'` claim guard, expired `judging` requeue (`retry_count < MAX_FAULT_RETRIES`), and non-faulting `accepted` recovery (`land_retry`, never transitions `accepted` to terminal `fault`) |
| `desk/handins.py` | `verdict` | `880–1025` | `cur_status == "landed"` idempotent short-circuit before `ALLOWED_TRANSITIONS` and `claim_token != row["claim_token"]` guard before status updates |
| `desk/fairness.py` | `RACE_LOSS_REJECTION_CODES`, `cooldown_info` | `8, 161–205` | Exclusion of `path_already_exists` and `superseded_before_land` via `continue` before `consecutive += 1` |
| `desk/ledger.py` | `Ledger.project`, `Ledger.score` | `963–1145` | `self.score(` delegation, `if h["path"] in paths:` path deduplication, `if solved and is_handin: value, reason = 0, "surplus_handin"`, and `solved = True` on the first direct proof |
| `.github/scripts/judge_worker.py` | `_SECRET_ENV_VARS`, `LAND_CALLBACK_RETRIES`, `_land_via_attested_ff`, `_reconcile_landed_proof`, `cmd_land`, `--lease-s` default | `35–60, 540–920` | All 8 scrubbed secrets before checker subprocesses, `verdict == "accepted"` + `proof_sha256` verification before landing, `POST /statuses/{sha}` (`PEqualBQP / Lean kernel = success`) strictly before `PATCH /git/refs/heads/{branch}`, `"force": False`, `_reconcile_landed_proof` after `PATCH`, and `--lease-s` default (`4800s`) |
| `.github/workflows/judge-handin.yml` | Top-level `permissions`, `jobs.judge`, `jobs.collect`, `jobs.land` | `32–255` | Empty top-level permissions, read-only `judge` without landing secrets, empty-permission/secretless `collect`, `land` gated by `environment: land-by-push` + `sparse-checkout: .github/scripts`, `--lease-s 4800`, and job/step `timeout-minutes` (`70`, `62`, `5`, `10`) |

### Did your change touch verified code?

Run from the repository root:

```bash
git diff 608e01c -- desk/handins.py desk/fairness.py desk/ledger.py .github/scripts/judge_worker.py .github/workflows/judge-handin.yml
```

If this outputs any diff, or if you edited any of the five files above, run the formal verifier before opening or merging a PR.

## Properties Verified

| Property | Plain-language promise | Harm if broken | Status at `608e01c` |
| --- | --- | --- | --- |
| `SplitPrivilegeIsolation` | The 4-slot `judge` job, `collect` job, and checker subprocess never receive `main` write credentials or landing secrets, and `land` never checks out untrusted proof files. | Malicious Lean proof code executing in `judge` mints a landing token or writes unverified commits to `main`. | **PASS** (unbounded Z3) |
| `AtMostOneClaimOwner` | Two judge slots can never hold live valid claim tokens for the same hand-in at once, and a stale slot whose lease expired can never apply a verdict. | A crashed or slow slot overwrites a fresh slot's verdict and corrupts a valid proof's state. | **PASS** (unbounded 1-step induction) |
| `NoUnattestedOrForceMainWrite` | `cmd_land` checks `verdict == "accepted"` and `proof_sha256`, posts `PEqualBQP / Lean kernel = success` before `PATCH refs/heads/main`, and always sets `force: False`. | `pequalbqp-lander[bot]` rewrites `main` history or fails branch protection with HTTP 409 or lands unverified bytes. | **PASS** (unbounded Z3) |
| `SingleSettlementConservation` | Across concurrent races on one unit and repeated `landed` verdict callbacks, at most one direct hand-in earns `points > 0` for that unit. | Leaderboard points and tier unlocks are double-counted across racing agents or retried callbacks. | **PASS** (unbounded Z3) |
| `NoRaceLoserCooldownPenalty` | A kernel-accepted hand-in that loses a landing race (`path_already_exists` or `superseded_before_land`) never increments `consecutive_rejections` or triggers a cool-down. | Honest agents with valid Lean 4 proofs get locked out for 5 to 60 minutes after losing a concurrent race. | **PASS** (universal `QF_LIA`) |
| `LandedCommitNeverFaulted` | Once proof bytes are fast-forwarded onto `refs/heads/main`, no transient Desk callback failure or recovery sweep can transition that hand-in to terminal `status='fault'` (`land_timeout`, 0 points forever). | A contestant's Lean-verified proof is permanently merged on `main` while Desk permanently marks it `fault` with 0 points. | **PASS** (12-step BMC) |
| `AcceptedTimeoutExceedsBatchWindow` | `ACCEPTED_LAND_TIMEOUT_S` strictly exceeds worst-case 4-slot batch wait (`judge + collect + land`), and `DEFAULT_CLAIM_LEASE_S` strictly exceeds `judge` job timeout. | A fast slot waiting on a slow sibling `reduce` slot is prematurely reclaimed mid-batch, wasting rebuilds or hitting `land_timeout`. | **PASS** (universal `QF_LIA`) |

### Baseline status at sync commit `608e01c`

All **7/7 properties pass** (`exit 0`, ~0.27s). Two protocol flaws caught during initial skill creation on `5aa8282` (`LandedCommitNeverFaulted` and `AcceptedTimeoutExceedsBatchWindow`) were resolved in `608e01c` (PR #73) and are now continuously guarded by this verifier.
## How to Run

Prerequisite: `z3` on `PATH` (verified with `Z3 version 4.15.4 - 64 bit`; install on macOS via `brew install z3`, or on Linux via `apt-get install z3`).

Run from the repository root (takes ~0.3s):

```bash
python3 .agents/skills/formal-verify-handin-protocol/scripts/verify_handin_formal.py
```

For machine-readable output (extracted flags, sync drift, and counterexample arrays):

```bash
python3 .agents/skills/formal-verify-handin-protocol/scripts/verify_handin_formal.py --json
```

Exit code is `0` when all 7 properties pass, `1` if any property fails, and non-zero if `z3` is missing or errors out.

Keep running the offline Python test suites alongside the formal check:

```bash
CI=1 python3 -B -m unittest desk/test_handins.py desk/test_judge_lease_race.py desk/test_judge_workflow_swarm.py desk/test_p0_backend_fixes.py -q
```

## Reading Results: Real Bug vs. Modeling Error

Inspect two sections in order when a property fails:

1. **The `Extracted:` summary line** (or `--json` `extracted` object): shows every boolean guard and integer constant parsed straight from the five source files.
2. **The `[FAIL]` counterexample trace**: shows the concrete sequence of actor steps or timing numbers violating the invariant.

How to tell them apart:

- **Real bug**: Every `Extracted:` flag matches the actual runtime behavior of your code (for example `tok_guard=False` because the `claim_token` check was moved after `UPDATE`, `force_false=False` because `force: True` was passed, or `fault_acc=True` because `claim()` marks exhausted `accepted` hand-ins `fault`), and the printed trace can execute in production. Fix the product code; never weaken the property.
- **Modeling / extractor error**: A refactor preserved runtime semantics (for example extracting a SQL query or moving a guard into a helper function) so an AST/regex check in `scripts/verify_handin_formal.py` returned `False` even though the guard still executes in the exact same order. Confirm runtime equivalence in the source code, then update the extractor cleanly.

## Updating the Verification After an Intended Change

1. Inspect changes since `SYNC_COMMIT`:
   ```bash
   git diff 608e01c -- desk/handins.py desk/fairness.py desk/ledger.py .github/scripts/judge_worker.py .github/workflows/judge-handin.yml
   ```
2. Verify every extracted guard, SQL clause, and timeout bound in `scripts/verify_handin_formal.py` still matches the real code (for example, once `LandedCommitNeverFaulted` and `AcceptedTimeoutExceedsBatchWindow` are fixed in product code, confirm both flip from `FAIL` to `PASS` and exit status becomes `0`).
3. **Prove the verifier can still fail**: introduce a temporary scratch break of the changed guard in the real code, confirm `verify_handin_formal.py` catches it with exit `1` and a readable trace, then revert the scratch break.
4. Only after confirming the verifier matches the code at the new commit, update `SYNC_COMMIT` in `.agents/skills/formal-verify-handin-protocol/scripts/verify_handin_formal.py` and the **Coverage Record** table in this `SKILL.md`.

## Scope, Bounds, and Exclusions

### What IS proved

- **Unbounded interleavings** for `SplitPrivilegeIsolation`, `AtMostOneClaimOwner` (2 concurrent judge slots `S1`, `S2` with arbitrary claim/expiry/verdict orders), `NoUnattestedOrForceMainWrite`, `SingleSettlementConservation` (2 competing direct-proof contestants plus duplicate `landed` callbacks), and `NoRaceLoserCooldownPenalty` (up to 10 race-loss rejections with 0 real invalid submissions).
- **Bounded Model Checking (`k = max(12, 2 * MAX_FAULT_RETRIES + 6)`)** for `LandedCommitNeverFaulted` across `claim`, judge crash/expiry, Lean acceptance, `PATCH refs/heads/main`, transient Desk callback failure, clock advance past `ACCEPTED_LAND_TIMEOUT_S`, and `claim()` recovery sweeps.
- **Universal `QF_LIA` timing arithmetic** for `AcceptedTimeoutExceedsBatchWindow` across all integer runtimes inside `[1, judge_timeout_s]`, `[0, collect_timeout_s]`, and `[0, land_timeout_s]`.

### What is NOT covered (assumptions and exclusions)

- **SQLite transaction atomicity**: Assumes `BEGIN IMMEDIATE` serializes concurrent `claim()` and `verdict()` transactions on the single Tokyo VPS SQLite file.
- **GitHub infrastructure**: Assumes GitHub enforces `environment: land-by-push` branch restrictions, `concurrency: group: land-proof` serialization, and classic branch protection (`enforce_admins: true`, `required_status_checks: ["PEqualBQP / Lean kernel"]`).
- **Lean kernel soundness and OCI isolation**: Assumes the digest-pinned `pequalbqp-checker` container with `--network=none --read-only` correctly typechecks Lean 4 proofs under `PEqualBQP.Defs`.
- **Reduction composition payouts**: Multi-child reduction lineage and composition receipts (`desk/reductions.py`, `compose.yml`) are covered by `desk/test_direct_reduce_payout.py`, not this Z3 model.
- **Dynamic indirection**: The extractor inspects AST and YAML directly; hiding SQL queries or GitHub API calls behind dynamic dispatch requires updating `scripts/verify_handin_formal.py`.
