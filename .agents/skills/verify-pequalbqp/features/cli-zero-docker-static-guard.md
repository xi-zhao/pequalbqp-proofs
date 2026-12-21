# Zero-Docker CLI setup and instant static guard

A contributor with only Python 3.9+ and no Docker, Podman, or local Lean toolchain can run `pbqp setup` cleanly in `remote-only` mode, catch broken proofs (`sorry`, `admit`, custom `axiom`, forbidden meta/FFI tokens, or missing top-level theorem declarations) in milliseconds locally via `pbqp check`, and receive structured refusals when unauthenticated.

## Sub-features

- `setup-remote-only` exits `0` with `mode: "remote-only"` when `PBQP_CONTAINER_RUNTIME=none` (no Docker or Podman required).
- `setup-pull-requires-runtime` exits non-zero with `refused: "no-runtime"` only when the user explicitly opts into `pbqp setup --pull` without Docker/Podman.
- `static-guard-sorry` rejects `sorry` and `admit` in `<file.lean>` locally with exit code `1` and `refused: "sorry"`.
- `static-guard-axiom-and-tokens` rejects custom `axiom` declarations (`refused: "axiom"`), forbidden tokens such as `native_decide` (`refused: "guard"`), and missing `theorem PEqualBQP.Outside.<Name>` declarations (`refused: "no-theorem"`).
- `unauth-fail-closed` refuses `pbqp next` and `pbqp submit` with `refused: "not-signed-in"` when no session token exists in `PBQP_CONFIG_DIR`.

## How to get to it (user POV)

- Run `pbqp setup` (and optionally `pbqp setup --pull`) in a terminal without Docker.
- Run `pbqp check <unit> <file.lean>` on a draft Lean 4 file before submitting.
- Run `pbqp next` before signing in.

## Driving it with verify-pbqp cli

Preconditions:

- Isolated PEqualBQP Desk is healthy at `${BASE_URL}` and `verify-pbqp.py doctor --run-id <run_id>` exits `0`.
- `verify-pbqp.py cli` enforces `PBQP_CONTAINER_RUNTIME=none` by default (simulating a zero-Docker user machine).

- **Confirm zero-Docker `pbqp setup`.** Run `python3 .agents/skills/verify-pequalbqp/scripts/verify-pbqp.py cli --run-id <run_id> -- setup --json`. Exit code is `0`, `ok: true`, `data.mode == "remote-only"`, and `data.remote_preflight_available == true`.
- **Confirm explicit `--pull` still fails honestly without Docker.** Run `python3 .agents/skills/verify-pequalbqp/scripts/verify-pbqp.py cli --run-id <run_id> -- setup --pull --json`. Exit code is non-zero with `refused: "no-runtime"`.
- **Test instant static guard against `sorry`.** Write a temporary file `/tmp/pbqp-verify-<run_id>/guard_sorry.lean` containing `import PEqualBQP.Defs`, `theorem PEqualBQP.Outside.L_sim_2 : True := by`, and `  sorry`. Run `python3 .agents/skills/verify-pequalbqp/scripts/verify-pbqp.py cli --run-id <run_id> -- check L-sim-2 /tmp/pbqp-verify-<run_id>/guard_sorry.lean --json`. Exit code is `1`, `ok: false`, and `refused: "sorry"`.
- **Test instant static guard against custom `axiom` and missing theorem.** Repeat with `axiom bad : False` (expect exit `1`, `refused: "axiom"`) and with a comment-only file containing `def helper := 1` (expect exit `1`, `refused: "no-theorem"`). Delete the temporary `.lean` files after checking.
- **Confirm fail-closed unauthenticated claim.** On a fresh unsigned `PBQP_CONFIG_DIR`, run `python3 .agents/skills/verify-pequalbqp/scripts/verify-pbqp.py cli --run-id <run_id> -- next --json`. Exit code is non-zero and `refused: "not-signed-in"`.
- **Proof.** Save the exact command outputs and exit codes into `${EVIDENCE_DIR}/cli-zero-docker-static-guard/guard-proof.txt` and verify `PBQP_DESK_DB` has `0` rows in `leases` and `handins`.

## Gotchas

- Comments (`-- sorry` and `/- axiom -/`) are stripped by `_strip_lean_comments` before static checking, so do not put test keywords inside comments when proving a refusal.
- `pbqp check` takes positional `<unit> <file>` (for example `pbqp check L-sim-2 file.lean`), not `--unit L-sim-2`.
- Passing `--allow-container` to `verify-pbqp.py cli` lifts `PBQP_CONTAINER_RUNTIME=none` if you specifically want to test Docker/Podman detection on a machine that has a container daemon.
