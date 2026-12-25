# PEqualBQP Cut Packer (`packer/`)

Multi-model Lean 4 `--kind cut` decomposer, kernel verifier, adversarial red-team gate, and safe publisher for `xi-zhao/pequalbqp-proofs` (`https://desk.onemorebench.com`).

## Architecture

1. **Formalizer & Repair Loop (`coder`, default `codex` / `gpt-6.3-astra`)**:
   Reads the target open unit from `units/season-1.json` and the frozen `PEqualBQP.Defs` sources, then synthesizes a single-theorem reduction `lean/PEqualBQP/Outside/R_<slug>_<slot>.lean` (`2..4` non-dependent arrows `T1 -> ... -> Tk -> S`).
2. **Authoritative Lean 4 Kernel Gate & Mechanical Triviality Probe (`tools/file-guard.py` + `tools/check-lean.mjs reduce` + Lean tactic probe)**:
   Compiles and kernel-replays the candidate in a locked transient slot (cleaned up automatically on exit so failed drafts never dirty the repository), enforces child compactness (`max_child_chars`, default `1200`), mechanically rejects any child closed by one-line Lean tactics (`trivial`, `rfl`, `decide`, `simp`, `omega`, or existing `PEqualBQP.Defs` theorems), and computes canonical `L-child-<sha256>` IDs via `desk.frozen`. Failed checks feed exact diagnostics back to `coder` for bounded self-repair.
3. **Mandatory Heterogeneous Red-Team 3-Axis Benchmark Rubric (`reviewer`, default separate model family such as Claude or Gemini)**:
   Audits the kernel-printed canonical child statements for soundness/counterexamples AND scores every child `1..5` on three mandatory axes: **Value** (`min_value=4`), **Ease of Verification** (`min_verifiability=4`), and **Solving/Proving Hardness** (`min_hardness=4`). Any shortfall automatically downgrades `APPROVE` to `REVISE`. Refuses same-model self-review unless `--allow-same-model` is explicitly passed.
4. **Auditable Dry-Run Staging + Explicit Publish**:
   `run` only writes a staged bundle (`package.json`, `R_<slug>_<slot>.lean`, `REVIEW.md`, `PUBLISH.sh`). Publishing to the live Proof Desk requires an explicit `publish <pack_dir> --confirm`.

## Commands

```bash
# 1. Inspect open reducible units and live cut-slot headroom
tools/pbqp-pack.sh inspect --program end

# 2. Generate, kernel-certify, red-team, and stage a cut package (never publishes)
tools/pbqp-pack.sh run --config packer/config.example.json --unit L-end-7

# 3. Deterministically re-verify a staged package with Lean 4
tools/pbqp-pack.sh verify-pack .pbqp-packs/L-end-7_slot1

# 4. Preview publish plan (dry-run), then publish explicitly when ready
tools/pbqp-pack.sh publish .pbqp-packs/L-end-7_slot1
tools/pbqp-pack.sh publish .pbqp-packs/L-end-7_slot1 --confirm
```
