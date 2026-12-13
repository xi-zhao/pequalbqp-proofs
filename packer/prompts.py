"""Grounded prompts for Lean 4 `--kind cut` synthesis, repair, and adversarial red-teaming."""

from __future__ import annotations

from pathlib import Path

from .models import CutDraft, RedTeamVerdict, UnitCandidate

_DEFS_BY_PROGRAM: dict[str, tuple[str, ...]] = {
    "end": ("lean/PEqualBQP/Defs/UniformLanguages.lean",),
    "sim": ("lean/PEqualBQP/Defs/Circuits.lean", "lean/PEqualBQP/Defs/Stabilizer.lean"),
    "deq": ("lean/PEqualBQP/Defs/Circuits.lean", "lean/PEqualBQP/Defs/Targets.lean"),
    "sep": ("lean/PEqualBQP/Defs/Circuits.lean", "lean/PEqualBQP/Defs/Targets.lean"),
    "fnd": ("lean/PEqualBQP/Defs/Circuits.lean",),
}


def load_defs_context(repo_root: Path, program: str, *, max_chars: int = 24_000) -> str:
    """Read the frozen PEqualBQP.Defs sources relevant to a unit's program."""
    rel_paths = _DEFS_BY_PROGRAM.get(program) or ("lean/PEqualBQP/Defs/UniformLanguages.lean",)
    parts: list[str] = []
    used = 0
    for rel in rel_paths:
        path = Path(repo_root) / rel
        if not path.is_file():
            continue
        text = path.read_text(encoding="utf-8")
        block = f"--- {rel} ---\n{text.strip()}\n"
        if used + len(block) > max_chars:
            remaining = max(0, max_chars - used)
            if remaining > 200:
                parts.append(block[:remaining] + "\n-- [truncated]\n")
            break
        parts.append(block)
        used += len(block)
    return "\n".join(parts)


def load_reference_cut(repo_root: Path) -> str:
    ref = Path(repo_root) / "lean/PEqualBQP/Outside/R_sim_6_1.lean"
    if ref.is_file():
        return ref.read_text(encoding="utf-8").strip()
    return (
        "import PEqualBQP.Defs\n\n"
        "theorem PEqualBQP.Outside.R_sim_6_1 :\n"
        "    (∀ (n : ℕ) (x : PEqualBQP.Bits n), PEqualBQP.IsStabilizerState (PEqualBQP.ket x)) →\n"
        "    (∀ (n : ℕ) (v : PEqualBQP.Amp n),\n"
        "      (∀ x : PEqualBQP.Bits n, PEqualBQP.IsStabilizerState (PEqualBQP.ket x)) →\n"
        "      PEqualBQP.StabRankLE v (2 ^ n)) →\n"
        "    (∀ n : ℕ, PEqualBQP.StabRankLE (PEqualBQP.magicT n) (2 ^ n)) := by\n"
        "  exact fun h1 h2 n => h2 n (PEqualBQP.magicT n) (h1 n)"
    )


def build_proposer_prompt(
    unit: UnitCandidate,
    *,
    module: str,
    rel_path: str,
    repo_root: Path,
    prior_draft: CutDraft | None = None,
    red_team_feedback: RedTeamVerdict | None = None,
    kernel_error: str | None = None,
) -> str:
    defs_ctx = load_defs_context(repo_root, unit.program)
    ref_cut = load_reference_cut(repo_root)
    imports_str = ", ".join(unit.imports)

    sections = [
        "You are a Lean 4 formalization engineer building a kernel-verified `--kind cut` reduction "
        "for the PEqualBQP Proof Desk (`xi-zhao/pequalbqp-proofs`).",
        "",
        "## Target Parent Unit",
        f"- ID: {unit.id}",
        f"- Program: {unit.program} | Level: {unit.level} | Price: {unit.price} pts",
        f"- Allowed imports: {imports_str} (plus pinned Mathlib modules only if needed)",
        f"- Target module name: `{module}`",
        f"- Target file path: `{rel_path}`",
        f"- Exact recorded parent statement `S`:\n```lean\n{unit.statement}\n```",
        f"- Context: {unit.context}",
        f"- Author sketch: {unit.sketch or '(none)'}",
        "",
        "## Hard Kernel & File-Guard Rules (CheckLemma.lean `reduce` + file-guard.py)",
        "1. The file MUST declare ONLY ONE top-level declaration: "
        f"`theorem {module} : T1 → ... → Tk → ({unit.statement}) := by ...`",
        "2. NO `namespace`, NO `section`, NO top-level `def`/`lemma`/`abbrev`/`structure`/`theorem` helpers, "
        "NO `sorry`, NO `admit`, NO `axiom`, NO comments (`--` or `/-`), NO string literals (`\"...\"`), "
        "NO `set_option` (except `<limit> in` directly above the theorem if truly needed).",
        "   Put any helper steps strictly inside the theorem proof body (`by intro h1 h2 ...; have ...`).",
        "3. `2 <= k <= 4` NON-DEPENDENT arrows (`T1 → T2 → ... → Tk → S`). "
        "Do NOT name binders on the top-level arrows (`(h1 : T1) → ...` is fine ONLY if `h1` is never referenced in later types).",
        "4. The final conclusion MUST be syntactically/structurally identical to the exact parent statement `S` above.",
        "5. Each child `Ti` MUST be a closed `Prop` expressed ONLY in terms of `PEqualBQP.Defs` and pinned Mathlib, "
        "distinct from every other `Tj`, not `S`, not `False`, not `True`, NOT containing `S` as a subterm "
        "(CheckLemma `reduce-waste` rejects if `S` appears inside any `Ti`!), and printing in <= 2000 chars with `pp.fullNames`.",
        "6. MATHEMATICAL QUALITY: Every child `Ti` MUST be mathematically TRUE, non-trivial, self-contained, and genuinely "
        "reduce the proof burden of `S` (no vacuous splits, no smuggling `S` into one child with a trivial second child). "
        "Prefer 2 or 3 crisp, well-balanced intermediate theorems whose composition proves `S` cleanly inside `by ...`.",
        "",
        "## Reference Accepted Reduction (R_sim_6_1.lean)",
        f"```lean\n{ref_cut}\n```",
        "",
        "## Frozen PEqualBQP.Defs Source (exact identifiers — do NOT invent names)",
        defs_ctx,
    ]

    if prior_draft is not None:
        sections.extend(
            [
                "",
                "## Previous Draft (needs revision/repair)",
                f"```lean\n{prior_draft.lean_source.strip()}\n```",
            ]
        )
    if red_team_feedback is not None:
        issues = "\n".join(f"- {issue}" for issue in red_team_feedback.blocking_issues)
        risks = "\n".join(
            f"- Child {r.index} [{r.verdict}]: {r.note}" for r in red_team_feedback.child_risks
        )
        sections.extend(
            [
                "",
                f"## Adversarial Reviewer Feedback ({red_team_feedback.decision} by {red_team_feedback.reviewer_model})",
                f"Summary: {red_team_feedback.summary}",
                f"Blocking issues:\n{issues}",
                f"Child risks:\n{risks}" if risks else "",
                "Redesign the cut to resolve EVERY blocking issue while staying 100% compliant with CheckLemma rules.",
            ]
        )
    if kernel_error:
        sections.extend(
            [
                "",
                "## Lean 4 File-Guard / Kernel Checker Diagnostics (MUST FIX)",
                f"```\n{kernel_error.strip()[:4000]}\n```",
                "Fix the exact Lean 4 elaboration, proof, or CheckLemma rule violation above. "
                "Do NOT weaken mathematical soundness or introduce trivial children.",
            ]
        )

    sections.extend(
        [
            "",
            "## Required Output Format",
            "Reply with ONLY a single valid JSON object (no surrounding prose) matching:",
            "```json",
            "{",
            '  "rationale": "Concise mathematical explanation of why these 2-4 child lemmas decompose S cleanly and why each child is true.",',
            '  "children": [',
            '    {"role": "short role", "math_claim": "plain-math meaning", "difficulty": "solid|hard", "statement_hint": "Lean Prop summary"}',
            "  ],",
            '  "lean_source": "import PEqualBQP.Defs\\n\\ntheorem ... := by\\n  ..."',
            "}",
            "```",
        ]
    )
    return "\n".join(s for s in sections if s is not None)


def build_red_team_prompt(
    unit: UnitCandidate,
    draft: CutDraft,
    *,
    repo_root: Path,
    canonical_children: tuple[str, ...] = (),
) -> str:
    defs_ctx = load_defs_context(repo_root, unit.program)
    child_block = ""
    if canonical_children:
        lines = [f"{i}. `{stmt}`" for i, stmt in enumerate(canonical_children, 1)]
        child_block = "## Kernel-Printed Canonical Child Statements\n" + "\n".join(lines) + "\n"

    return "\n".join(
        [
            "You are an adversarial mathematical Red-Team Reviewer for the PEqualBQP Lean 4 Proof Desk.",
            "Your job is to BREAK weak, false, vacuous, or unbalanced `--kind cut` decompositions BEFORE they are staged.",
            "",
            "## Parent Unit",
            f"- ID: {unit.id} ({unit.program}/{unit.level}, {unit.price} pts)",
            f"- Parent statement `S`:\n```lean\n{unit.statement}\n```",
            f"- Context: {unit.context}",
            "",
            "## Proposed Reduction (`" + draft.rel_path + "`)",
            f"- Coder model: {draft.coder_model}",
            f"- Rationale: {draft.rationale}",
            f"```lean\n{draft.lean_source.strip()}\n```",
            child_block,
            "## Frozen PEqualBQP.Defs Reference",
            defs_ctx,
            "",
            "## Adversarial Audit Checklist",
            "1. **Soundness / Counterexamples**: Is EVERY child `Ti` mathematically TRUE under the exact frozen definitions "
            "(including edge cases like empty word `[]`, `n = 0`, `Fresh`, `PolySize`, `Uniform`, `OutputsWithin`, `acceptance`)? "
            "If ANY child is false or has a counterexample, mark it `false_or_trivial` and return `REVISE` or `REJECT`.",
            "2. **Non-triviality / Anti-smuggling**: Is any child a tautology (`True`, trivial identity, already proved directly in `PEqualBQP.Defs`) "
            "or a degenerate split where one child secretly equals `S` (or an equivalent trivial reformulation of `S`) while another child does almost no work?",
            "3. **Solvers' Usability**: Can independent mathematicians / provers attack each child `Ti` cleanly as a standalone theorem "
            "under `PEqualBQP.Defs` without missing hypotheses or broken quantifier scopes?",
            "4. **CheckLemma Compliance**: Only one theorem `theorem " + draft.module + "`, 2..4 non-dependent arrows, "
            "no `S` as subterm of any `Ti`, no `sorry`/comments/strings.",
            "",
            "## Required Output Format",
            "Reply with ONLY a single valid JSON object:",
            "```json",
            "{",
            '  "decision": "APPROVE" | "REVISE" | "REJECT",',
            '  "summary": "2-4 sentence verdict.",',
            '  "blocking_issues": ["specific mathematical or structural defect (empty ONLY if APPROVE)"],',
            '  "child_risks": [',
            '    {"index": 1, "verdict": "sound" | "questionable" | "false_or_trivial", "note": "edge-case check"}',
            "  ]",
            "}",
            "```",
        ]
    )
