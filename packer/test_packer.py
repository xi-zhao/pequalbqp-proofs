"""Unit and real-guard integration tests for the PEqualBQP Cut Packer."""

from __future__ import annotations

import hashlib
import json
from pathlib import Path
import tempfile
import unittest

from desk import frozen
from fleet.budget import BudgetExceededError, BudgetLedger
from packer.catalog import get_unit_candidate, list_reducible_candidates, next_free_slot, reduction_paths
from packer.models import (
    BoundaryParseError,
    FrozenChild,
    KernelVerdict,
    PackState,
    RubricThresholds,
    StateTransitionError,
    parse_cut_draft,
    parse_red_team_verdict,
    transition_state,
)
from packer.pipeline import run_cut_pipeline, verify_staged_pack
from packer.providers import HeterogeneityError, RoleEndpoint, invoke_role, validate_heterogeneous_roles
from packer.publisher import publish_staged_pack
from packer.verifier import (
    _run_checker_subprocess,
    parse_check_lean_output,
    probe_trivial_children,
    verify_reduction_source,
)

REPO_ROOT = Path(__file__).resolve().parents[1]


class DomainAndBoundaryTests(unittest.TestCase):
    def test_state_machine_enforces_linear_certification_order(self):
        s = PackState.PLANNED
        s = transition_state(s, PackState.KERNEL_VERIFIED)
        s = transition_state(s, PackState.RED_TEAMED)
        s = transition_state(s, PackState.PLANNED)  # revision loop allowed
        s = transition_state(s, PackState.KERNEL_VERIFIED)
        s = transition_state(s, PackState.RED_TEAMED)
        s = transition_state(s, PackState.STAGED)
        s = transition_state(s, PackState.PUBLISHED)
        self.assertEqual(s, PackState.PUBLISHED)

        for src, dst in (
            (PackState.PLANNED, PackState.STAGED),
            (PackState.PLANNED, PackState.RED_TEAMED),
            (PackState.PLANNED, PackState.PUBLISHED),
            (PackState.KERNEL_VERIFIED, PackState.STAGED),
            (PackState.KERNEL_VERIFIED, PackState.PUBLISHED),
            (PackState.STAGED, PackState.PLANNED),
            (PackState.PUBLISHED, PackState.STAGED),
            (PackState.REJECTED, PackState.PLANNED),
        ):
            with self.assertRaises(StateTransitionError):
                transition_state(src, dst)

    def test_parse_cut_draft_valid_and_invalid(self):
        raw = json.dumps(
            {
                "rationale": "Split classical compiler into gadget synthesis and generator timing.",
                "children": [
                    {"role": "a", "math_claim": "claim 1", "difficulty": "solid", "statement_hint": "P1"},
                    {"role": "b", "math_claim": "claim 2", "difficulty": "hard", "statement_hint": "P2"},
                ],
                "lean_source": "import PEqualBQP.Defs\n\ntheorem PEqualBQP.Outside.R_end_7_1 : True := by trivial",
            }
        )
        draft = parse_cut_draft(
            raw,
            parent_id="L-end-7",
            slot=1,
            module="PEqualBQP.Outside.R_end_7_1",
            rel_path="lean/PEqualBQP/Outside/R_end_7_1.lean",
            coder_model="gpt-6.3-astra",
            attempt=1,
        )
        self.assertEqual(len(draft.children), 2)
        self.assertTrue(draft.lean_source.endswith("\n"))

        with self.assertRaises(BoundaryParseError):
            parse_cut_draft(
                json.dumps({"rationale": "x", "children": [{"role": "only1"}], "lean_source": "x"}),
                parent_id="L-end-7",
                slot=1,
                module="PEqualBQP.Outside.R_end_7_1",
                rel_path="lean/PEqualBQP/Outside/R_end_7_1.lean",
                coder_model="gpt-6.3-astra",
                attempt=1,
            )

        with self.assertRaises(BoundaryParseError):
            parse_cut_draft(
                "No JSON and no fenced lean block here.",
                parent_id="L-end-7",
                slot=1,
                module="PEqualBQP.Outside.R_end_7_1",
                rel_path="lean/PEqualBQP/Outside/R_end_7_1.lean",
                coder_model="gpt-6.3-astra",
                attempt=1,
            )

    def test_parse_red_team_verdict_fails_closed_on_inconsistency_and_rubric(self):
        inconsistent = json.dumps(
            {
                "decision": "APPROVE",
                "summary": "Looks fine except child 2 is false.",
                "blocking_issues": [],
                "child_risks": [
                    {
                        "index": 1,
                        "verdict": "sound",
                        "value_score": 4,
                        "verifiability_score": 4,
                        "hardness_score": 4,
                        "note": "ok",
                    },
                    {
                        "index": 2,
                        "verdict": "false_or_trivial",
                        "value_score": 4,
                        "verifiability_score": 4,
                        "hardness_score": 4,
                        "note": "fails on empty word",
                    },
                ],
            }
        )
        verdict = parse_red_team_verdict(inconsistent, reviewer_model="claude-opus-4-6")
        self.assertEqual(verdict.decision, "REVISE")
        self.assertTrue(verdict.blocking_issues)

        # Easy child (hardness_score=2 < 4) must downgrade APPROVE -> REVISE
        too_easy = json.dumps(
            {
                "decision": "APPROVE",
                "summary": "Sound but child 2 is routine glue.",
                "blocking_issues": [],
                "child_risks": [
                    {
                        "index": 1,
                        "verdict": "sound",
                        "value_score": 5,
                        "verifiability_score": 5,
                        "hardness_score": 5,
                        "note": "hard theorem",
                    },
                    {
                        "index": 2,
                        "verdict": "sound",
                        "value_score": 4,
                        "verifiability_score": 5,
                        "hardness_score": 2,
                        "note": "trivial wrapper",
                    },
                ],
            }
        )
        v_easy = parse_red_team_verdict(
            too_easy, reviewer_model="claude-opus-4-6", thresholds=RubricThresholds(min_hardness=4)
        )
        self.assertEqual(v_easy.decision, "REVISE")
        self.assertTrue(any("hardness_score=2" in b for b in v_easy.blocking_issues))

        # Low-value or hard-to-verify child must also downgrade APPROVE -> REVISE
        low_val = json.dumps(
            {
                "decision": "APPROVE",
                "summary": "Ad-hoc encoding helper.",
                "blocking_issues": [],
                "child_risks": [
                    {
                        "index": 1,
                        "verdict": "sound",
                        "value_score": 2,
                        "verifiability_score": 3,
                        "hardness_score": 5,
                        "note": "bloated ad-hoc glue",
                    },
                ],
            }
        )
        v_low = parse_red_team_verdict(low_val, reviewer_model="claude-opus-4-6", expected_children=2)
        self.assertEqual(v_low.decision, "REVISE")
        self.assertTrue(any("value_score=2" in b for b in v_low.blocking_issues))
        self.assertTrue(any("verifiability_score=3" in b for b in v_low.blocking_issues))
        self.assertTrue(any("expected 1..2" in b for b in v_low.blocking_issues))

        # Missing numeric rubric scores must fail closed at boundary
        missing_scores = json.dumps(
            {
                "decision": "APPROVE",
                "summary": "Missing scores",
                "blocking_issues": [],
                "child_risks": [{"index": 1, "verdict": "sound", "note": "no scores"}],
            }
        )
        with self.assertRaises(BoundaryParseError):
            parse_red_team_verdict(missing_scores, reviewer_model="claude-opus-4-6")

        with self.assertRaises(BoundaryParseError):
            parse_red_team_verdict('{"decision": "MAYBE", "summary": "hmm"}', reviewer_model="claude")

    def test_heterogeneous_role_enforcement(self):
        codex = RoleEndpoint(role="coder", provider="command", model="gpt-6.3-astra", command=("bash", "fleet/codex-provider.sh"))
        gpt_other = RoleEndpoint(role="reviewer", provider="openai_compatible", model="gpt-5-pro")
        claude = RoleEndpoint(role="reviewer", provider="command", model="claude-opus-4-6", command=("bash", "fleet/claude-provider.sh"))
        gemini = RoleEndpoint(role="reviewer", provider="command", model="Gemini 4 (agy)", command=("bash", "fleet/agy-provider.sh"))

        with self.assertRaises(HeterogeneityError):
            validate_heterogeneous_roles(codex, codex)
        with self.assertRaises(HeterogeneityError):
            validate_heterogeneous_roles(codex, gpt_other)
        self.assertFalse(validate_heterogeneous_roles(codex, codex, allow_same_model=True))
        self.assertTrue(validate_heterogeneous_roles(codex, claude))
        self.assertTrue(validate_heterogeneous_roles(codex, gemini))

        # Ensure unanchored substrings like "o1"/"o4" do not misclassify non-OpenAI models,
        # and distinct open-weights models on openai_compatible can review each other.
        pro1 = RoleEndpoint(role="reviewer", provider="openai_compatible", model="deepseek-pro1")
        qwen = RoleEndpoint(role="coder", provider="openai_compatible", model="qwen-co4-72b")
        self.assertNotEqual(pro1.normalized_identity()[0], "openai")
        self.assertNotEqual(qwen.normalized_identity()[0], "openai")
        self.assertTrue(validate_heterogeneous_roles(codex, pro1))
        self.assertTrue(validate_heterogeneous_roles(qwen, pro1))
        with self.assertRaises(HeterogeneityError):
            validate_heterogeneous_roles(pro1, pro1)

    def test_parse_check_lean_output_rejects_malformed_outputs(self):
        env_sha = frozen.environment(REPO_ROOT)
        unit = get_unit_candidate(REPO_ROOT, "L-sim-6", offline=True)
        for bad_out in (
            "",
            "REJECTED (reduce-waste): child 1 contains S",
            "CHILDREN 2\nCHILD 1 1 = 1\nMANIFEST {}\nACCEPTED (reduce): x",
            "CHILDREN 2\nCHILD 1 1 = 1\nCHILD 3 2 = 2\nMANIFEST {}\nACCEPTED (reduce): x",
            "CHILDREN 2\nCHILD 1 1 = 1\nCHILD 2 2 = 2\nACCEPTED (reduce): x",  # missing MANIFEST
        ):
            ok, _, _, _ = parse_check_lean_output(
                bad_out,
                parent_statement=unit.statement,
                imports=unit.imports,
                environment_sha256=env_sha,
                practice_only=unit.practice_only,
            )
            self.assertFalse(ok, f"expected failure for output: {bad_out!r}")

    def test_parse_check_lean_output_matches_committed_r_sim_6_1_child_ids(self):
        env_sha = frozen.environment(REPO_ROOT)
        c1 = "∀ (x1 : ℕ) (x2 : PEqualBQP.Bits x1), PEqualBQP.IsStabilizerState (PEqualBQP.ket x2)"
        c2 = (
            "∀ (x1 : ℕ) (x2 : PEqualBQP.Amp x1), "
            "(∀ (x3 : PEqualBQP.Bits x1), PEqualBQP.IsStabilizerState (PEqualBQP.ket x3)) → "
            "PEqualBQP.StabRankLE x2 ((2 : ℕ) ^ x1)"
        )
        stdout = "\n".join(
            [
                "CHILDREN 2",
                f"CHILD 1 {c1}",
                f"CHILD 2 {c2}",
                'MANIFEST {"rests_on":[{"module":"PEqualBQP.Outside.R_sim_6_1","sha256":"abc"}],"defs":[]}',
                "ACCEPTED (reduce): PEqualBQP.Outside.R_sim_6_1; axioms [propext]; kernel re-checked 406 constants",
            ]
        )
        unit = get_unit_candidate(REPO_ROOT, "L-sim-6", offline=True)
        ok, status, kids, manifest = parse_check_lean_output(
            stdout,
            parent_statement=unit.statement,
            imports=unit.imports,
            environment_sha256=env_sha,
            practice_only=unit.practice_only,
        )
        self.assertTrue(ok, status)
        self.assertEqual(len(kids), 2)
        self.assertEqual(
            {k.id for k in kids},
            {
                "L-child-0e0ce8f3a922fbda385f79eb5db19f9675bc402408f4b7c91e55e1f61cd4b820",
                "L-child-97a1132d712c89392c1074dfa21aefa7a779ead55a3f18cf7f903d9f83800261",
            },
        )
        self.assertIn("rests_on", manifest)

        # Reject bloated child exceeding max_child_chars compactness cap
        ok_b, status_b, _, _ = parse_check_lean_output(
            stdout,
            parent_statement=unit.statement,
            imports=unit.imports,
            environment_sha256=env_sha,
            practice_only=unit.practice_only,
            max_child_chars=100,
        )
        self.assertFalse(ok_b)
        self.assertIn("verifiability-bloat", status_b)

        # Reject trivial `True` child even if checker accepted it
        trivial_stdout = stdout.replace(c1, "True")
        ok_t, status_t, _, _ = parse_check_lean_output(
            trivial_stdout,
            parent_statement=unit.statement,
            imports=unit.imports,
            environment_sha256=env_sha,
            practice_only=unit.practice_only,
        )
        self.assertFalse(ok_t)
        self.assertIn("trivial", status_t)


class CatalogAndBudgetTests(unittest.TestCase):
    def test_catalog_counts_remote_cuts_and_skips_occupied_slots(self):
        fake_board = {
            "units": [
                {"id": "L-end-7", "status": "open", "price": 160},
                {"id": "L-end-9", "status": "open", "price": 140},
                {
                    "id": "L-child-" + "a" * 64,
                    "program": "reduction",
                    "origins": [
                        {"parent": "L-end-7", "path": "lean/PEqualBQP/Outside/R_end_7_1.lean"},
                        {"parent": "L-end-7", "path": "lean/PEqualBQP/Outside/R_end_7_2.lean"},
                        {"parent": "L-end-7", "path": "lean/PEqualBQP/Outside/R_end_7_3.lean"},
                    ],
                },
            ]
        }
        units = list_reducible_candidates(REPO_ROOT, board=fake_board, program="end")
        by_id = {u.id: u for u in units}
        self.assertEqual(by_id["L-end-7"].existing_cuts, 3)
        self.assertEqual(by_id["L-end-7"].slots_remaining, 0)
        self.assertEqual(next_free_slot(REPO_ROOT, "L-end-7", board=fake_board), 4)
        # Units with remaining slots sort ahead of exhausted units
        self.assertGreater(units[0].slots_remaining, 0)

        hard_only = list_reducible_candidates(REPO_ROOT, board=fake_board, program="end", hard_only=True)
        self.assertTrue(hard_only)
        self.assertTrue(all(u.level in ("hard", "open") for u in hard_only))
        self.assertNotIn("L-end-5", {u.id for u in hard_only})

    def test_budget_ledger_caps_calls(self):
        with tempfile.TemporaryDirectory() as tmp:
            ledger = BudgetLedger(Path(tmp) / "budget.json", max_calls_per_day=1)
            ep = RoleEndpoint(
                role="coder",
                provider="command",
                model="test-cmd",
                command=("python3", "-c", "import sys; sys.stdin.read(); print('ok')"),
            )
            r1 = invoke_role(ep, "hello", ledger=ledger)
            self.assertEqual(r1["text"].strip(), "ok")
            with self.assertRaises(BudgetExceededError):
                invoke_role(ep, "hello again", ledger=ledger)


class PipelineAndPublisherTests(unittest.TestCase):
    def _fake_kernel_accept(self, unit, lean_source: str, child_stmts: tuple[str, ...]) -> KernelVerdict:
        env_sha = frozen.environment(REPO_ROOT)
        kids = tuple(
            FrozenChild(
                index=i,
                id=frozen.child(stmt, list(unit.imports), env_sha, unit.practice_only)["id"],
                statement=stmt,
                base_price=45,
                imports=unit.imports,
                environment=env_sha,
                practice_only=unit.practice_only,
            )
            for i, stmt in enumerate(child_stmts, 1)
        )
        return KernelVerdict(
            accepted=True,
            exit_code=0,
            status_line="ACCEPTED (reduce): test",
            file_sha256=hashlib.sha256(lean_source.encode("utf-8")).hexdigest(),
            environment_sha256=env_sha,
            children=kids,
            manifest={"rests_on": [], "defs": []},
            guard_ok=True,
        )

    def test_repair_then_red_team_revision_then_stage_and_publish(self):
        unit = get_unit_candidate(REPO_ROOT, "L-end-7", offline=True)
        coder_calls = []
        reviewer_calls = []

        def mock_coder(prompt: str) -> str:
            idx = len(coder_calls) + 1
            coder_calls.append(prompt)
            if idx == 1:
                # Fails Lean compilation
                return json.dumps(
                    {
                        "rationale": "Draft 1 (syntax bug)",
                        "children": [
                            {"role": "a", "math_claim": "m1", "difficulty": "solid", "statement_hint": "T1"},
                            {"role": "b", "math_claim": "m2", "difficulty": "solid", "statement_hint": "T2"},
                        ],
                        "lean_source": "BROKEN_LEAN_SOURCE",
                    }
                )
            if idx == 2:
                # Compiles, triggers REVISE from reviewer
                return json.dumps(
                    {
                        "rationale": "Draft 2 (compiles, weak split)",
                        "children": [
                            {"role": "a", "math_claim": "m1", "difficulty": "solid", "statement_hint": "T1"},
                            {"role": "b", "math_claim": "m2", "difficulty": "solid", "statement_hint": "T2"},
                        ],
                        "lean_source": "import PEqualBQP.Defs\n\ntheorem PEqualBQP.Outside.R_end_7_1 : V2 := by trivial",
                    }
                )
            # Revised draft 3
            return json.dumps(
                {
                    "rationale": "Draft 3 (balanced mathematical split)",
                    "children": [
                        {"role": "a", "math_claim": "m1", "difficulty": "solid", "statement_hint": "T1"},
                        {"role": "b", "math_claim": "m2", "difficulty": "solid", "statement_hint": "T2"},
                    ],
                    "lean_source": "import PEqualBQP.Defs\n\ntheorem PEqualBQP.Outside.R_end_7_1 : V3 := by trivial",
                }
            )

        def mock_reviewer(prompt: str) -> str:
            idx = len(reviewer_calls) + 1
            reviewer_calls.append(prompt)
            if idx == 1:
                return json.dumps(
                    {
                        "decision": "REVISE",
                        "summary": "Child 2 leaks empty-word edge case.",
                        "blocking_issues": ["Handle empty word [] explicitly in child 2."],
                        "child_risks": [
                            {
                                "index": 1,
                                "verdict": "sound",
                                "value_score": 4,
                                "verifiability_score": 4,
                                "hardness_score": 4,
                                "note": "good",
                            },
                            {
                                "index": 2,
                                "verdict": "questionable",
                                "value_score": 4,
                                "verifiability_score": 4,
                                "hardness_score": 4,
                                "note": "missing empty word",
                            },
                        ],
                    }
                )
            return json.dumps(
                {
                    "decision": "APPROVE",
                    "summary": "Both children are true, valuable, verifiable, and hard.",
                    "blocking_issues": [],
                    "child_risks": [
                        {
                            "index": 1,
                            "verdict": "sound",
                            "value_score": 5,
                            "verifiability_score": 4,
                            "hardness_score": 5,
                            "note": "verified",
                        },
                        {
                            "index": 2,
                            "verdict": "sound",
                            "value_score": 4,
                            "verifiability_score": 5,
                            "hardness_score": 4,
                            "note": "verified",
                        },
                    ],
                }
            )

        def fake_verifier(repo_root, u, *, module, rel_path, lean_source, **kw):
            if "BROKEN_LEAN_SOURCE" in lean_source:
                return KernelVerdict(
                    accepted=False,
                    exit_code=1,
                    status_line="REJECTED (does-not-compile): syntax error",
                    file_sha256="0" * 64,
                    environment_sha256=frozen.environment(REPO_ROOT),
                    children=(),
                    manifest={},
                    guard_ok=True,
                    stdout="error: unexpected token BROKEN_LEAN_SOURCE",
                )
            return self._fake_kernel_accept(u, lean_source, ("1 = 1", "2 = 2"))

        coder = RoleEndpoint(role="coder", provider="mock", model="gpt-6.3-astra", mock_fn=mock_coder)
        reviewer = RoleEndpoint(role="reviewer", provider="mock", model="claude-opus-4-6", mock_fn=mock_reviewer)

        with tempfile.TemporaryDirectory() as tmp:
            res = run_cut_pipeline(
                REPO_ROOT,
                unit,
                coder=coder,
                reviewer=reviewer,
                out_dir=Path(tmp),
                slot=1,
                verifier_fn=fake_verifier,
            )
            self.assertEqual(res.state, PackState.STAGED, res.error)
            self.assertIsNotNone(res.package)
            self.assertIsNotNone(res.pack_dir)
            self.assertEqual(len(coder_calls), 3)
            self.assertEqual(len(reviewer_calls), 2)
            # Repair diagnostic fed to attempt 2; reviewer critique fed to attempt 3
            self.assertIn("unexpected token BROKEN_LEAN_SOURCE", coder_calls[1])
            self.assertIn("Handle empty word [] explicitly", coder_calls[2])
            self.assertEqual(res.package.repair_rounds, 1)
            self.assertEqual(res.package.revision_rounds, 1)

            # Verify files staged cleanly
            assert res.pack_dir is not None
            self.assertTrue((res.pack_dir / "package.json").is_file())
            self.assertTrue((res.pack_dir / "R_end_7_1.lean").is_file())
            self.assertTrue((res.pack_dir / "REVIEW.md").is_file())
            self.assertTrue((res.pack_dir / "PUBLISH.sh").is_file())

            # verify_staged_pack passes with matching fake verifier
            pkg2, _ = verify_staged_pack(REPO_ROOT, res.pack_dir, verifier_fn=fake_verifier)
            self.assertEqual(pkg2.parent_id, "L-end-7")

            # Dry-run publish passes and emits pbqp.sh commands without mutating anything
            dry = publish_staged_pack(
                REPO_ROOT,
                res.pack_dir,
                desk_url="https://desk.onemorebench.com",
                confirm=False,
                skip_recheck=True,
                offline=True,
            )
            self.assertEqual(dry.mode, "dry_run")
            self.assertEqual(len(dry.commands), 3)

            # Tampering with staged Lean bytes fails integrity check before publish
            (res.pack_dir / "R_end_7_1.lean").write_text("-- tampered\n", encoding="utf-8")
            with self.assertRaises(ValueError):
                publish_staged_pack(
                    REPO_ROOT,
                    res.pack_dir,
                    desk_url="https://desk.onemorebench.com",
                    confirm=False,
                    skip_recheck=True,
                    offline=True,
                )

    def test_real_file_guard_rejects_sorry_and_leaves_zero_repo_dirt(self):
        unit = get_unit_candidate(REPO_ROOT, "L-end-7", offline=True)
        module, rel_path = reduction_paths("L-end-7", 997)
        abs_path = REPO_ROOT / rel_path
        self.assertFalse(abs_path.exists())
        bad_lean = (
            "import PEqualBQP.Defs\n\n"
            f"theorem {module} : True → (1 = 1) → ({unit.statement}) := by\n"
            "  intro _ _\n"
            "  sorry\n"
        )
        verdict = verify_reduction_source(
            REPO_ROOT,
            unit,
            module=module,
            rel_path=rel_path,
            lean_source=bad_lean,
            keep_file=False,
        )
        self.assertFalse(verdict.accepted)
        self.assertFalse(verdict.guard_ok)
        self.assertIn("sorry", verdict.guard_error)
        self.assertFalse(abs_path.exists(), "transient draft file must be cleaned up after failure")

    def test_real_file_guard_rejects_namespace_in_reduction_file(self):
        unit = get_unit_candidate(REPO_ROOT, "L-end-7", offline=True)
        module, rel_path = reduction_paths("L-end-7", 998)
        abs_path = REPO_ROOT / rel_path
        bad_lean = (
            "import PEqualBQP.Defs\n\n"
            f"namespace {module}\n"
            "def helper : Nat := 1\n"
            f"end {module}\n\n"
            f"theorem {module} : True → (1 = 1) → ({unit.statement}) := by\n"
            "  intro _ _\n"
            "  exact fun x hx => hx\n"
        )
        verdict = verify_reduction_source(
            REPO_ROOT,
            unit,
            module=module,
            rel_path=rel_path,
            lean_source=bad_lean,
            keep_file=False,
        )
        self.assertFalse(verdict.accepted)
        self.assertFalse(verdict.guard_ok)
        self.assertIn("reduction file", verdict.guard_error)
        self.assertFalse(abs_path.exists())

    def test_checker_subprocess_timeout_sends_sigterm_before_kill(self):
        import os, sys

        with tempfile.TemporaryDirectory() as tmp:
            marker = Path(tmp) / "sigterm_handled"
            script = (
                "import signal, sys, time\n"
                f"def on_term(*_): open({str(marker)!r}, 'w').write('ok'); sys.exit(0)\n"
                "signal.signal(signal.SIGTERM, on_term)\n"
                "time.sleep(30)\n"
            )
            rc, _, _, timed_out = _run_checker_subprocess(
                [sys.executable, "-c", script],
                cwd=Path(tmp),
                env=dict(os.environ),
                timeout_s=0.8,
            )
            self.assertTrue(timed_out)
            self.assertEqual(rc, 124)
            self.assertTrue(marker.is_file(), "timeout must deliver SIGTERM so check-lean.mjs can clear check.lock")

    def test_publish_confirm_guards_state_path_offline_and_unleased(self):
        import subprocess

        unit = get_unit_candidate(REPO_ROOT, "L-end-7", offline=True)
        lean_src = "import PEqualBQP.Defs\n\ntheorem PEqualBQP.Outside.R_end_7_1 : V := by trivial\n"
        coder = RoleEndpoint(
            role="coder",
            provider="mock",
            model="gpt-6.3-astra",
            mock_fn=lambda _: json.dumps(
                {
                    "rationale": "Clean split",
                    "children": [
                        {"role": "a", "math_claim": "m1", "difficulty": "solid", "statement_hint": "T1"},
                        {"role": "b", "math_claim": "m2", "difficulty": "solid", "statement_hint": "T2"},
                    ],
                    "lean_source": lean_src,
                }
            ),
        )
        reviewer = RoleEndpoint(
            role="reviewer",
            provider="mock",
            model="claude-opus-4-6",
            mock_fn=lambda _: json.dumps(
                {
                    "decision": "APPROVE",
                    "summary": "Sound",
                    "blocking_issues": [],
                    "child_risks": [
                        {
                            "index": 1,
                            "verdict": "sound",
                            "value_score": 4,
                            "verifiability_score": 5,
                            "hardness_score": 4,
                            "note": "ok",
                        },
                        {
                            "index": 2,
                            "verdict": "sound",
                            "value_score": 4,
                            "verifiability_score": 5,
                            "hardness_score": 4,
                            "note": "ok",
                        },
                    ],
                }
            ),
        )
        fake_v = lambda repo_root, u, *, module, rel_path, lean_source, **kw: self._fake_kernel_accept(
            u, lean_source, ("1 = 1", "2 = 2")
        )

        with tempfile.TemporaryDirectory() as tmp:
            fake_repo = Path(tmp) / "repo"
            (fake_repo / "units").mkdir(parents=True)
            (fake_repo / "lean" / "PEqualBQP" / "Outside").mkdir(parents=True)
            (fake_repo / "tools").mkdir(parents=True)
            (fake_repo / "units" / "season-1.json").write_bytes((REPO_ROOT / "units" / "season-1.json").read_bytes())
            pack_root = fake_repo / ".pbqp-packs"

            res = run_cut_pipeline(
                REPO_ROOT,
                unit,
                coder=coder,
                reviewer=reviewer,
                out_dir=pack_root,
                slot=1,
                verifier_fn=fake_v,
            )
            assert res.pack_dir is not None
            # Generated PUBLISH.sh must pass bash -n
            syn = subprocess.run(["bash", "-n", str(res.pack_dir / "PUBLISH.sh")], capture_output=True, text=True)
            self.assertEqual(syn.returncode, 0, syn.stderr)

            # Next free slot skips already-staged slot 1 in pack_root
            self.assertEqual(next_free_slot(REPO_ROOT, "L-end-7", out_dir=pack_root), 2)

            # --offline with --confirm is refused
            with self.assertRaises(ValueError):
                publish_staged_pack(
                    fake_repo,
                    res.pack_dir,
                    desk_url="https://desk.onemorebench.com",
                    confirm=True,
                    offline=True,
                    skip_recheck=True,
                )

            # unleased dry-run includes local take command (1:1 parity with confirm=True)
            dry_unleased = publish_staged_pack(
                fake_repo,
                res.pack_dir,
                desk_url="https://desk.onemorebench.com",
                confirm=False,
                unleased=True,
                offline=True,
                skip_recheck=True,
            )
            self.assertEqual(len(dry_unleased.commands), 3)
            self.assertEqual(dry_unleased.commands[0][:3], ["env", "-u", "PBQP_DESK_URL"])

            # Pre-existing .pbqp-state pointing to another slot is blocked BEFORE take runs
            state_dir = fake_repo / ".pbqp-state"
            state_dir.mkdir(parents=True)
            (state_dir / "L-end-7.json").write_text(
                json.dumps({"mode": "reduce", "file": "lean/PEqualBQP/Outside/R_end_7_2.lean"}),
                encoding="utf-8",
            )
            invoked: list[list[str]] = []
            with self.assertRaises(RuntimeError):
                publish_staged_pack(
                    fake_repo,
                    res.pack_dir,
                    desk_url="https://desk.onemorebench.com",
                    confirm=True,
                    skip_recheck=True,
                    board={"units": [{"id": "L-end-7", "status": "open", "price": 160}]},
                    run_cmd=lambda cmd, **kw: invoked.append(list(cmd)),
                )
            self.assertEqual(invoked, [], "must refuse slot mismatch before invoking take")
            (state_dir / "L-end-7.json").unlink()

            # Happy-path confirm=True copies verified bytes, calls take/check/submit, marks PUBLISHED
            def fake_run(cmd, **kw):
                invoked.append(list(cmd))
                if "take" in cmd:
                    (state_dir / "L-end-7.json").write_text(
                        json.dumps({"mode": "reduce", "file": "lean/PEqualBQP/Outside/R_end_7_1.lean"}),
                        encoding="utf-8",
                    )

            pub = publish_staged_pack(
                fake_repo,
                res.pack_dir,
                desk_url="https://desk.onemorebench.com",
                confirm=True,
                skip_recheck=True,
                board={"units": [{"id": "L-end-7", "status": "open", "price": 160}]},
                run_cmd=fake_run,
            )
            self.assertEqual(pub.mode, "published")
            self.assertEqual(len(invoked), 3)
            self.assertTrue((fake_repo / "lean/PEqualBQP/Outside/R_end_7_1.lean").is_file())
            saved_meta = json.loads((res.pack_dir / "package.json").read_text(encoding="utf-8"))
            self.assertEqual(saved_meta["state"], PackState.PUBLISHED.value)

            # Path traversal in package.json is rejected even when skip_recheck=True
            saved_meta["state"] = PackState.STAGED.value
            saved_meta["rel_path"] = "../../outside.lean"
            (res.pack_dir / "package.json").write_text(json.dumps(saved_meta), encoding="utf-8")
            with self.assertRaises(ValueError):
                publish_staged_pack(
                    fake_repo,
                    res.pack_dir,
                    desk_url="https://desk.onemorebench.com",
                    confirm=False,
                    offline=True,
                    skip_recheck=True,
                )

    def test_pipeline_reject_and_malformed_reviewer_and_claude_bridge_no_tmp_leak(self):
        import os, subprocess

        unit = get_unit_candidate(REPO_ROOT, "L-end-7", offline=True)
        lean_src = "import PEqualBQP.Defs\n\ntheorem PEqualBQP.Outside.R_end_7_1 : V := by trivial\n"
        coder = RoleEndpoint(
            role="coder",
            provider="mock",
            model="gpt-6.3-astra",
            mock_fn=lambda _: json.dumps({"rationale": "r", "lean_source": lean_src}),
        )
        fake_v = lambda repo_root, u, *, module, rel_path, lean_source, **kw: self._fake_kernel_accept(
            u, lean_source, ("1 = 1", "2 = 2")
        )
        with tempfile.TemporaryDirectory() as tmp:
            rejecter = RoleEndpoint(
                role="reviewer",
                provider="mock",
                model="claude-opus-4-6",
                mock_fn=lambda _: json.dumps(
                    {"decision": "REJECT", "summary": "False child 1", "blocking_issues": ["counterexample"]}
                ),
            )
            r_rej = run_cut_pipeline(
                REPO_ROOT, unit, coder=coder, reviewer=rejecter, out_dir=Path(tmp), slot=1, verifier_fn=fake_v
            )
            self.assertEqual(r_rej.state, PackState.REJECTED)
            self.assertIsNone(r_rej.pack_dir)

            broken_rev = RoleEndpoint(
                role="reviewer",
                provider="mock",
                model="claude-opus-4-6",
                mock_fn=lambda _: "not valid json at all",
            )
            r_fail = run_cut_pipeline(
                REPO_ROOT, unit, coder=coder, reviewer=broken_rev, out_dir=Path(tmp), slot=1, verifier_fn=fake_v
            )
            self.assertEqual(r_fail.state, PackState.FAILED)

            # Verify fleet/claude-provider.sh cleans up its mktemp prompt file (no exec trap bypass)
            tmp_probe = Path(tmp) / "probe_tmp"
            tmp_probe.mkdir()
            fake_claude = Path(tmp) / "fake-claude.sh"
            fake_claude.write_text("#!/usr/bin/env bash\ncat\n", encoding="utf-8")
            fake_claude.chmod(0o755)
            env = dict(os.environ, TMPDIR=str(tmp_probe), CLAUDE_BIN=str(fake_claude))
            proc = subprocess.run(
                ["bash", str(REPO_ROOT / "fleet" / "claude-provider.sh")],
                input="hello-claude",
                text=True,
                capture_output=True,
                env=env,
                check=True,
            )
            self.assertEqual(proc.stdout, "hello-claude")
            self.assertEqual(list(tmp_probe.iterdir()), [], "claude-provider.sh leaked temp prompt file")

    def test_real_lean_triviality_probe_catches_trivial_and_passes_hard_children(self):
        stmts = [
            "(1 : ℕ) + 1 = 2",
            "∀ L : PEqualBQP.UniformLanguages.DecisionLanguage, L ∈ PEqualBQP.UniformLanguages.P → L ∈ PEqualBQP.UniformLanguages.P",
            "PEqualBQP.UniformLanguages.UniformNand ⊆ PEqualBQP.UniformLanguages.BQP",
            "∀ n m : ℕ, n + 0 = n → 2 * (n + m) + 1 ≤ 2 * n + 2 * m + 2",
            "True\n∧ False",
            (
                "∀ (x1 : Type) (x2 x3 x4 : x1 → PEqualBQP.UniformLanguages.Word), "
                "PEqualBQP.UniformLanguages.PolyTransduces x2 x3 → "
                "PEqualBQP.UniformLanguages.PolyTransduces x3 x4 → "
                "PEqualBQP.UniformLanguages.PolyTransduces x2 x4"
            ),
        ]
        ran, trivial_idxs, diag = probe_trivial_children(REPO_ROOT, stmts, timeout_s=60.0)
        self.assertTrue(ran, f"expected local Lean 4 probe to run: {diag}")
        self.assertEqual(trivial_idxs, [1, 2, 3, 4], f"unexpected trivial indices: {trivial_idxs} ({diag})")

        # RubricThresholds.from_dict must reject booleans/floats/nulls strictly
        for bad in ({"min_hardness": True}, {"min_value": 4.5}, {"max_child_chars": None}):
            with self.assertRaises(ValueError):
                RubricThresholds.from_dict(bad)

    def test_pipeline_returns_failed_state_on_provider_timeout(self):
        import subprocess

        unit = get_unit_candidate(REPO_ROOT, "L-end-7", offline=True)
        def raise_timeout(_prompt: str) -> str:
            raise subprocess.TimeoutExpired(["codex"], 600.0)

        coder = RoleEndpoint(role="coder", provider="mock", model="gpt-6.3-astra", mock_fn=raise_timeout)
        reviewer = RoleEndpoint(role="reviewer", provider="mock", model="claude-opus-4-6", mock_fn=lambda _: "{}")
        with tempfile.TemporaryDirectory() as tmp:
            res = run_cut_pipeline(
                REPO_ROOT,
                unit,
                coder=coder,
                reviewer=reviewer,
                out_dir=Path(tmp),
                slot=1,
            )
            self.assertEqual(res.state, PackState.FAILED)
            self.assertIn("TimeoutExpired", res.error)
            self.assertIsNone(res.pack_dir)


if __name__ == "__main__":
    unittest.main()
