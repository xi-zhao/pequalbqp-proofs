#!/usr/bin/env python3
"""Unit tests for tools/file-guard.py and tools/checker_entry.py (pbqp-verdict/1)."""

from __future__ import annotations

import hashlib
import importlib.util
import json
import os
from pathlib import Path
import shutil
import statistics
import subprocess
import sys
import tempfile
import time
import unittest

ROOT = Path(__file__).resolve().parents[1]
FILE_GUARD_PATH = ROOT / "tools" / "file-guard.py"
CHECKER_ENTRY_PATH = ROOT / "tools" / "checker_entry.py"


def _load_module(name: str, path: Path):
    spec = importlib.util.spec_from_file_location(name, path)
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


VALID_L_FND_9 = (ROOT / "lean" / "PEqualBQP" / "Outside" / "L_fnd_9.lean").read_text(encoding="utf-8")
VALID_R_SIM_6_1 = (ROOT / "lean" / "PEqualBQP" / "Outside" / "R_sim_6_1.lean").read_text(encoding="utf-8")

STUB_CHECK_LEAN_JS = r"""
import { writeFileSync } from 'node:fs';

const [proof, stmt, kind] = process.argv.slice(2);
const tracePath = process.env.STUB_TRACE_FILE;
if (tracePath) {
  writeFileSync(tracePath, JSON.stringify({
    argv: [proof, stmt, kind],
    repoRoot: process.env.PEQUALBQP_REPO_ROOT ?? null,
    home: process.env.HOME ?? null,
  }));
}

const mode = process.env.STUB_MODE || 'accepted';
const delayMs = Number(process.env.STUB_DELAY_MS || '0');
if (delayMs > 0) {
  Atomics.wait(new Int32Array(new SharedArrayBuffer(4)), 0, 0, delayMs);
}

const manifest = JSON.stringify({
  rests_on: [{ module: 'PEqualBQP.Outside.L_fnd_9', sha256: 'a'.repeat(64) }],
  defs: [{ module: 'PEqualBQP.Defs', sha256: 'b'.repeat(64) }],
});

if (mode === 'accepted') {
  console.log(`MANIFEST ${manifest}`);
  console.log(`ACCEPTED (${kind}): PEqualBQP.Outside.L_fnd_9; axioms [propext]; kernel re-checked 1 constants`);
  process.exit(0);
}
if (mode === 'reduce-zero-indexed') {
  console.log('CHILD 0 (1 = 1)');
  console.log('CHILD 1 (2 = 2)');
  console.log('CHILD 2 (3 = 3)');
  console.log(`MANIFEST ${manifest}`);
  console.log('ACCEPTED (reduce): PEqualBQP.Outside.R_sim_6_1; axioms [propext]; kernel re-checked 1 constants');
  process.exit(0);
}
if (mode === 'reduce-one-indexed') {
  console.log('CHILDREN 2');
  console.log('CHILD 1 (True)');
  console.log('CHILD 2 (1 = 1)');
  console.log(`MANIFEST ${manifest}`);
  console.log('ACCEPTED (reduce): PEqualBQP.Outside.R_sim_6_1; axioms [propext]; kernel re-checked 1 constants');
  process.exit(0);
}
if (mode.startsWith('rejected:')) {
  const rawCls = mode.slice('rejected:'.length);
  if (rawCls === 'does-not-compile') {
    console.log('error: ./PEqualBQP/Outside/L_fnd_9.lean:10:2: unknown identifier `nope`');
  }
  console.log(`REJECTED (${rawCls}): simulated rejection for ${rawCls}`);
  process.exit(1);
}
if (mode === 'fault') {
  console.error('CHECKER FAULT: simulated infrastructure fault');
  process.exit(3);
}
if (mode === 'oom') {
  console.error('CHECKER MEMORY: killed by cgroup oom');
  process.exit(137);
}
if (mode === 'bad-manifest') {
  console.log('MANIFEST {not-json');
  console.log(`ACCEPTED (${kind}): PEqualBQP.Outside.L_fnd_9; ok`);
  process.exit(0);
}
if (mode === 'missing-manifest') {
  console.log(`ACCEPTED (${kind}): PEqualBQP.Outside.L_fnd_9; ok`);
  process.exit(0);
}
if (mode === 'reduce-count-mismatch') {
  console.log('CHILDREN 3');
  console.log('CHILD 1 (1 = 1)');
  console.log('CHILD 2 (2 = 2)');
  console.log(`MANIFEST ${manifest}`);
  console.log('ACCEPTED (reduce): PEqualBQP.Outside.R_sim_6_1; ok');
  process.exit(0);
}
console.error(`unknown STUB_MODE=${mode}`);
process.exit(3);
"""


class FileGuardTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.fg = _load_module("test_loaded_file_guard", FILE_GUARD_PATH)

    def test_import_has_no_side_effects(self) -> None:
        proc = subprocess.run(
            [
                sys.executable,
                "-I",
                "-c",
                (
                    "import importlib.util, pathlib; "
                    f"spec = importlib.util.spec_from_file_location('fg', pathlib.Path({str(FILE_GUARD_PATH)!r})); "
                    "mod = importlib.util.module_from_spec(spec); spec.loader.exec_module(mod); "
                    "assert hasattr(mod, 'check_source') and hasattr(mod, 'guard_code')"
                ),
            ],
            capture_output=True,
            text=True,
            check=True,
        )
        self.assertEqual(proc.stdout, "")
        self.assertEqual(proc.stderr, "")

    def test_valid_lean_parity(self) -> None:
        ok, reason = self.fg.check_source(VALID_L_FND_9, "lean/PEqualBQP/Outside/L_fnd_9.lean")
        self.assertTrue(ok, reason)
        self.assertEqual(reason, "OK")
        self.assertEqual(self.fg.guard_code(reason), "ok")

        ok_red, reason_red = self.fg.check_source(VALID_R_SIM_6_1, "lean/PEqualBQP/Outside/R_sim_6_1.lean")
        self.assertTrue(ok_red, reason_red)

        ok_default, reason_default = self.fg.check_source(VALID_L_FND_9)
        self.assertTrue(ok_default, reason_default)

        snippet = "import Mathlib.Tactic.Ring\ntheorem demo : 1 + 1 = 2 := rfl\n"
        ok_snip, reason_snip = self.fg.check_source(snippet)
        self.assertTrue(ok_snip, reason_snip)

        cli = subprocess.run(
            [sys.executable, "-I", str(FILE_GUARD_PATH), str(ROOT / "lean/PEqualBQP/Outside/L_fnd_9.lean"), "PEqualBQP.Defs"],
            capture_output=True,
            text=True,
        )
        self.assertEqual(cli.returncode, 0, cli.stderr)

    def test_cli_no_allowed_imports_matches_trunk(self) -> None:
        cli = subprocess.run(
            [sys.executable, "-I", str(FILE_GUARD_PATH), str(ROOT / "lean/PEqualBQP/Outside/L_fnd_9.lean")],
            capture_output=True,
            text=True,
        )
        self.assertEqual(cli.returncode, 1)
        self.assertIn("REFUSED:", cli.stderr)
        self.assertIn("import PEqualBQP.Defs is not allowed", cli.stderr)

    def test_sorry_axiom_forbidden_imports_and_oversize_parity(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            outside = Path(td) / "lean" / "PEqualBQP" / "Outside"
            outside.mkdir(parents=True)
            tools = Path(td) / "tools"
            tools.mkdir()
            shutil.copy2(FILE_GUARD_PATH, tools / "file-guard.py")

            cases = [
                (
                    "sorry",
                    "import PEqualBQP.Defs\ntheorem PEqualBQP.Outside.L_bad_1 : True := by sorry\n",
                    "sorry",
                    "sorry",
                ),
                (
                    "axiom",
                    "import PEqualBQP.Defs\nnamespace PEqualBQP.Outside.L_bad_2\naxiom cheat : False\nend PEqualBQP.Outside.L_bad_2\ntheorem PEqualBQP.Outside.L_bad_2 : False := PEqualBQP.Outside.L_bad_2.cheat\n",
                    "axiom",
                    "axiom",
                ),
                (
                    "forbidden_import",
                    "import Evil.Hacker\ntheorem PEqualBQP.Outside.L_bad_3 : True := trivial\n",
                    "guard",
                    "not allowed",
                ),
                (
                    "no_theorem",
                    "import PEqualBQP.Defs\nnamespace PEqualBQP.Outside.L_bad_4\ndef helper := 1\nend PEqualBQP.Outside.L_bad_4\n",
                    "no-theorem",
                    "no theorem",
                ),
            ]
            for idx, (label, src, expected_code, substr) in enumerate(cases, start=1):
                with self.subTest(case=label):
                    rel = f"lean/PEqualBQP/Outside/L_bad_{idx}.lean"
                    fpath = Path(td) / rel
                    fpath.write_text(src, encoding="utf-8")

                    ok, reason = self.fg.check_source(src, rel)
                    self.assertFalse(ok)
                    self.assertIn(substr, reason)
                    self.assertEqual(self.fg.guard_code(reason), expected_code)

                    cli = subprocess.run(
                        [sys.executable, "-I", str(tools / "file-guard.py"), str(fpath), "PEqualBQP.Defs"],
                        capture_output=True,
                        text=True,
                    )
                    self.assertEqual(cli.returncode, 1)
                    self.assertIn("REFUSED:", cli.stderr)
                    self.assertIn(substr, cli.stderr)

            oversize = "import PEqualBQP.Defs\ntheorem PEqualBQP.Outside.L_big_1 : True := by\n" + ("  -- " + "a" * 100 + "\n") * 5500
            self.assertGreater(len(oversize.encode("utf-8")), 512 * 1024)
            ok_big, reason_big = self.fg.check_source(oversize, "lean/PEqualBQP/Outside/L_big_1.lean")
            self.assertFalse(ok_big)
            self.assertIn("512 KiB", reason_big)
            self.assertEqual(self.fg.guard_code(reason_big), "too-big")

            big_file = outside / "L_big_1.lean"
            big_file.write_text(oversize, encoding="utf-8")
            cli_big = subprocess.run(
                [sys.executable, "-I", str(tools / "file-guard.py"), str(big_file), "PEqualBQP.Defs"],
                capture_output=True,
                text=True,
            )
            self.assertEqual(cli_big.returncode, 1)
            self.assertIn("512 KiB", cli_big.stderr)

    def test_check_source_p95_under_5ms(self) -> None:
        # Warm up once, then measure N=50 runs in-process.
        self.fg.check_source(VALID_L_FND_9, "lean/PEqualBQP/Outside/L_fnd_9.lean")
        samples_ms: list[float] = []
        for _ in range(50):
            t0 = time.perf_counter()
            ok, reason = self.fg.check_source(VALID_L_FND_9, "lean/PEqualBQP/Outside/L_fnd_9.lean")
            elapsed_ms = (time.perf_counter() - t0) * 1000.0
            self.assertTrue(ok, reason)
            samples_ms.append(elapsed_ms)

        ordered = sorted(samples_ms)
        p50 = statistics.median(ordered)
        p95 = ordered[int(0.95 * len(ordered)) - 1]
        print(f"[perf] check_source N=50 p50={p50:.3f}ms p95={p95:.3f}ms", file=sys.stderr)
        in_ci = bool(__import__("os").environ.get("CI"))
        self.assertLess(p95, 25.0 if in_ci else 5.0, f"p95 {p95:.3f}ms exceeded ceiling")


class CheckerEntryTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.entry = _load_module("test_loaded_checker_entry", CHECKER_ENTRY_PATH)

    def setUp(self) -> None:
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.root = Path(self.tmp.name) / "repo"
        (self.root / "tools").mkdir(parents=True)
        (self.root / "lean" / "PEqualBQP" / "Outside").mkdir(parents=True)
        (self.root / "lean" / "PEqualBQP" / "Defs").mkdir(parents=True)
        (self.root / "lean" / "lean-toolchain").write_text("leanprover/lean4:v4.36.0\n", encoding="utf-8")
        (self.root / "lean" / "lakefile.toml").write_text('name = "pequalbqp"\n', encoding="utf-8")
        (self.root / "lean" / "lake-manifest.json").write_text("{}\n", encoding="utf-8")
        (self.root / "lean" / "PEqualBQP" / "Defs.lean").write_text("-- defs\n", encoding="utf-8")

        shutil.copy2(FILE_GUARD_PATH, self.root / "tools" / "file-guard.py")
        shutil.copy2(CHECKER_ENTRY_PATH, self.root / "tools" / "checker_entry.py")
        (self.root / "tools" / "check-lean.mjs").write_text(STUB_CHECK_LEAN_JS, encoding="utf-8")

        self.proof = self.root / "lean" / "PEqualBQP" / "Outside" / "L_fnd_9.lean"
        self.proof.write_text(VALID_L_FND_9, encoding="utf-8")
        self.stmt = Path(self.tmp.name) / "statement.txt"
        self.stmt.write_text("True", encoding="utf-8")
        self.trace = Path(self.tmp.name) / "stub_trace.json"

    def _run_cli(
        self,
        proof: Path,
        stmt: Path,
        kind: str | None = "check",
        *,
        stub_mode: str = "accepted",
        extra_args: list[str] | None = None,
        extra_env: dict[str, str] | None = None,
    ) -> tuple[int, dict]:
        env = {
            **os.environ,
            "STUB_MODE": stub_mode,
            "STUB_TRACE_FILE": str(self.trace),
        }
        if extra_env:
            env.update(extra_env)
        cmd = [sys.executable, "-I", str(self.root / "tools" / "checker_entry.py"), str(proof), str(stmt)]
        if kind is not None:
            cmd.append(kind)
        if extra_args:
            cmd.extend(extra_args)
        proc = subprocess.run(cmd, capture_output=True, text=True, env=env)
        lines = proc.stdout.splitlines()
        self.assertEqual(len(lines), 1, f"expected 1 JSON line on stdout, got {lines!r}; stderr={proc.stderr!r}")
        payload = json.loads(lines[0])
        self._assert_verdict_shape(payload, proof, stmt)
        return proc.returncode, payload

    def _assert_verdict_shape(self, payload: dict, proof: Path, stmt: Path) -> None:
        expected_keys = {
            "schema",
            "verdict",
            "kind",
            "proof_sha256",
            "statement_sha256",
            "fingerprint",
            "reason_code",
            "manifest",
            "children",
            "fact",
            "fix",
        }
        self.assertEqual(set(payload.keys()), expected_keys)
        self.assertEqual(payload["schema"], "pbqp-verdict/1")
        self.assertIn(payload["verdict"], ("accepted", "rejected", "fault"))
        self.assertIn(payload["kind"], ("check", "refute", "reduce"))
        self.assertRegex(payload["fingerprint"], r"^[0-9a-f]{64}$")
        self.assertIsInstance(payload["children"], list)
        self.assertIsInstance(payload["fact"], str)
        self.assertTrue(payload["fact"])
        self.assertIsInstance(payload["fix"], str)
        if proof.is_file():
            self.assertEqual(payload["proof_sha256"], hashlib.sha256(proof.read_bytes()).hexdigest())
        if stmt.is_file():
            self.assertEqual(payload["statement_sha256"], hashlib.sha256(stmt.read_bytes()).hexdigest())

    def test_timeout_constants_match_opengoat(self) -> None:
        self.assertEqual(self.entry.TIMEOUT_BY_KIND["check"], 1800)
        self.assertEqual(self.entry.TIMEOUT_BY_KIND["refute"], 1800)
        self.assertEqual(self.entry.TIMEOUT_BY_KIND["reduce"], 3600)

    def test_accepted_check_and_refute_and_repo_root(self) -> None:
        other_repo = Path(self.tmp.name) / "other_repo"
        (other_repo / "lean").mkdir(parents=True)
        rc, payload = self._run_cli(
            self.proof,
            self.stmt,
            "refute",
            stub_mode="accepted",
            extra_args=["--repo-root", str(other_repo)],
        )
        self.assertEqual(rc, 0)
        self.assertEqual(payload["verdict"], "accepted")
        self.assertEqual(payload["kind"], "refute")
        self.assertIsNone(payload["reason_code"])
        self.assertEqual(payload["children"], [])
        self.assertEqual(payload["fix"], "")
        self.assertIsInstance(payload["manifest"], dict)
        trace = json.loads(self.trace.read_text(encoding="utf-8"))
        self.assertEqual(trace["argv"], [str(self.proof), str(self.stmt), "refute"])
        self.assertEqual(trace["repoRoot"], str(other_repo.resolve()))

        # Default kind when omitted is check
        rc2, payload2 = self._run_cli(self.proof, self.stmt, None, stub_mode="accepted")
        self.assertEqual(rc2, 0)
        self.assertEqual(payload2["kind"], "check")

    def test_reduce_with_children_zero_and_one_indexed_and_manifest(self) -> None:
        red_proof = self.root / "lean" / "PEqualBQP" / "Outside" / "R_sim_6_1.lean"
        red_proof.write_text(VALID_R_SIM_6_1, encoding="utf-8")

        for mode, expected_children in [
            ("reduce-zero-indexed", ["(1 = 1)", "(2 = 2)", "(3 = 3)"]),
            ("reduce-one-indexed", ["(True)", "(1 = 1)"]),
        ]:
            with self.subTest(mode=mode):
                rc, payload = self._run_cli(red_proof, self.stmt, "reduce", stub_mode=mode)
                self.assertEqual(rc, 0)
                self.assertEqual(payload["verdict"], "accepted")
                self.assertEqual(payload["kind"], "reduce")
                self.assertIsNone(payload["reason_code"])
                self.assertEqual(payload["children"], expected_children)
                self.assertIsInstance(payload["manifest"], dict)
                self.assertIn("rests_on", payload["manifest"])
                self.assertIn("defs", payload["manifest"])

    def test_rejected_all_truth3_canonical_classes(self) -> None:
        seen_classes: set[str] = set()

        # 1. guard preflight (stub must not even be called)
        guard_proof = self.root / "lean" / "PEqualBQP" / "Outside" / "L_guard_bad.lean"
        guard_proof.write_text("import Evil.Pkg\ntheorem PEqualBQP.Outside.L_guard_bad : True := trivial\n", encoding="utf-8")
        if self.trace.exists():
            self.trace.unlink()
        rc, p_guard = self._run_cli(guard_proof, self.stmt, "check")
        self.assertEqual(rc, 1)
        self.assertEqual(p_guard["verdict"], "rejected")
        self.assertEqual(p_guard["reason_code"], "guard")
        self.assertFalse(self.trace.exists(), "guard rejection should happen before check-lean.mjs")
        seen_classes.add("guard")

        # 2. too-big preflight
        big_proof = self.root / "lean" / "PEqualBQP" / "Outside" / "L_big_bad.lean"
        big_proof.write_text(VALID_L_FND_9 + "\n" + ("-- pad\n" * 90000), encoding="utf-8")
        self.assertGreater(big_proof.stat().st_size, 512 * 1024)
        rc, p_big = self._run_cli(big_proof, self.stmt, "check")
        self.assertEqual(rc, 1)
        self.assertEqual(p_big["verdict"], "rejected")
        self.assertEqual(p_big["reason_code"], "too-big")
        self.assertFalse(self.trace.exists(), "too-big rejection should happen before check-lean.mjs")
        seen_classes.add("too-big")

        # 3. timeout via bounded run_check()
        prev_delay = os.environ.get("STUB_DELAY_MS")
        os.environ["STUB_DELAY_MS"] = "2000"
        try:
            v_to, rc_to = self.entry.run_check(
                self.proof,
                self.stmt,
                "check",
                checker_root=self.root,
                timeout_s=0.15,
            )
        finally:
            if prev_delay is None:
                os.environ.pop("STUB_DELAY_MS", None)
            else:
                os.environ["STUB_DELAY_MS"] = prev_delay
        self.assertEqual(rc_to, 1)
        self.assertEqual(v_to["verdict"], "rejected")
        self.assertEqual(v_to["reason_code"], "timeout")
        self.assertTrue(v_to["fix"])
        seen_classes.add("timeout")

        # 4. Remaining TRUTH 3 classes emitted by check-lean.mjs / CheckLemma.lean
        raw_to_canonical = [
            ("no-theorem", "no-theorem"),
            ("statement", "statement"),
            ("reduce-conclusion", "statement"),
            ("sorry", "sorry"),
            ("axiom", "axiom"),
            ("kernel", "kernel"),
            ("does-not-compile", "kernel"),
            ("redeclares", "kernel"),
            ("defs-root", "kernel"),
            ("reduce-child", "reduce-child"),
            ("reduce-shape", "reduce-child"),
            ("reduce-extra", "reduce-child"),
            ("reduce-waste", "reduce-waste"),
            ("not-a-project-module", "not-a-project-module"),
        ]
        for raw_cls, expected in raw_to_canonical:
            with self.subTest(raw_cls=raw_cls):
                rc, payload = self._run_cli(
                    self.proof,
                    self.stmt,
                    "reduce" if raw_cls.startswith("reduce-") else "check",
                    stub_mode=f"rejected:{raw_cls}",
                )
                self.assertEqual(rc, 1)
                self.assertEqual(payload["verdict"], "rejected")
                self.assertEqual(payload["reason_code"], expected)
                self.assertIsNone(payload["manifest"])
                self.assertEqual(payload["children"], [])
                self.assertTrue(payload["fix"])
                seen_classes.add(expected)

        self.assertEqual(seen_classes, set(self.entry.CANONICAL_REJECTION_CLASSES))

    def test_fault_modes(self) -> None:
        for mode in ("fault", "oom", "bad-manifest", "missing-manifest"):
            with self.subTest(mode=mode):
                rc, payload = self._run_cli(self.proof, self.stmt, "check", stub_mode=mode)
                self.assertEqual(rc, 3)
                self.assertEqual(payload["verdict"], "fault")
                self.assertIsNone(payload["reason_code"])
                self.assertIsNone(payload["manifest"])
                self.assertTrue(payload["fix"])

        rc_mismatch, p_mismatch = self._run_cli(self.proof, self.stmt, "reduce", stub_mode="reduce-count-mismatch")
        self.assertEqual(rc_mismatch, 3)
        self.assertEqual(p_mismatch["verdict"], "fault")

        rc_missing, p_missing = self._run_cli(self.root / "missing.lean", self.stmt, "check")
        self.assertEqual(rc_missing, 3)
        self.assertEqual(p_missing["verdict"], "fault")

    def test_read_only_repo_stages_mounted_proof_in_tmp(self) -> None:
        work = Path(self.tmp.name) / "work"
        work.mkdir()
        mounted_proof = work / "proof.lean"
        mounted_proof.write_text(VALID_L_FND_9, encoding="utf-8")
        mounted_proof.chmod(0o444)
        self.stmt.chmod(0o444)

        lean_dir = self.root / "lean"
        for dp, _, fns in os.walk(lean_dir):
            for fn in fns:
                os.chmod(os.path.join(dp, fn), 0o444)
        for dp, _, _ in os.walk(lean_dir, topdown=False):
            os.chmod(dp, 0o555)
        try:
            rc, payload = self._run_cli(mounted_proof, self.stmt, "check", stub_mode="accepted")
            self.assertEqual(rc, 0)
            self.assertEqual(payload["verdict"], "accepted")
            trace = json.loads(self.trace.read_text(encoding="utf-8"))
            staged_root = Path(trace["repoRoot"])
            staged_proof = Path(trace["argv"][0])
            self.assertNotEqual(staged_root, self.root)
            self.assertTrue(staged_proof.as_posix().endswith("/lean/PEqualBQP/Outside/L_fnd_9.lean"))
            self.assertFalse(staged_root.exists(), "tmp staging directory should be cleaned up on exit")
        finally:
            for dp, _, fns in os.walk(lean_dir):
                os.chmod(dp, 0o755)
                for fn in fns:
                    os.chmod(os.path.join(dp, fn), 0o644)


if __name__ == "__main__":
    unittest.main()
