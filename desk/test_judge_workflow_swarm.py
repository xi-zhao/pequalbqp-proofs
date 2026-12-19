"""Regression tests for the bounded 4-slot parallel judge pool in judge-handin.yml.

External contestant swarms must not stall behind a single judge lane, yet every
split-privilege invariant of PR-04 must survive the fan-out:
  * `judge` stays read-only (contents/packages read, zero write tokens, zero App keys);
  * each matrix slot claims under a distinct worker id and uploads a distinct artifact;
  * `land` stays serialized inside `environment: land-by-push`, mints ONE push-scoped
    App token only when >= 1 slot was accepted, lands every accepted slot in a
    deterministic order, keeps going past a single failure, and always revokes the token.
"""

from pathlib import Path
import re
import stat
import subprocess
import tempfile
import textwrap
import unittest

try:  # PyYAML ships with GitHub's ubuntu-24.04 system python; skip structure checks if absent.
    import yaml
except ImportError:  # pragma: no cover - exercised only on minimal interpreters
    yaml = None

ROOT = Path(__file__).resolve().parents[1]
WORKFLOW_PATH = ROOT / ".github" / "workflows" / "judge-handin.yml"
WORKER_PATH = ROOT / ".github" / "scripts" / "judge_worker.py"

RUN_ID = "987654321"
RUN_ATTEMPT = "2"
FAKE_TOKEN = "ghs_" + "T" * 36
SHA_PIN_RE = re.compile(r"^[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+@[0-9a-f]{40}$")


def _workflow_text() -> str:
    return WORKFLOW_PATH.read_text(encoding="utf-8")


def _step_script(step_name: str) -> str:
    """Extract the bash `run: |` body of the named step (text-based; no YAML dependency)."""
    wf = _workflow_text()
    marker = f"- name: {step_name}\n"
    found = wf.count(marker)
    if found != 1:
        raise AssertionError(f"expected exactly one step named {step_name!r}, found {found}")
    block = wf.split(marker, 1)[1]
    block = re.split(r"\n      - (?:name|uses):|\n  [a-z][a-z0-9_-]*:\n", block, maxsplit=1)[0]
    return textwrap.dedent(block.split("run: |\n", 1)[1])


def _write_exe(path: Path, body: str) -> None:
    path.write_text(body, encoding="utf-8")
    path.chmod(path.stat().st_mode | stat.S_IXUSR | stat.S_IXGRP | stat.S_IXOTH)


@unittest.skipIf(yaml is None, "PyYAML unavailable")
class JudgeWorkflowStructureTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.wf = yaml.safe_load(_workflow_text())
        cls.jobs = cls.wf["jobs"]

    def test_yaml_parses_and_top_level_stays_locked_down(self):
        self.assertIsInstance(self.wf, dict)
        self.assertEqual(self.wf["permissions"], {})
        self.assertEqual(self.wf["concurrency"], {"group": "judge-handin", "cancel-in-progress": False})
        self.assertEqual(set(self.jobs), {"judge", "collect", "land"})
        for job_name, job in self.jobs.items():
            for step in job["steps"]:
                if "uses" in step:
                    self.assertRegex(step["uses"], SHA_PIN_RE, f"{job_name}: unpinned action {step['uses']}")

    def test_judge_is_bounded_four_slot_matrix_without_fail_fast(self):
        strategy = self.jobs["judge"]["strategy"]
        self.assertIs(strategy["fail-fast"], False)
        self.assertEqual(strategy["matrix"], {"slot": [1, 2, 3, 4]})
        self.assertLessEqual(strategy.get("max-parallel", 4), 4)
        # Matrix job outputs are last-writer-wins and would hide accepted slots; land must not use them.
        self.assertNotIn("outputs", self.jobs["judge"])

    def test_judge_slots_claim_with_distinct_worker_ids_and_upload_distinct_artifacts(self):
        steps = {s.get("name"): s for s in self.jobs["judge"]["steps"]}
        claim = steps["Claim oldest queued hand-in"]
        worker_id = claim["env"]["JUDGE_WORKER_ID"]
        self.assertEqual(
            worker_id,
            "gh-judge-${{ github.run_id }}-a${{ github.run_attempt }}-s${{ matrix.slot }}",
        )
        self.assertIn('--worker-id "$JUDGE_WORKER_ID"', claim["run"])
        self.assertIn("--lease-s 4200", claim["run"])

        upload = steps["Upload verified hand-in artifact for landing"]
        self.assertEqual(upload["if"], "steps.report.outputs.status == 'accepted'")
        self.assertEqual(
            upload["with"]["name"],
            "accepted-handin-${{ github.run_id }}-${{ github.run_attempt }}-s${{ matrix.slot }}",
        )
        paths = [p.strip() for p in upload["with"]["path"].splitlines() if p.strip()]
        self.assertEqual(
            [p.rsplit("/", 1)[1] for p in paths],
            ["handin.json", "proof.lean", "verdict.json"],
        )
        self.assertEqual(upload["with"]["if-no-files-found"], "error")

        # Simulate every slot: ids and artifact names must be pairwise distinct.
        def render(tmpl, slot):
            return (
                tmpl.replace("${{ github.run_id }}", RUN_ID)
                .replace("${{ github.run_attempt }}", RUN_ATTEMPT)
                .replace("${{ matrix.slot }}", str(slot))
            )

        slots = self.jobs["judge"]["strategy"]["matrix"]["slot"]
        ids = {render(worker_id, s) for s in slots}
        names = {render(upload["with"]["name"], s) for s in slots}
        self.assertEqual(len(ids), len(slots))
        self.assertEqual(len(names), len(slots))

    def test_judge_stays_read_only_with_zero_write_tokens_or_app_keys(self):
        judge = self.jobs["judge"]
        self.assertEqual(judge["permissions"], {"contents": "read", "packages": "read"})
        self.assertNotIn("environment", judge)
        judge_text = yaml.safe_dump(judge)
        for forbidden in ("LAND_APP_ID", "LAND_APP_KEY", "GH_TOKEN", "land-app-token", "write"):
            self.assertNotIn(forbidden, judge_text)
        worker_src = WORKER_PATH.read_text(encoding="utf-8")
        self.assertIn('"--network=none"', worker_src)
        self.assertIn('"--read-only"', worker_src)
        self.assertIn("Require pinned OCI checker image", {s.get("name") for s in judge["steps"]})

    def test_collect_gate_has_no_permissions_or_secrets(self):
        collect = self.jobs["collect"]
        self.assertEqual(collect["needs"], "judge")
        self.assertEqual(collect["permissions"], {})
        self.assertNotIn("environment", collect)
        self.assertNotIn("secrets.", yaml.safe_dump(collect))
        self.assertIn("always()", collect["if"])
        self.assertNotIn("cancelled", collect["if"])
        self.assertIn("needs.judge.result == 'failure'", collect["if"])
        download = next(s for s in collect["steps"] if "download-artifact" in s.get("uses", ""))
        self.assertEqual(
            download["with"]["pattern"],
            "accepted-handin-${{ github.run_id }}-${{ github.run_attempt }}-s*",
        )
        self.assertNotIn("merge-multiple", download["with"])

    def test_land_is_serialized_environment_gated_and_survives_unrelated_slot_failure(self):
        land = self.jobs["land"]
        self.assertEqual(land["needs"], ["judge", "collect"])
        self.assertEqual(land["environment"], "land-by-push")
        self.assertEqual(land["concurrency"], {"group": "land-proof", "cancel-in-progress": False})
        self.assertEqual(land["permissions"], {"contents": "read", "statuses": "write"})
        cond = land["if"]
        self.assertTrue(cond.startswith("always() && "), cond)
        self.assertIn("needs.judge.result != 'cancelled'", cond)
        self.assertIn("needs.collect.result == 'success'", cond)
        self.assertIn("fromJSON(needs.collect.outputs.accepted_count || '0') > 0", cond)
        self.assertIn("vars.PBQP_AUTO_LAND == 'true'", cond)
        self.assertNotIn("needs.judge.outputs", cond)

        names = [s.get("name") or s.get("uses") for s in land["steps"]]
        self.assertEqual(names[0], "Refuse a run from another branch")
        checkout = next(s for s in land["steps"] if "actions/checkout" in s.get("uses", ""))
        self.assertIs(checkout["with"]["persist-credentials"], False)
        self.assertEqual(checkout["with"]["sparse-checkout"], ".github/scripts")

        download = next(s for s in land["steps"] if "download-artifact" in s.get("uses", ""))
        self.assertEqual(
            download["with"]["pattern"],
            "accepted-handin-${{ github.run_id }}-${{ github.run_attempt }}-s*",
        )
        self.assertEqual(download["with"]["path"], "${{ runner.temp }}/accepted-handins")

        mint = land["steps"][-1]
        self.assertEqual(mint["env"]["LAND_TOKEN_SCOPE"], "push")
        script = mint["run"]
        self.assertIn("trap cleanup EXIT", script)
        self.assertIn("--revoke", script)
        self.assertIn("unset LAND_APP_ID LAND_APP_KEY", script)
        self.assertEqual(script.count("node .github/scripts/land-app-token.mjs)"), 1)
        self.assertLess(script.index("nothing to land"), script.index("land-app-token.mjs"))


class LandScriptBehaviourTest(unittest.TestCase):
    """Execute the real `land` bash body against stub `node` / `python3` binaries."""

    def setUp(self):
        self._tmp = tempfile.TemporaryDirectory()
        self.tmp = Path(self._tmp.name)
        self.bin = self.tmp / "bin"
        self.bin.mkdir()
        self.log = self.tmp / "calls.log"
        self.runner_temp = self.tmp / "runner"
        self.runner_temp.mkdir()
        _write_exe(
            self.bin / "node",
            textwrap.dedent(
                f"""\
                #!/bin/bash
                if [ "${{2:-}}" = "--revoke" ]; then
                  tok="$(cat)"
                  echo "revoke $tok" >> "{self.log}"
                  exit 0
                fi
                echo "mint scope=${{LAND_TOKEN_SCOPE:-}} app_id=${{LAND_APP_ID:+set}} app_key=${{LAND_APP_KEY:+set}}" >> "{self.log}"
                printf '%s' "{FAKE_TOKEN}"
                """
            ),
        )
        _write_exe(
            self.bin / "python3",
            textwrap.dedent(
                f"""\
                #!/bin/bash
                handin=""
                prev=""
                for a in "$@"; do
                  if [ "$prev" = "--handin-json" ]; then handin="$a"; fi
                  prev="$a"
                done
                slot="$(basename "$(dirname "$handin")")"
                echo "land $slot gh_token=${{GH_TOKEN:-none}} app_key=${{LAND_APP_KEY:-none}} judge_key=${{PBQP_JUDGE_KEY:+set}} args=$*" >> "{self.log}"
                case " ${{FAIL_SLOTS:-}} " in
                  *" $slot "*) exit 3 ;;
                esac
                exit 0
                """
            ),
        )
        self.script = _step_script("Mint scoped Landing App token, land verified proofs, and revoke token")

    def tearDown(self):
        self._tmp.cleanup()

    def _artifact(self, slot, *, name=None, files=("handin.json", "proof.lean", "verdict.json")):
        d = self.runner_temp / "accepted-handins" / (name or f"accepted-handin-{RUN_ID}-{RUN_ATTEMPT}-s{slot}")
        d.mkdir(parents=True)
        for f in files:
            (d / f).write_text("{}", encoding="utf-8")
        return d

    def _run(self, **extra_env):
        env = {
            "PATH": f"{self.bin}:/usr/bin:/bin",
            "RUNNER_TEMP": str(self.runner_temp),
            "GITHUB_RUN_ID": RUN_ID,
            "GITHUB_RUN_ATTEMPT": RUN_ATTEMPT,
            "LAND_APP_ID": "12345",
            "LAND_APP_KEY": "-----BEGIN PRIVATE KEY-----fake",
            "LAND_TOKEN_SCOPE": "push",
            "PBQP_JUDGE_KEY": "j" * 40,
            "DRY_RUN_LAND": "false",
            "TARGET_BRANCH": "main",
            **extra_env,
        }
        proc = subprocess.run(
            ["bash", "-c", self.script], cwd=self.tmp, env=env, capture_output=True, text=True, timeout=60
        )
        calls = self.log.read_text(encoding="utf-8").splitlines() if self.log.exists() else []
        return proc, calls

    def test_zero_accepted_exits_cleanly_before_minting_any_token(self):
        proc, calls = self._run()  # download-artifact matched nothing: directory absent
        self.assertEqual(proc.returncode, 0, proc.stderr)
        self.assertIn("nothing to land", proc.stdout)
        self.assertEqual(calls, [])

        (self.runner_temp / "accepted-handins").mkdir()  # matched nothing: empty directory
        proc, calls = self._run()
        self.assertEqual(proc.returncode, 0, proc.stderr)
        self.assertEqual(calls, [])

    def test_multiple_accepted_slots_land_in_slot_order_with_one_token_and_revoke(self):
        for slot in (4, 1, 3):
            self._artifact(slot)
        proc, calls = self._run()
        self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
        self.assertEqual(calls[0], "mint scope=push app_id=set app_key=set")
        lands = [c for c in calls if c.startswith("land ")]
        self.assertEqual(
            [c.split()[1] for c in lands],
            [f"accepted-handin-{RUN_ID}-{RUN_ATTEMPT}-s{s}" for s in (1, 3, 4)],
        )
        for c in lands:
            self.assertIn(f"gh_token={FAKE_TOKEN}", c)
            self.assertIn("app_key=none", c)  # App key never reaches the landing worker
            self.assertIn("judge_key=set", c)  # every slot can still report status=landed
            self.assertIn("--branch main", c)
            self.assertNotIn("--dry-run-land", c)
        self.assertEqual(sum(c.startswith("mint") for c in calls), 1)
        self.assertEqual(calls[-1], f"revoke {FAKE_TOKEN}")
        self.assertNotIn(FAKE_TOKEN, proc.stdout.replace(f"::add-mask::{FAKE_TOKEN}", ""))

    def test_one_failing_slot_does_not_strand_others_and_token_is_still_revoked(self):
        for slot in (1, 2, 3):
            self._artifact(slot)
        proc, calls = self._run(FAIL_SLOTS=f"accepted-handin-{RUN_ID}-{RUN_ATTEMPT}-s1")
        self.assertNotEqual(proc.returncode, 0)
        lands = [c.split()[1] for c in calls if c.startswith("land ")]
        self.assertEqual(lands, [f"accepted-handin-{RUN_ID}-{RUN_ATTEMPT}-s{s}" for s in (1, 2, 3)])
        self.assertIn("continuing with remaining slots", proc.stdout)
        self.assertEqual(calls[-1], f"revoke {FAKE_TOKEN}")

    def test_dry_run_lands_every_slot_without_minting(self):
        self._artifact(2)
        self._artifact(1)
        proc, calls = self._run(DRY_RUN_LAND="true")
        self.assertEqual(proc.returncode, 0, proc.stderr)
        self.assertFalse(any(c.startswith(("mint", "revoke")) for c in calls), calls)
        lands = [c for c in calls if c.startswith("land ")]
        self.assertEqual(len(lands), 2)
        for c in lands:
            self.assertIn("--dry-run-land", c)
            self.assertIn("gh_token=none", c)
            self.assertIn("app_key=none", c)

    def test_unexpected_or_incomplete_artifacts_fail_closed_before_minting(self):
        self._artifact(1)
        self._artifact(0, name=f"accepted-handin-{RUN_ID}-1-s2")  # stale attempt
        proc, calls = self._run()
        self.assertNotEqual(proc.returncode, 0)
        self.assertIn("REFUSED", proc.stdout)
        self.assertEqual(calls, [])

        self._tmp.cleanup()
        self.setUp()
        self._artifact(1, files=("handin.json", "proof.lean"))
        proc, calls = self._run()
        self.assertNotEqual(proc.returncode, 0)
        self.assertIn("incomplete", proc.stdout)
        self.assertEqual(calls, [])


class CollectScriptBehaviourTest(unittest.TestCase):
    def test_counts_accepted_artifacts_including_zero(self):
        script = _step_script("Count accepted hand-ins")
        with tempfile.TemporaryDirectory() as td:
            tmp = Path(td)
            out = tmp / "gh_output"
            env = {"PATH": "/usr/bin:/bin", "RUNNER_TEMP": str(tmp), "GITHUB_OUTPUT": str(out)}
            proc = subprocess.run(["bash", "-c", script], env=env, capture_output=True, text=True)
            self.assertEqual(proc.returncode, 0, proc.stderr)
            self.assertEqual(out.read_text(encoding="utf-8").strip(), "accepted_count=0")

            for slot in (1, 3):
                d = tmp / "accepted-handins" / f"accepted-handin-{RUN_ID}-{RUN_ATTEMPT}-s{slot}"
                d.mkdir(parents=True)
                (d / "handin.json").write_text("{}", encoding="utf-8")
            out.unlink()
            proc = subprocess.run(["bash", "-c", script], env=env, capture_output=True, text=True)
            self.assertEqual(proc.returncode, 0, proc.stderr)
            self.assertEqual(out.read_text(encoding="utf-8").strip(), "accepted_count=2")


class AttestedFastForwardLandTest(unittest.TestCase):
    def test_attested_ff_creates_blob_tree_commit_status_and_retries_422(self):
        import importlib.util
        spec = importlib.util.spec_from_file_location("judge_worker_ff_test", WORKER_PATH)
        mod = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(mod)

        calls = []
        patch_calls = 0

        def fake_api(token, path, method="GET", body=None):
            nonlocal patch_calls
            calls.append((token, method, path, body))
            if method == "GET" and path.startswith("repos/o/r/contents/"):
                return 404, {"message": "Not Found"}
            if method == "GET" and path == "repos/o/r/git/ref/heads/main":
                return 200, {"object": {"sha": "1" * 40}}
            if method == "GET" and path == f"repos/o/r/git/commits/{'1' * 40}":
                return 200, {"tree": {"sha": "2" * 40}}
            if method == "POST" and path == "repos/o/r/git/blobs":
                return 201, {"sha": "3" * 40}
            if method == "POST" and path == "repos/o/r/git/trees":
                return 201, {"sha": "4" * 40}
            if method == "POST" and path == "repos/o/r/git/commits":
                return 201, {"sha": "5" * 40}
            if method == "POST" and path == f"repos/o/r/statuses/{'5' * 40}":
                self.assertEqual(token, "gh_actions_attest")
                self.assertEqual(body["context"], "PEqualBQP / Lean kernel")
                self.assertEqual(body["state"], "success")
                return 201, {"state": "success"}
            if method == "PATCH" and path == "repos/o/r/git/refs/heads/main":
                self.assertEqual(token, "gh_lander_app")
                self.assertIs(body["force"], False)
                patch_calls += 1
                if patch_calls == 1:
                    return 422, {"message": "Update is not a fast forward"}
                return 200, {"object": {"sha": "5" * 40}}
            raise AssertionError(f"unexpected call {(method, path)}")

        orig = mod._github_api_call
        orig_sleep = mod.time.sleep
        mod._github_api_call = fake_api
        mod.time.sleep = lambda _s: None
        try:
            sha, mode = mod._land_via_attested_ff(
                token="gh_lander_app",
                attest_token="gh_actions_attest",
                repo="o/r",
                branch="main",
                path="lean/PEqualBQP/Outside/L_fnd_8.lean",
                proof_bytes=b"import PEqualBQP.Defs\n",
                message="Land verified proof L-fnd-8 (hi_test12345678)",
                hid="hi_test12345678",
                unit_id="L-fnd-8",
            )
        finally:
            mod._github_api_call = orig
            mod.time.sleep = orig_sleep

        self.assertEqual(sha, "5" * 40)
        self.assertEqual(mode, "attested_ff")
        self.assertEqual(patch_calls, 2)


if __name__ == "__main__":
    unittest.main()
