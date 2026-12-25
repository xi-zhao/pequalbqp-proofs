#!/usr/bin/env python3
"""Validate units/season-1.json DAG integrity and optionally type-check every statement in Lean."""
from __future__ import annotations

import argparse
import json
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
VALID_LEVELS = {"warmup", "solid", "hard", "open"}
VALID_KINDS = {"prove", "refute", "value", "search"}


def check_structure(catalog: dict) -> list[dict]:
    programs = set(catalog.get("programs", {}).keys())
    units = catalog.get("units", [])
    if not isinstance(units, list) or not units:
        raise ValueError("catalog has no units")
    by_id: dict[str, dict] = {}
    for u in units:
        uid = u.get("id")
        if not isinstance(uid, str) or not uid.startswith("L-"):
            raise ValueError(f"invalid unit id: {uid!r}")
        if uid in by_id:
            raise ValueError(f"duplicate unit id: {uid}")
        if u.get("program") not in programs:
            raise ValueError(f"{uid}: unknown program {u.get('program')!r}")
        if u.get("level") not in VALID_LEVELS:
            raise ValueError(f"{uid}: unknown level {u.get('level')!r}")
        if u.get("kind") not in VALID_KINDS:
            raise ValueError(f"{uid}: unknown kind {u.get('kind')!r}")
        if not isinstance(u.get("statement"), str) or not u["statement"].strip():
            raise ValueError(f"{uid}: empty statement")
        if u.get("imports") != ["PEqualBQP.Defs"]:
            raise ValueError(f"{uid}: unexpected imports {u.get('imports')!r}")
        by_id[uid] = u

    # Check depends_on references exist and form a strict DAG (no cycles)
    state: dict[str, int] = {}  # 0=unvisited, 1=visiting, 2=done

    def dfs(uid: str) -> None:
        st = state.get(uid, 0)
        if st == 1:
            raise ValueError(f"cycle detected in depends_on involving {uid}")
        if st == 2:
            return
        state[uid] = 1
        for dep in by_id[uid].get("depends_on", []):
            if dep not in by_id:
                raise ValueError(f"{uid}: depends_on unknown unit {dep!r}")
            dfs(dep)
        state[uid] = 2

    for uid in by_id:
        dfs(uid)
    return units


_LEAN_CHECK_SCRIPT = """import Lean
open Lean

unsafe def main (args : List String) : IO UInt32 := do
  let [jsonPath] := args | do
    IO.eprintln "expected units json path"
    return 2
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let baseEnv ← importModules #[{ module := `PEqualBQP.Defs }] {}
    (trustLevel := 0) (loadExts := true)
  let raw ← IO.FS.readFile jsonPath
  let json ← IO.ofExcept (Json.parse raw)
  let arr ← IO.ofExcept json.getArr?
  let mut failed := false
  for entry in arr do
    let uid ← IO.ofExcept (entry.getObjValAs? String "id")
    let kind ← IO.ofExcept (entry.getObjValAs? String "kind")
    let stmt ← IO.ofExcept (entry.getObjValAs? String "statement")
    let termSrc ← match kind with
      | "prove" | "refute" => pure stmt
      | "value" | "search" => pure s!"∀ (_k : Nat), ({stmt}) _k"
      | _ => throw (IO.userError s!"{uid}: unsupported kind {kind}")
    match Parser.runParserCategory baseEnv `term termSrc uid with
    | .error e =>
      IO.eprintln s!"{uid}: parse error: {e}"
      failed := true
    | .ok _ =>
      let src := "set_option autoImplicit false\\ntheorem PEqualBQPChecker.recorded :\\n(\\n" ++ termSrc ++ "\\n) := sorry\\n"
      let (stmtEnv', msgs) ← Elab.process src baseEnv {} (fileName := uid)
      if msgs.hasErrors then
        IO.eprintln s!"{uid}: elaboration failed"
        for m in msgs.toList do
          if m.severity matches .error then
            IO.eprintln (← m.toString)
        failed := true
      else
        match stmtEnv'.find? `PEqualBQPChecker.recorded with
        | none =>
          IO.eprintln s!"{uid}: missing PEqualBQPChecker.recorded declaration"
          failed := true
        | some rec =>
          let mut missing : Array Name := #[]
          for c in rec.type.getUsedConstantsAsSet do
            if (baseEnv.find? c).isNone then
              missing := missing.push c
          unless missing.isEmpty do
            IO.eprintln s!"{uid}: statement uses auxiliary constants not in PEqualBQP.Defs: {missing.toList}"
            failed := true
  return if failed then 1 else 0
"""


def check_lean_types(units: list[dict]) -> None:
    payload = [{"id": u["id"], "kind": u["kind"], "statement": u["statement"]} for u in units]
    with (
        tempfile.NamedTemporaryFile("w", suffix=".json", encoding="utf-8", delete=False) as jf,
        tempfile.NamedTemporaryFile("w", suffix=".lean", encoding="utf-8", delete=False) as lf,
    ):
        json.dump(payload, jf, ensure_ascii=False)
        json_path = Path(jf.name)
        lf.write(_LEAN_CHECK_SCRIPT)
        script_path = Path(lf.name)
    try:
        res = subprocess.run(
            ["lake", "env", "lean", "--run", str(script_path), str(json_path)],
            cwd=ROOT / "lean",
            capture_output=True,
            text=True,
        )
        if res.returncode != 0:
            raise RuntimeError(f"Lean statement elaboration failed:\n{res.stdout}\n{res.stderr}")
    finally:
        json_path.unlink(missing_ok=True)
        script_path.unlink(missing_ok=True)


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--lean", action="store_true", help="type-check every unit statement in Lean")
    args = parser.parse_args()
    catalog = json.loads((ROOT / "units/season-1.json").read_text(encoding="utf-8"))
    units = check_structure(catalog)
    if args.lean:
        check_lean_types(units)
        print(f"OK: validated {len(units)} units (DAG + Lean 4 type check)")
    else:
        print(f"OK: validated {len(units)} units (DAG structure)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
