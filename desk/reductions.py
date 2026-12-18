"""Derive the bounded research graph from matched Git and kernel observations in merge order."""

from collections import defaultdict
import json
from pathlib import PurePosixPath

from . import frozen

MAX_DEPTH = 6

SCHEMA = """CREATE TABLE IF NOT EXISTS compositions (
 plan TEXT NOT NULL, revision TEXT NOT NULL, run_id INTEGER NOT NULL, proof_sha256 TEXT NOT NULL,
 PRIMARY KEY(plan,revision,run_id,proof_sha256)
);"""


def check_evidence(evidence):
    if not isinstance(evidence, dict) or set(evidence) != {
        "environment",
        "imports",
        "children",
        "statement",
        "practice_only",
    }:
        return False
    kids = evidence["children"]
    return (
        isinstance(evidence["statement"], str)
        and bool(evidence["statement"])
        and type(evidence["practice_only"]) is bool
        and isinstance(evidence["environment"], str)
        and frozen.HEX.fullmatch(evidence["environment"])
        and isinstance(evidence["imports"], list)
        and all(isinstance(i, str) for i in evidence["imports"])
        and isinstance(kids, list)
        and 2 <= len(kids) <= 4
        and all(map(frozen.valid_text, kids))
        and len(set(kids)) == len(kids)
    )


def _parse_handin_children(raw_v):
    if not raw_v:
        return None
    try:
        verdict = json.loads(raw_v) if isinstance(raw_v, str) else raw_v
    except (ValueError, RecursionError):
        return None
    kids_text = verdict.get("children") if isinstance(verdict, dict) else None
    if (
        not isinstance(kids_text, list)
        or not 2 <= len(kids_text) <= 4
        or not all(frozen.valid_text(k) for k in kids_text)
        or len(set(kids_text)) != len(kids_text)
    ):
        return None
    return kids_text


def _direct_sort_ts(is_cut, landed_at, created_at, direct_pr_min):
    if is_cut or (direct_pr_min is not None and landed_at >= direct_pr_min):
        return landed_at
    return created_at


def input_ref(a, m=None):
    if m is None:
        return {
            "pr": None,
            "handin_id": a["id"],
            "path": a["path"],
            "sha256": a["proof_sha256"],
            "unit": a["unit_id"],
            "merge_sha": a["landed_commit_sha"],
        }
    return {k: a[k] for k in ("pr", "head", "base", "path", "sha256", "unit")} | {"merge_sha": m["merge_sha"]}


def module(path):
    return ".".join(PurePosixPath(path).with_suffix("").parts[1:])


def composition(plan, statement):
    name = "C_" + frozen.fingerprint(plan)
    modules = [module(row["path"]) for row in plan["inputs"]]
    imports = "".join(f"import {m}\n" for m in modules)
    source = f"{imports}\ntheorem PEqualBQP.Outside.{name} : ({statement}) :=\n  @{' '.join(modules)}\n"
    return frozen.OUTSIDE + name + ".lean", source.encode()


class Study:
    def __init__(self, pairs, units, env, certificates, *, handin_reductions=(), handin_proofs=()):
        self.children, self.origins, self.ready, self.closed = {}, defaultdict(list), {}, {}
        self.surplus, self.retired = set(), set()
        self.earned, self.admitted, self.archived = set(), {}, {}
        self._units_by_id = dict(units)
        direct, paths, cuts, current = {}, set(), defaultdict(dict), set()
        version_authors = defaultdict(set)
        support, finished_versions = defaultdict(set), {}

        events = []
        direct_pr_min = {}
        for a, m, _ in pairs:
            uid, path = a["unit"], a["path"]
            is_cut = path.startswith(frozen.OUTSIDE + "R_")
            if not is_cut:
                prev = direct_pr_min.get(uid)
                if prev is None or m["merged_at"] < prev:
                    direct_pr_min[uid] = m["merged_at"]
            events.append(
                {
                    "is_handin": False,
                    "key": a["pr"],
                    "uid": uid,
                    "path": path,
                    "cut": is_cut,
                    "actor_id": m["actor_id"],
                    "environment": a.get("environment"),
                    "statement_sha256": a["statement_sha256"],
                    "landing": (m["merged_at"], 0, m["pr"], ""),
                    "sort_key": (m["merged_at"], 0, m["pr"], 0, ""),
                    "ref": input_ref(a, m),
                    "author": dict(pr=m["pr"], actor_id=m["actor_id"], login=m["login"]),
                    "raw": a,
                }
            )
        for is_cut, rows in ((False, handin_proofs), (True, handin_reductions)):
            for h in rows:
                uid = h["unit_id"]
                landed_at = h.get("landed_at") or 0
                sort_ts = _direct_sort_ts(is_cut, landed_at, h["created_at"], direct_pr_min.get(uid))
                events.append(
                    {
                        "is_handin": True,
                        "key": h["id"],
                        "uid": uid,
                        "path": h["path"],
                        "cut": is_cut,
                        "actor_id": h["actor_id"],
                        "environment": h.get("environment") or env,
                        "statement_sha256": h["statement_sha256"],
                        "landing": (landed_at, 1, 0, h["id"]),
                        "sort_key": (sort_ts, 1, landed_at, h["created_at"], h["id"]),
                        "ref": input_ref(h),
                        "author": dict(pr=None, handin_id=h["id"], actor_id=h["actor_id"], login=h["login"]),
                        "raw": h,
                    }
                )

        pending = sorted(events, key=lambda ev: ev["landing"])
        for _ in range(MAX_DEPTH + 1):
            if not pending:
                break
            progressed = False
            remaining = []
            for ev in pending:
                uid, path = ev["uid"], ev["path"]
                if not ev["cut"]:
                    prev = direct.get(uid)
                    if prev is None:
                        paths.add(path)
                        direct[uid] = ev
                    elif ev["sort_key"] < prev["sort_key"]:
                        self.surplus.add(prev["key"])
                        paths.add(path)
                        direct[uid] = ev
                    else:
                        self.surplus.add(ev["key"])
                    progressed = True
                    continue
                if path in paths:
                    self.surplus.add(ev["key"])
                    continue
                if ev["is_handin"]:
                    parent = units.get(uid) or self.children.get(uid)
                    if parent is None:
                        remaining.append(ev)
                        continue
                    if (
                        not parent.get("reductions")
                        or parent.get("kind") != "prove"
                        or frozen.sha(parent["statement"].encode()) != ev["statement_sha256"]
                    ):
                        paths.add(path)
                        continue
                    kids_text = _parse_handin_children(ev["raw"].get("verdict_json"))
                    if kids_text is None:
                        paths.add(path)
                        continue
                    anc = self.ancestors(uid)
                    if anc["depth"] >= MAX_DEPTH:
                        paths.add(path)
                        continue
                    imports = tuple(sorted(set(parent.get("imports") or ("PEqualBQP.Defs",))))
                    practice = bool(parent.get("practice_only"))
                    cut_env = ev["environment"]
                    statement = parent["statement"]
                    kids = [
                        dict(frozen.child(s, imports, cut_env, practice), reductions=True)
                        for s in kids_text
                    ]
                    forbidden_hashes = anc["statement_hashes"] | {ev["statement_sha256"]}
                    forbidden_ids = anc["unit_ids"] | {uid}
                    if any(
                        k["id"] in forbidden_ids or frozen.sha(k["statement"].encode()) in forbidden_hashes
                        for k in kids
                    ):
                        paths.add(path)
                        continue
                    is_current = uid in units and cut_env == env
                    spawn_children = cut_env == env and (uid in units or uid in self.children)
                    sha_hex = ev["raw"]["proof_sha256"]
                else:
                    a = ev["raw"]
                    evidence = a.get("reduction")
                    if not evidence or a["statement_sha256"] != frozen.sha(evidence["statement"].encode()):
                        paths.add(path)
                        continue
                    imports = tuple(sorted(set(evidence["imports"])))
                    practice = evidence["practice_only"]
                    cut_env = evidence["environment"]
                    statement = evidence["statement"]
                    kids = [
                        frozen.child(s, evidence["imports"], cut_env, practice)
                        for s in evidence["children"]
                    ]
                    parent = units.get(uid)
                    is_current = bool(
                        parent
                        and parent.get("reductions")
                        and parent["kind"] == "prove"
                        and parent["statement"] == statement
                        and set(parent["imports"]) == set(evidence["imports"])
                        and env == cut_env
                        and bool(parent.get("practice_only")) == practice
                    )
                    spawn_children = is_current
                    sha_hex = a["sha256"]

                paths.add(path)
                version = (uid, ev["statement_sha256"], cut_env, imports, practice)
                if is_current:
                    current.add(version)
                signature = tuple(sorted(k["id"] for k in kids))
                actor_id = ev["actor_id"]
                if (
                    uid in direct
                    or actor_id in version_authors[version]
                    or signature in cuts[version]
                    or len(cuts[version]) >= 3
                ):
                    self.surplus.add(ev["key"])
                    continue
                ev["statement"] = statement
                cuts[version][signature] = (ev, kids)
                version_authors[version].add(actor_id)
                for k in kids:
                    if ev["is_handin"] and k["id"] in self.admitted:
                        self.admitted[k["id"]] = dict(self.admitted[k["id"]], reductions=True)
                    elif k["id"] not in self.admitted:
                        self.admitted[k["id"]] = k
                    support[k["id"]].add(version)
                    if not spawn_children:
                        continue
                    if ev["is_handin"]:
                        self.children[k["id"]] = dict(k, reductions=True)
                    elif k["id"] not in self.children:
                        self.children[k["id"]] = k
                    self._units_by_id[k["id"]] = self.children[k["id"]]
                    self.origins[k["id"]].append(
                        dict(parent=uid, path=path, sha256=sha_hex, goal=ev["statement_sha256"])
                    )
                progressed = True
            pending = remaining
            if not progressed:
                break

        self.completion = {}
        for version, alternatives in cuts.items():
            uid, goal, epoch, _, _ = version
            if uid in direct:
                finished_versions[version] = direct[uid]["landing"]
            candidates = []
            for cut_ev, kids in alternatives.values():
                inputs = [cut_ev]
                for k in kids:
                    proof_ev = direct.get(k["id"])
                    if (
                        not proof_ev
                        or proof_ev["environment"] != k["environment"]
                        or proof_ev["statement_sha256"] != frozen.sha(k["statement"].encode())
                    ):
                        break
                    inputs.append(proof_ev)
                else:
                    plan = dict(
                        parent=uid,
                        goal=cut_ev["statement_sha256"],
                        environment=epoch,
                        inputs=[ev["ref"] for ev in inputs],
                    )
                    key = frozen.fingerprint(plan)
                    last = max(ev["landing"] for ev in inputs)
                    order = (last, cut_ev["landing"])
                    if uid in direct and direct[uid]["landing"] <= last:
                        continue
                    candidates.append((order, key, plan, inputs))
            for order, key, plan, inputs in sorted(candidates):
                cut_ev = inputs[0]
                proof_hash = frozen.sha(composition(plan, cut_ev["statement"])[1])
                cert = certificates.get((key, proof_hash))
                if cert:
                    self.earned.add(cut_ev["key"])
                    finished_versions[version] = order[0]
                    self.completion[(uid, goal, epoch)] = order[0]
                    record = dict(
                        plan=key,
                        revision=cert["revision"],
                        run_id=cert["run_id"],
                        proof_sha256=proof_hash,
                        **plan,
                        authors=[ev["author"] for ev in inputs],
                    )
                    if version in current:
                        self.closed[uid] = record
                    else:
                        self.archived[key] = record
                    break
                if version in current:
                    self.ready[key] = plan
        self.unneeded_after = {
            uid: max(finished_versions[v] for v in versions)
            for uid, versions in support.items() if versions <= finished_versions.keys()
        }
        for uid, origins in self.origins.items():
            if uid not in direct and all(
                o["parent"] in direct or o["parent"] in self.closed for o in origins
            ):
                self.retired.add(uid)

    def ancestors(self, uid):
        """Return strict ancestor unit IDs, statement SHA-256 hashes, and max hop depth from roots."""
        unit_ids = set()
        statement_hashes = set()
        visiting = {uid}
        depth_memo = {}

        def walk(node_id):
            if node_id in depth_memo:
                return depth_memo[node_id]
            origins = self.origins.get(node_id)
            if not origins:
                depth_memo[node_id] = 0
                return 0
            best = 0
            for o in origins:
                pid = o["parent"]
                unit_ids.add(pid)
                if o.get("goal"):
                    statement_hashes.add(o["goal"])
                parent_unit = self._units_by_id.get(pid)
                if parent_unit and parent_unit.get("statement"):
                    statement_hashes.add(frozen.sha(parent_unit["statement"].encode()))
                if pid not in visiting:
                    visiting.add(pid)
                    d = walk(pid)
                    visiting.remove(pid)
                    if d + 1 > best:
                        best = d + 1
            depth_memo[node_id] = best
            return best

        depth = walk(uid)
        return {
            "unit_ids": unit_ids,
            "statement_hashes": statement_hashes,
            "depth": depth,
        }
