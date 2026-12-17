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


def input_ref(a, m):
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
    def __init__(self, pairs, units, env, certificates, *, handin_reductions=()):
        self.children, self.origins, self.ready, self.closed = {}, defaultdict(list), {}, {}
        self.surplus, self.retired = set(), set()
        self.earned, self.admitted, self.archived = set(), {}, {}
        self._units_by_id = dict(units)
        direct, paths, cuts, current = {}, set(), defaultdict(dict), set()
        version_authors, version_sigs = defaultdict(set), defaultdict(set)
        support, finished_versions = defaultdict(set), {}
        for a, m, _ in pairs:
            uid, path = a["unit"], a["path"]
            if path in paths:
                continue
            paths.add(path)
            if not path.startswith(frozen.OUTSIDE + "R_"):
                direct[uid] = (a, m)
                continue
            evidence = a.get("reduction")
            if not evidence or a["statement_sha256"] != frozen.sha(evidence["statement"].encode()):
                continue
            version = (
                uid,
                a["statement_sha256"],
                evidence["environment"],
                tuple(sorted(set(evidence['imports']))),
                evidence["practice_only"],
            )
            parent = units.get(uid)
            if (
                parent
                and parent.get("reductions")
                and parent["kind"] == "prove"
                and parent["statement"] == evidence["statement"]
                and set(parent['imports']) == set(evidence['imports'])
                and env == evidence["environment"]
                and bool(parent.get("practice_only")) == evidence["practice_only"]
            ):
                current.add(version)
            kids = [
                frozen.child(s, evidence["imports"], evidence["environment"], evidence["practice_only"])
                for s in evidence["children"]
            ]
            signature = tuple(sorted(k["id"] for k in kids))
            same_author = any(
                previous["actor_id"] == m["actor_id"] for _, previous, _ in cuts[version].values()
            )
            if uid in direct or same_author or signature in cuts[version] or len(cuts[version]) >= 3:
                self.surplus.add(a["pr"])
                continue
            cuts[version][signature] = (a, m, kids)
            version_authors[version].add(m["actor_id"])
            version_sigs[version].add(signature)
            for k in kids:
                self.admitted[k["id"]] = k
                support[k['id']].add(version)
                if version not in current:
                    continue
                self.children[k["id"]] = k
                self._units_by_id[k["id"]] = k
                self.origins[k["id"]].append(
                    dict(parent=uid, path=path, sha256=a["sha256"], goal=a["statement_sha256"])
                )

        # Feed landed direct reduce hand-ins into the dynamic cut DAG (allowing nested cuts up to MAX_DEPTH).
        pending_handins = list(handin_reductions)
        for _ in range(MAX_DEPTH + 1):
            if not pending_handins:
                break
            progressed = False
            remaining = []
            for h in pending_handins:
                uid = h.get("unit_id")
                parent = units.get(uid) or self.children.get(uid)
                if parent is None:
                    remaining.append(h)
                    continue
                if (
                    not parent.get("reductions")
                    or parent.get("kind") != "prove"
                    or frozen.sha(parent["statement"].encode()) != h.get("statement_sha256")
                ):
                    continue
                raw_v = h.get("verdict_json")
                if not raw_v:
                    continue
                try:
                    verdict = json.loads(raw_v) if isinstance(raw_v, str) else raw_v
                except (ValueError, RecursionError):
                    continue
                kids_text = verdict.get("children") if isinstance(verdict, dict) else None
                if (
                    not isinstance(kids_text, list)
                    or not 2 <= len(kids_text) <= 4
                    or not all(frozen.valid_text(k) for k in kids_text)
                    or len(set(kids_text)) != len(kids_text)
                ):
                    continue
                anc = self.ancestors(uid)
                if anc["depth"] >= MAX_DEPTH:
                    continue
                forbidden_hashes = anc["statement_hashes"] | {h["statement_sha256"]}
                forbidden_ids = anc["unit_ids"] | {uid}
                imports = sorted(set(parent.get("imports") or ("PEqualBQP.Defs",)))
                practice = bool(parent.get("practice_only"))
                kids = [
                    dict(frozen.child(s, imports, env, practice), reductions=True)
                    for s in kids_text
                ]
                if any(
                    k["id"] in forbidden_ids or frozen.sha(k["statement"].encode()) in forbidden_hashes
                    for k in kids
                ):
                    continue
                version = (uid, h["statement_sha256"], env, tuple(imports), practice)
                signature = tuple(sorted(k["id"] for k in kids))
                actor_id = h.get("actor_id")
                if (
                    uid in direct
                    or actor_id in version_authors[version]
                    or signature in version_sigs[version]
                    or len(version_sigs[version]) >= 3
                ):
                    continue
                version_authors[version].add(actor_id)
                version_sigs[version].add(signature)
                for k in kids:
                    if k["id"] not in self.admitted:
                        self.admitted[k["id"]] = k
                    else:
                        self.admitted[k["id"]] = dict(self.admitted[k["id"]], reductions=True)
                    support[k["id"]].add(version)
                    self.children[k["id"]] = dict(k, reductions=True)
                    self._units_by_id[k["id"]] = self.children[k["id"]]
                    self.origins[k["id"]].append(
                        dict(
                            parent=uid,
                            path=h["path"],
                            sha256=h["proof_sha256"],
                            goal=h["statement_sha256"],
                        )
                    )
                progressed = True
            pending_handins = remaining
            if not progressed:
                break

        self.completion = {}
        for version, alternatives in cuts.items():
            uid, goal, epoch, _, _ = version
            if uid in direct:
                landed = direct[uid][1]
                finished_versions[version] = (landed['merged_at'], landed['pr'])
            candidates = []
            for cut, merge, kids in alternatives.values():
                inputs = [(cut, merge)]
                for k in kids:
                    proof = direct.get(k["id"])
                    if (
                        not proof
                        or proof[0].get("environment") != k["environment"]
                        or proof[0]["statement_sha256"] != frozen.sha(k["statement"].encode())
                    ):
                        break
                    inputs.append(proof)
                else:
                    plan = dict(
                        parent=uid,
                        goal=cut["statement_sha256"],
                        environment=epoch,
                        inputs=[input_ref(a, m) for a, m in inputs],
                    )
                    key = frozen.fingerprint(plan)
                    last = max((m["merged_at"], m["pr"]) for _, m in inputs)
                    order = (last, merge["merged_at"], merge["pr"])
                    if uid in direct and (direct[uid][1]["merged_at"], direct[uid][1]["pr"]) <= last:
                        continue
                    candidates.append((order, key, plan, inputs))
            for order, key, plan, inputs in sorted(candidates):
                cut = inputs[0][0]
                proof_hash = frozen.sha(composition(plan, cut["reduction"]["statement"])[1])
                cert = certificates.get((key, proof_hash))
                if cert:
                    self.earned.add(cut["pr"])
                    finished_versions[version] = order[0]
                    self.completion[(uid, goal, epoch)] = order[0]
                    record = dict(
                        plan=key,
                        revision=cert["revision"],
                        run_id=cert["run_id"],
                        proof_sha256=proof_hash,
                        **plan,
                        authors=[
                            dict(pr=m["pr"], actor_id=m["actor_id"], login=m["login"]) for _, m in inputs
                        ],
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
