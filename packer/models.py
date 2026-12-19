"""Domain models, explicit pack state machine, and fail-closed boundary parsers."""

from __future__ import annotations

from dataclasses import asdict, dataclass
from enum import StrEnum
import json
import re
from typing import Any, Literal

CHILD_BASE_PRICE = 45
MAX_CUTS_PER_PARENT = 3
MIN_CHILDREN_PER_CUT = 2
MAX_CHILDREN_PER_CUT = 4
DEFAULT_MAX_CHILD_CHARS = 1200
CHECKLEMMA_MAX_CHILD_CHARS = 2000


@dataclass(frozen=True)
class RubricThresholds:
    """3-axis benchmark quality bar: valuable, easy to verify, and hard to solve."""

    min_value: int = 4
    min_verifiability: int = 4
    min_hardness: int = 4
    max_child_chars: int = DEFAULT_MAX_CHILD_CHARS

    def __post_init__(self) -> None:
        for name in ("min_value", "min_verifiability", "min_hardness"):
            val = getattr(self, name)
            if type(val) is not int or not (1 <= val <= 5):
                raise ValueError(f"rubric threshold {name} must be an integer in 1..5, got {val!r}")
        if type(self.max_child_chars) is not int or not (
            100 <= self.max_child_chars <= CHECKLEMMA_MAX_CHILD_CHARS
        ):
            raise ValueError(
                f"max_child_chars must be an integer in 100..{CHECKLEMMA_MAX_CHILD_CHARS}, "
                f"got {self.max_child_chars!r}"
            )

    def to_dict(self) -> dict[str, int]:
        return asdict(self)

    @classmethod
    def from_dict(cls, data: dict[str, Any] | None) -> RubricThresholds:
        if not data:
            return cls()
        if not isinstance(data, dict):
            raise ValueError("rubric config must be a JSON object")
        return cls(
            min_value=data["min_value"] if "min_value" in data else 4,
            min_verifiability=data["min_verifiability"] if "min_verifiability" in data else 4,
            min_hardness=data["min_hardness"] if "min_hardness" in data else 4,
            max_child_chars=data["max_child_chars"] if "max_child_chars" in data else DEFAULT_MAX_CHILD_CHARS,
        )


class PackState(StrEnum):
    PLANNED = "PLANNED"
    RED_TEAMED = "RED_TEAMED"
    KERNEL_VERIFIED = "KERNEL_VERIFIED"
    STAGED = "STAGED"
    PUBLISHED = "PUBLISHED"
    REJECTED = "REJECTED"
    FAILED = "FAILED"


VALID_TRANSITIONS: dict[PackState, frozenset[PackState]] = {
    PackState.PLANNED: frozenset({PackState.KERNEL_VERIFIED, PackState.FAILED}),
    PackState.KERNEL_VERIFIED: frozenset({PackState.RED_TEAMED, PackState.FAILED}),
    PackState.RED_TEAMED: frozenset(
        {PackState.PLANNED, PackState.STAGED, PackState.REJECTED, PackState.FAILED}
    ),
    PackState.STAGED: frozenset({PackState.PUBLISHED, PackState.FAILED}),
    PackState.PUBLISHED: frozenset(),
    PackState.REJECTED: frozenset(),
    PackState.FAILED: frozenset(),
}


class StateTransitionError(RuntimeError):
    """Raised when attempting an illegal pack lifecycle transition."""


class BoundaryParseError(ValueError):
    """Raised when an external LLM or tool response violates the expected contract."""


def transition_state(current: PackState, target: PackState) -> PackState:
    allowed = VALID_TRANSITIONS.get(current, frozenset())
    if target not in allowed:
        raise StateTransitionError(
            f"illegal pack transition {current.value} -> {target.value} "
            f"(allowed: {sorted(s.value for s in allowed)})"
        )
    return target


@dataclass(frozen=True)
class UnitCandidate:
    id: str
    program: str
    level: str
    kind: str
    statement: str
    imports: tuple[str, ...]
    context: str
    sketch: str
    status: str
    price: int
    practice_only: bool
    existing_cuts: int
    slots_remaining: int
    local_slots_used: tuple[int, ...]

    def to_dict(self) -> dict[str, Any]:
        return asdict(self)


@dataclass(frozen=True)
class ChildDraft:
    role: str
    math_claim: str
    difficulty: str
    statement_hint: str

    def to_dict(self) -> dict[str, Any]:
        return asdict(self)


@dataclass(frozen=True)
class CutDraft:
    parent_id: str
    slot: int
    module: str
    rel_path: str
    rationale: str
    children: tuple[ChildDraft, ...]
    lean_source: str
    coder_model: str
    attempt: int

    def to_dict(self) -> dict[str, Any]:
        return asdict(self)


@dataclass(frozen=True)
class ChildRisk:
    index: int
    verdict: Literal["sound", "questionable", "false_or_trivial"]
    note: str
    value_score: int = 0
    verifiability_score: int = 0
    hardness_score: int = 0

    def to_dict(self) -> dict[str, Any]:
        return asdict(self)


@dataclass(frozen=True)
class RedTeamVerdict:
    decision: Literal["APPROVE", "REVISE", "REJECT"]
    reviewer_model: str
    summary: str
    blocking_issues: tuple[str, ...]
    child_risks: tuple[ChildRisk, ...]
    raw_text: str = ""

    def to_dict(self) -> dict[str, Any]:
        data = asdict(self)
        data.pop("raw_text", None)
        return data

    @classmethod
    def from_dict(cls, data: dict[str, Any]) -> RedTeamVerdict:
        risks = tuple(
            ChildRisk(
                index=int(r["index"]),
                verdict=r["verdict"],
                note=str(r["note"]),
                value_score=int(r.get("value_score", 0)),
                verifiability_score=int(r.get("verifiability_score", 0)),
                hardness_score=int(r.get("hardness_score", 0)),
            )
            for r in (data.get("child_risks") or ())
        )
        return cls(
            decision=data["decision"],
            reviewer_model=str(data["reviewer_model"]),
            summary=str(data["summary"]),
            blocking_issues=tuple(str(x) for x in (data.get("blocking_issues") or ())),
            child_risks=risks,
            raw_text="",
        )


@dataclass(frozen=True)
class FrozenChild:
    index: int
    id: str
    statement: str
    base_price: int
    imports: tuple[str, ...]
    environment: str
    practice_only: bool

    def to_dict(self) -> dict[str, Any]:
        return asdict(self)

    @classmethod
    def from_dict(cls, data: dict[str, Any]) -> FrozenChild:
        return cls(
            index=int(data["index"]),
            id=str(data["id"]),
            statement=str(data["statement"]),
            base_price=int(data["base_price"]),
            imports=tuple(str(x) for x in data["imports"]),
            environment=str(data["environment"]),
            practice_only=bool(data["practice_only"]),
        )


@dataclass(frozen=True)
class KernelVerdict:
    accepted: bool
    exit_code: int
    status_line: str
    file_sha256: str
    environment_sha256: str
    children: tuple[FrozenChild, ...]
    manifest: dict[str, Any]
    guard_ok: bool
    guard_error: str = ""
    stdout: str = ""
    stderr: str = ""

    def to_dict(self) -> dict[str, Any]:
        return {
            "accepted": self.accepted,
            "exit_code": self.exit_code,
            "status_line": self.status_line,
            "file_sha256": self.file_sha256,
            "environment_sha256": self.environment_sha256,
            "children": [c.to_dict() for c in self.children],
            "manifest": self.manifest,
            "guard_ok": self.guard_ok,
            "guard_error": self.guard_error,
        }

    @classmethod
    def from_dict(cls, data: dict[str, Any]) -> KernelVerdict:
        return cls(
            accepted=bool(data["accepted"]),
            exit_code=int(data["exit_code"]),
            status_line=str(data["status_line"]),
            file_sha256=str(data["file_sha256"]),
            environment_sha256=str(data["environment_sha256"]),
            children=tuple(FrozenChild.from_dict(c) for c in (data.get("children") or ())),
            manifest=dict(data.get("manifest") or {}),
            guard_ok=bool(data["guard_ok"]),
            guard_error=str(data.get("guard_error", "")),
        )


@dataclass(frozen=True)
class CutPackage:
    schema: str
    state: PackState
    created_at: str
    parent_id: str
    parent_program: str
    parent_level: str
    parent_price: int
    parent_statement: str
    parent_imports: tuple[str, ...]
    practice_only: bool
    slot: int
    module: str
    rel_path: str
    file_sha256: str
    coder_model: str
    reviewer_model: str
    heterogeneous_review: bool
    rationale: str
    red_team: RedTeamVerdict
    kernel: KernelVerdict
    revision_rounds: int
    repair_rounds: int

    def to_dict(self) -> dict[str, Any]:
        return {
            "schema": self.schema,
            "state": self.state.value,
            "created_at": self.created_at,
            "parent_id": self.parent_id,
            "parent_program": self.parent_program,
            "parent_level": self.parent_level,
            "parent_price": self.parent_price,
            "parent_statement": self.parent_statement,
            "parent_imports": list(self.parent_imports),
            "practice_only": self.practice_only,
            "slot": self.slot,
            "module": self.module,
            "rel_path": self.rel_path,
            "file_sha256": self.file_sha256,
            "coder_model": self.coder_model,
            "reviewer_model": self.reviewer_model,
            "heterogeneous_review": self.heterogeneous_review,
            "rationale": self.rationale,
            "red_team": self.red_team.to_dict(),
            "kernel": self.kernel.to_dict(),
            "revision_rounds": self.revision_rounds,
            "repair_rounds": self.repair_rounds,
        }

    @classmethod
    def from_dict(cls, data: dict[str, Any]) -> CutPackage:
        return cls(
            schema=str(data["schema"]),
            state=PackState(data["state"]),
            created_at=str(data["created_at"]),
            parent_id=str(data["parent_id"]),
            parent_program=str(data["parent_program"]),
            parent_level=str(data["parent_level"]),
            parent_price=int(data["parent_price"]),
            parent_statement=str(data["parent_statement"]),
            parent_imports=tuple(str(x) for x in data["parent_imports"]),
            practice_only=bool(data["practice_only"]),
            slot=int(data["slot"]),
            module=str(data["module"]),
            rel_path=str(data["rel_path"]),
            file_sha256=str(data["file_sha256"]),
            coder_model=str(data["coder_model"]),
            reviewer_model=str(data["reviewer_model"]),
            heterogeneous_review=bool(data["heterogeneous_review"]),
            rationale=str(data["rationale"]),
            red_team=RedTeamVerdict.from_dict(data["red_team"]),
            kernel=KernelVerdict.from_dict(data["kernel"]),
            revision_rounds=int(data.get("revision_rounds", 0)),
            repair_rounds=int(data.get("repair_rounds", 0)),
        )


_FENCED_JSON_RE = re.compile(r"```(?:json)?\s*\n(.*?)\n```", re.DOTALL | re.IGNORECASE)
_FENCED_LEAN_RE = re.compile(r"```lean4?\s*\n(.*?)\n```", re.DOTALL | re.IGNORECASE)


def extract_json_object(raw_text: str) -> dict[str, Any]:
    """Parse a JSON object from raw text, a fenced JSON block, or a balanced brace span."""
    if not isinstance(raw_text, str) or not raw_text.strip():
        raise BoundaryParseError("empty response; expected JSON object")
    stripped = raw_text.strip()
    try:
        parsed = json.loads(stripped)
        if isinstance(parsed, dict):
            return parsed
    except json.JSONDecodeError:
        pass

    for match in _FENCED_JSON_RE.finditer(stripped):
        candidate = match.group(1).strip()
        try:
            parsed = json.loads(candidate)
            if isinstance(parsed, dict):
                return parsed
        except json.JSONDecodeError:
            continue

    decoder = json.JSONDecoder()
    idx = 0
    while True:
        start = stripped.find("{", idx)
        if start < 0:
            break
        try:
            parsed, _ = decoder.raw_decode(stripped[start:])
            if isinstance(parsed, dict):
                return parsed
        except json.JSONDecodeError:
            pass
        idx = start + 1

    raise BoundaryParseError("could not locate a valid JSON object in model output")


def _normalize_lean_source(source: str) -> str:
    text = source.replace("\r\n", "\n").replace("\r", "\n").strip()
    if not text:
        raise BoundaryParseError("lean_source is empty")
    return text + "\n"


def parse_cut_draft(
    raw_text: str,
    *,
    parent_id: str,
    slot: int,
    module: str,
    rel_path: str,
    coder_model: str,
    attempt: int,
) -> CutDraft:
    """Strictly parse a coder response into a CutDraft."""
    try:
        obj = extract_json_object(raw_text)
    except BoundaryParseError:
        match = _FENCED_LEAN_RE.search(raw_text or "")
        if not match:
            raise
        lean_source = _normalize_lean_source(match.group(1))
        if f"theorem {module}" not in lean_source:
            raise BoundaryParseError(f"fenced Lean block missing `theorem {module}`")
        return CutDraft(
            parent_id=parent_id,
            slot=slot,
            module=module,
            rel_path=rel_path,
            rationale="Parsed from fenced Lean block.",
            children=(),
            lean_source=lean_source,
            coder_model=coder_model,
            attempt=attempt,
        )

    lean_raw = obj.get("lean_source")
    if not isinstance(lean_raw, str) or not lean_raw.strip():
        raise BoundaryParseError("coder JSON missing non-empty string field 'lean_source'")
    lean_source = _normalize_lean_source(lean_raw)

    rationale = obj.get("rationale")
    if not isinstance(rationale, str) or not rationale.strip():
        raise BoundaryParseError("coder JSON missing non-empty string field 'rationale'")

    children_raw = obj.get("children")
    children: list[ChildDraft] = []
    if children_raw is not None:
        if not isinstance(children_raw, list) or not (
            MIN_CHILDREN_PER_CUT <= len(children_raw) <= MAX_CHILDREN_PER_CUT
        ):
            raise BoundaryParseError(
                f"coder JSON 'children' must contain {MIN_CHILDREN_PER_CUT}..{MAX_CHILDREN_PER_CUT} items"
            )
        for item in children_raw:
            if not isinstance(item, dict):
                raise BoundaryParseError("each entry in 'children' must be an object")
            children.append(
                ChildDraft(
                    role=str(item.get("role", "")).strip() or "subgoal",
                    math_claim=str(item.get("math_claim", "")).strip(),
                    difficulty=str(item.get("difficulty", "solid")).strip() or "solid",
                    statement_hint=str(item.get("statement_hint", "")).strip(),
                )
            )

    return CutDraft(
        parent_id=parent_id,
        slot=slot,
        module=module,
        rel_path=rel_path,
        rationale=rationale.strip(),
        children=tuple(children),
        lean_source=lean_source,
        coder_model=coder_model,
        attempt=attempt,
    )


def _parse_score_1_5(item: dict[str, Any], field: str, child_idx: int) -> int:
    val = item.get(field)
    if type(val) is not int or not (1 <= val <= 5):
        raise BoundaryParseError(
            f"child_risks[{child_idx}].{field} must be an integer in 1..5 (got {val!r})"
        )
    return val


def parse_red_team_verdict(
    raw_text: str,
    *,
    reviewer_model: str,
    thresholds: RubricThresholds | None = None,
    expected_children: int | None = None,
) -> RedTeamVerdict:
    """Strictly parse a Red-Team reviewer response, failing closed on ambiguity or rubric shortfalls."""
    bar = thresholds or RubricThresholds()
    obj = extract_json_object(raw_text)
    decision = obj.get("decision")
    if decision not in ("APPROVE", "REVISE", "REJECT"):
        raise BoundaryParseError(
            f"reviewer JSON 'decision' must be APPROVE, REVISE, or REJECT (got {decision!r})"
        )
    summary = obj.get("summary")
    if not isinstance(summary, str) or not summary.strip():
        raise BoundaryParseError("reviewer JSON missing non-empty string field 'summary'")

    raw_issues = obj.get("blocking_issues", [])
    if not isinstance(raw_issues, list) or not all(isinstance(x, str) for x in raw_issues):
        raise BoundaryParseError("reviewer JSON 'blocking_issues' must be a list of strings")
    blocking = [x.strip() for x in raw_issues if x.strip()]

    raw_risks = obj.get("child_risks", [])
    if not isinstance(raw_risks, list):
        raise BoundaryParseError("reviewer JSON 'child_risks' must be a list")
    risks: list[ChildRisk] = []
    seen_indices: set[int] = set()
    for pos, item in enumerate(raw_risks, 1):
        if not isinstance(item, dict):
            raise BoundaryParseError("each item in 'child_risks' must be an object")
        idx = item.get("index", pos)
        if type(idx) is not int or idx < 1 or idx > MAX_CHILDREN_PER_CUT:
            raise BoundaryParseError(f"invalid child_risks index: {idx!r}")
        if idx in seen_indices:
            raise BoundaryParseError(f"duplicate child_risks index: {idx}")
        seen_indices.add(idx)
        verdict = item.get("verdict")
        if verdict not in ("sound", "questionable", "false_or_trivial"):
            raise BoundaryParseError(
                f"child_risks[{idx}].verdict must be sound|questionable|false_or_trivial (got {verdict!r})"
            )
        value_score = _parse_score_1_5(item, "value_score", idx)
        verifiability_score = _parse_score_1_5(item, "verifiability_score", idx)
        hardness_score = _parse_score_1_5(item, "hardness_score", idx)
        note = str(item.get("note", "")).strip()
        risks.append(
            ChildRisk(
                index=idx,
                verdict=verdict,
                note=note,
                value_score=value_score,
                verifiability_score=verifiability_score,
                hardness_score=hardness_score,
            )
        )

    # Fail-closed rubric gate: APPROVE requires complete per-child scoring, sound verdict,
    # and meeting the 3-axis quality bar (valuable, easy to verify, hard to solve).
    if decision == "APPROVE":
        if not risks:
            blocking.append("Reviewer returned APPROVE without per-child 3-axis rubric scores.")
        elif expected_children is not None and seen_indices != set(range(1, expected_children + 1)):
            blocking.append(
                f"Reviewer scored child indices {sorted(seen_indices)}, expected 1..{expected_children}."
            )
        for r in risks:
            if r.verdict != "sound":
                blocking.append(
                    f"Child {r.index} marked {r.verdict!r}; APPROVE requires every child to be 'sound'."
                )
            if r.value_score < bar.min_value:
                blocking.append(
                    f"Child {r.index} value_score={r.value_score} < min_value={bar.min_value}: "
                    "insufficient standalone scientific/reusable value."
                )
            if r.verifiability_score < bar.min_verifiability:
                blocking.append(
                    f"Child {r.index} verifiability_score={r.verifiability_score} < "
                    f"min_verifiability={bar.min_verifiability}: statement is too bloated or hard to verify."
                )
            if r.hardness_score < bar.min_hardness:
                blocking.append(
                    f"Child {r.index} hardness_score={r.hardness_score} < min_hardness={bar.min_hardness}: "
                    "child is too easy/trivial; subproblems must be hard to prove or solve."
                )
        if blocking:
            decision = "REVISE"

    if decision in ("REVISE", "REJECT") and not blocking:
        blocking.append(summary.strip())

    return RedTeamVerdict(
        decision=decision,
        reviewer_model=reviewer_model,
        summary=summary.strip(),
        blocking_issues=tuple(blocking),
        child_risks=tuple(risks),
        raw_text=raw_text,
    )
