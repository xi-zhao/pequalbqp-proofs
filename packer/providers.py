"""Multi-model provider dispatch with strict heterogeneity enforcement and daily budget caps."""

from __future__ import annotations

from dataclasses import dataclass, field
import os
from pathlib import Path
import re
import subprocess
from typing import Any, Callable

from fleet.budget import BudgetCorruptedError, BudgetExceededError, BudgetLedger
from fleet.runner import (
    DEFAULT_MAX_OUTPUT_TOKENS,
    MAX_COMMAND_STDOUT_CHARS,
    PreDispatchError,
    _estimate_input_tokens,
    _run_bounded_command,
    call_provider,
)

MAX_PACKER_COMMAND_STDOUT_BYTES = 131_072


class HeterogeneityError(ValueError):
    """Raised when coder and reviewer collapse onto the same model without explicit override."""


@dataclass(frozen=True)
class RoleEndpoint:
    role: str
    provider: str
    model: str
    command: tuple[str, ...] = ()
    base_url: str = ""
    api_key_env: str = ""
    max_tokens: int = 8192
    timeout_s: float = 300.0
    env: dict[str, str] = field(default_factory=dict)
    response_file: str = ""
    mock_fn: Callable[[str], str] | None = None

    def normalized_identity(self) -> tuple[str, str]:
        """Canonical (family, model) tuple used to enforce heterogeneous review."""
        model_norm = re.sub(r"[^a-z0-9.+-]+", "-", (self.model or "").strip().lower()).strip("-")
        prov = (self.provider or "").strip().lower()
        cmd_text = " ".join(self.command).lower()
        is_openai_model = (
            any(k in model_norm for k in ("gpt", "codex", "astra"))
            or bool(re.search(r"(?:^|-)o[134](?:$|-)", model_norm))
        )
        if is_openai_model or "codex" in cmd_text:
            family = "openai"
        elif "claude" in model_norm or prov == "anthropic" or "claude" in cmd_text:
            family = "anthropic"
        elif "gemini" in model_norm or prov == "gemini" or "agy" in cmd_text:
            family = "google"
        elif prov in ("mock", "file", "openai_compatible"):
            family = f"{prov}:{model_norm}"
        else:
            family = f"{prov or 'unknown'}:{model_norm}"
        return family, model_norm

    @classmethod
    def from_dict(cls, role: str, data: dict[str, Any]) -> RoleEndpoint:
        if not isinstance(data, dict):
            raise ValueError(f"role config for {role!r} must be a JSON object")
        provider = str(data.get("provider") or "").strip()
        model = str(data.get("model") or "").strip()
        if not provider:
            raise ValueError(f"role config for {role!r} missing 'provider'")
        if not model:
            raise ValueError(f"role config for {role!r} missing 'model'")
        cmd = tuple(str(x) for x in (data.get("command") or ()))
        env = {str(k): str(v) for k, v in (data.get("env") or {}).items()}
        return cls(
            role=role,
            provider=provider,
            model=model,
            command=cmd,
            base_url=str(data.get("base_url") or ""),
            api_key_env=str(data.get("api_key_env") or ""),
            max_tokens=max(256, min(32768, int(data.get("max_tokens", 8192)))),
            timeout_s=max(1.0, min(900.0, float(data.get("timeout_s", 300.0)))),
            env=env,
            response_file=str(data.get("response_file") or ""),
        )


def validate_heterogeneous_roles(
    coder: RoleEndpoint,
    reviewer: RoleEndpoint,
    *,
    allow_same_model: bool = False,
) -> bool:
    """Verify coder and reviewer come from distinct model families unless explicitly overridden.

    Returns True when genuinely heterogeneous, False when explicitly allowed same-model.
    """
    c_fam, c_mod = coder.normalized_identity()
    r_fam, r_mod = reviewer.normalized_identity()
    same = (c_mod == r_mod) or (
        c_fam == r_fam and c_fam in ("openai", "anthropic", "google")
    )
    if same and not allow_same_model:
        raise HeterogeneityError(
            f"heterogeneous review required: coder ({coder.model} / {c_fam}) and "
            f"reviewer ({reviewer.model} / {r_fam}) belong to the same model family. "
            "Configure a different reviewer model or pass --allow-same-model explicitly."
        )
    return not same


def _resolve_command(command: tuple[str, ...], repo_root: Path | None) -> list[str]:
    if not command:
        raise PreDispatchError("provider=command requires non-empty command list")
    resolved: list[str] = []
    for idx, part in enumerate(command):
        if repo_root is not None and idx > 0 and not os.path.isabs(part):
            candidate = repo_root / part
            if candidate.exists():
                resolved.append(str(candidate))
                continue
        resolved.append(part)
    return resolved


def _run_command_with_env(
    cmd: list[str],
    prompt: str,
    *,
    env_overrides: dict[str, str],
    max_bytes: int,
    timeout_s: float,
) -> tuple[str, int]:
    if not env_overrides:
        return _run_bounded_command(cmd, prompt, max_bytes=max_bytes, timeout_s=timeout_s)
    # Apply scoped overrides via `env` wrapper so _run_bounded_command keeps process-group isolation.
    env_prefix = ["env", *[f"{k}={v}" for k, v in sorted(env_overrides.items())]]
    return _run_bounded_command(env_prefix + cmd, prompt, max_bytes=max_bytes, timeout_s=timeout_s)


def invoke_role(
    endpoint: RoleEndpoint,
    prompt: str,
    *,
    ledger: BudgetLedger | None = None,
    repo_root: Path | None = None,
) -> dict[str, Any]:
    """Dispatch one bounded, budget-checked model call for a packer role."""
    est_in = _estimate_input_tokens(prompt)
    max_out = endpoint.max_tokens
    reservation = None
    if ledger is not None and endpoint.provider not in ("mock", "file", "none"):
        reservation = ledger.reserve(estimated_input_tokens=est_in, estimated_output_tokens=max_out)

    try:
        if endpoint.provider == "mock":
            if endpoint.mock_fn is None:
                raise PreDispatchError("provider=mock requires mock_fn")
            text = endpoint.mock_fn(prompt)
            reply = {
                "text": text,
                "input_tokens": est_in,
                "output_tokens": max(1, len(text.encode("utf-8")) // 4),
            }
        elif endpoint.provider == "file":
            if not endpoint.response_file:
                raise PreDispatchError("provider=file requires response_file")
            text = Path(endpoint.response_file).read_text(encoding="utf-8")
            reply = {"text": text, "input_tokens": 0, "output_tokens": 0}
        elif endpoint.provider == "command":
            cmd = _resolve_command(endpoint.command, repo_root)
            max_bytes = min(MAX_PACKER_COMMAND_STDOUT_BYTES, max(MAX_COMMAND_STDOUT_CHARS, max_out * 4))
            bounded, nbytes = _run_command_with_env(
                cmd,
                prompt,
                env_overrides=endpoint.env,
                max_bytes=max_bytes,
                timeout_s=endpoint.timeout_s,
            )
            reply = {
                "text": bounded,
                "input_tokens": max(1, len(prompt.encode("utf-8")) // 3),
                "output_tokens": min(max_out, (nbytes + 3) // 4),
            }
        else:
            seat = {
                "provider": endpoint.provider,
                "model": endpoint.model,
                "base_url": endpoint.base_url,
                "api_key_env": endpoint.api_key_env,
                "max_tokens": min(16384, max(DEFAULT_MAX_OUTPUT_TOKENS, max_out)),
            }
            reply = call_provider(seat, prompt)
    except PreDispatchError:
        if ledger is not None and reservation is not None:
            ledger.settle(reservation, 0, 0, succeeded=False)
        raise
    except (subprocess.SubprocessError, OSError):
        # Post-dispatch failure: retain conservative reservation in budget ledger.
        raise

    if ledger is not None and reservation is not None:
        in_tok = reply.get("input_tokens")
        out_tok = reply.get("output_tokens")
        ledger.settle(
            reservation,
            est_in if in_tok is None else in_tok,
            max_out if out_tok is None else out_tok,
            succeeded=True,
        )
    return reply


__all__ = [
    "BudgetCorruptedError",
    "BudgetExceededError",
    "HeterogeneityError",
    "PreDispatchError",
    "RoleEndpoint",
    "invoke_role",
    "validate_heterogeneous_roles",
]
