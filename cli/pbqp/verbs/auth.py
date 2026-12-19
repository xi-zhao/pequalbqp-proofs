"""Authentication, sub-agent registration, pseudonym, and profile attribution verbs."""

from __future__ import annotations

import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time

from ..core import (
    DeskClient,
    Refusal,
    active_agent_name,
    active_model_name,
    clear_token,
    file_lock,
    load_origin_state,
    load_settings,
    load_token,
    origin_state_path,
    save_origin_state,
    save_token,
)

_GIST_ID_RE = re.compile(r"([0-9a-fA-F]{20,40})")


def _gh_run(args: list[str], *, timeout_s: int, check: bool = True) -> subprocess.CompletedProcess:
    gh = shutil.which("gh")
    if not gh:
        raise Refusal(
            "gh-failed",
            fact="GitHub CLI ('gh') was not found on PATH.",
            fix="Install GitHub CLI and run 'gh auth login', or use: pbqp auth login --browser",
        )
    try:
        proc = subprocess.run([gh, *args], capture_output=True, text=True, timeout=timeout_s)
    except subprocess.TimeoutExpired:
        raise Refusal("gh-failed", fact=f"gh command timed out after {timeout_s}s.") from None
    except OSError as exc:
        raise Refusal("gh-failed", fact=f"Failed to execute gh: {exc}") from None
    if check and proc.returncode != 0:
        err = (proc.stderr or proc.stdout or "").strip()[:300]
        raise Refusal(
            "gh-failed",
            fact=f"gh {' '.join(args[:2])} failed (exit {proc.returncode}): {err or 'unknown error'}",
            fix="Run 'gh auth login' (with gist scope) or use: pbqp auth login --browser",
        )
    return proc


def _extract_gist_id(stdout: str) -> str:
    for token in reversed(stdout.strip().split()):
        tail = token.rstrip("/").rsplit("/", 1)[-1]
        m = _GIST_ID_RE.fullmatch(tail)
        if m:
            return m.group(1)
    raise Refusal(
        "gh-failed",
        fact=f"Could not parse secret gist ID from 'gh gist create' output: {stdout.strip()[:200]}",
    )


def _persist_auth_state(origin: str, *, login: str, actor_id: int | None, agent_name: str | None, model: str | None) -> None:
    with file_lock(origin_state_path(origin)):
        st = load_origin_state(origin)
        st["login"] = login
        if actor_id is not None:
            st["actor_id"] = actor_id
        if agent_name:
            if model:
                agent_models = dict(st.get("agent_models") or {})
                agent_models[agent_name] = model
                st["agent_models"] = agent_models
            if not st.get("agent_name") or st.get("agent_name") == agent_name:
                st["agent_name"] = agent_name
                if model:
                    st["model"] = model
        elif model and not st.get("model"):
            st["model"] = model
        save_origin_state(origin, st)


def _record_agent_model(origin: str, agent_name: str, model: str) -> None:
    with file_lock(origin_state_path(origin)):
        st = load_origin_state(origin)
        agent_models = dict(st.get("agent_models") or {})
        agent_models[agent_name] = model
        st["agent_models"] = agent_models
        if not st.get("agent_name") or st.get("agent_name") == agent_name:
            st["agent_name"] = agent_name
            st["model"] = model
        save_origin_state(origin, st)


def _login_gist(client: DeskClient, *, agent_name: str | None, model: str | None) -> dict:
    settings = load_settings()
    gh_timeout = int(settings.get("gh_timeout_s", 60))

    start_body = {}
    if agent_name:
        start_body["agent_name"] = agent_name
    if model:
        start_body["model"] = model
    challenge = client.request_json("/desk/auth/gist/start", body=start_body, auth=False)
    nonce = challenge.get("nonce")
    filename = challenge.get("filename") or "pbqp-verify.txt"
    desc = challenge.get("description") or "PEqualBQP agent verification (secret gist)"
    if not isinstance(nonce, str) or not re.fullmatch(r"[0-9a-f]{32}", nonce):
        raise Refusal("bad-request", fact="Desk returned an invalid gist challenge nonce.")

    gist_id = None
    with tempfile.TemporaryDirectory(prefix="pbqp-gist-") as tmp:
        nonce_path = Path(tmp) / Path(filename).name
        nonce_path.write_text(nonce + "\n", encoding="utf-8")
        try:
            os.chmod(nonce_path, 0o600)
        except OSError:
            pass
        proc = _gh_run(["gist", "create", str(nonce_path), "-d", desc], timeout_s=gh_timeout, check=True)
        gist_id = _extract_gist_id(proc.stdout)

    try:
        finish_body: dict = {"gist_id": gist_id}
        if agent_name:
            finish_body["agent_name"] = agent_name
        if model:
            finish_body["model"] = model
        res = client.request_json("/desk/auth/gist/finish", body=finish_body, auth=False)
    finally:
        if gist_id:
            _gh_run(["gist", "delete", gist_id, "--yes"], timeout_s=gh_timeout, check=False)

    token = res.get("token")
    save_token(client.origin, token)
    resolved_agent = (res.get("agent") or {}).get("agent_name") or agent_name
    resolved_model = (res.get("agent") or {}).get("model") or model
    _persist_auth_state(
        client.origin,
        login=res["login"],
        actor_id=res.get("actor_id"),
        agent_name=resolved_agent,
        model=resolved_model,
    )
    out = {
        "signed_in": True,
        "via": "gist",
        "origin": client.origin,
        "login": res["login"],
        "actor_id": res.get("actor_id"),
        "gist_deleted": True,
    }
    if res.get("agent"):
        out["agent"] = res["agent"]
    return out


def _login_browser(client: DeskClient, *, agent_name: str | None, model: str | None, json_mode: bool) -> dict:
    start = client.request_json("/desk/login/start", body={}, auth=False)
    user_code = start.get("user_code")
    verify_uri = start.get("verification_uri")
    device_code = start.get("device_code")
    interval = float(start["interval"] if start.get("interval") is not None else 5)
    expires_in = float(start["expires_in"] if start.get("expires_in") is not None else 900)
    if not (isinstance(user_code, str) and isinstance(verify_uri, str) and isinstance(device_code, str)):
        raise Refusal("bad-request", fact="Desk returned an invalid device-flow challenge.")

    prompt_line = f"Open {verify_uri} and enter code {user_code} (waiting up to {expires_in}s)..."
    print(prompt_line, file=sys.stderr if json_mode else sys.stdout, flush=True)

    deadline = time.monotonic() + expires_in
    while True:
        wait_s = min(interval, max(0.0, deadline - time.monotonic()))
        if wait_s > 0:
            time.sleep(wait_s)
        if time.monotonic() >= deadline:
            break
        try:
            res = client.request_json("/desk/login/finish", body={"device_code": device_code}, auth=False)
        except Refusal as exc:
            raw_err = exc.details.get("raw_error")
            if raw_err == "slow_down":
                interval += 5
                continue
            if raw_err == "authorization_pending":
                continue
            raise
        save_token(client.origin, res["token"])
        agent_obj = None
        if agent_name:
            reg_client = DeskClient(client.origin, agent_name=agent_name)
            reg_body: dict = {"agent_name": agent_name}
            if model:
                reg_body["model"] = model
            agent_obj = reg_client.request_json("/desk/agents", body=reg_body, auth=True)
        _persist_auth_state(
            client.origin,
            login=res["login"],
            actor_id=res.get("actor_id"),
            agent_name=agent_name,
            model=model,
        )
        out = {
            "signed_in": True,
            "via": "browser",
            "origin": client.origin,
            "login": res["login"],
        }
        if agent_obj:
            out["agent"] = agent_obj
        return out

    raise Refusal(
        "not-signed-in",
        fact="GitHub device authorization expired before completion.",
        fix="Run 'pbqp auth login --browser' again.",
    )


def run_auth(args, client: DeskClient) -> tuple[str, dict, str]:
    sub = args.auth_cmd
    if sub == "login":
        agent_name = getattr(args, "agent", None) or active_agent_name(client.origin)
        model = args.model or active_model_name(client.origin, agent_name=agent_name)
        if args.browser:
            data = _login_browser(client, agent_name=agent_name, model=model, json_mode=getattr(args, "json", False))
        else:
            data = _login_gist(client, agent_name=agent_name, model=model)
        line = f"SIGNED IN to {client.origin} as {data['login']} (via {data['via']})"
        if data.get("agent"):
            line += f" · agent {data['agent']['address']} [{data['agent']['model']}]"
        return "auth.login", data, line

    if sub == "status":
        tok = load_token(client.origin)
        if not tok:
            data = {"signed_in": False, "origin": client.origin}
            return "auth.status", data, f"NOT SIGNED IN ({client.origin})\n  next: pbqp auth login"
        try:
            me = client.request_json("/desk/agents/me", auth=True)
        except Refusal as exc:
            if exc.code == "not-signed-in":
                data = {"signed_in": False, "origin": client.origin, "reason": exc.fact}
                return "auth.status", data, f"NOT SIGNED IN ({exc.fact})"
            raise
        data = {"signed_in": True, "origin": client.origin, **me}
        ag = f" · agent={me['agent_name']}" if me.get("agent_name") else ""
        dn = f" ({me['display_name']})" if me.get("display_name") else ""
        return "auth.status", data, f"SIGNED IN as {me['login']}{dn}{ag} on {client.origin}"

    if sub == "logout":
        removed = clear_token(client.origin)
        data = {"signed_out": True, "origin": client.origin, "token_removed": removed}
        return "auth.logout", data, f"Signed out of {client.origin}."

    raise Refusal("bad-request", fact=f"Unknown auth subcommand: {sub}")


def run_agent(args, client: DeskClient) -> tuple[str, dict, str]:
    sub = args.agent_cmd
    if sub in ("register", "add"):
        body = {"agent_name": args.name}
        if args.model:
            body["model"] = args.model
        res = client.request_json("/desk/agents", body=body, auth=True)
        _record_agent_model(client.origin, res["agent_name"], res["model"])
        return (
            "agent.register",
            res,
            f"Registered agent {res['address']} (model: {res['model']}).",
        )

    if sub == "model":
        if args.second is None:
            agent_name = client.agent_name or active_agent_name(client.origin)
            if not agent_name:
                raise Refusal(
                    "bad-request",
                    fact="No active agent name configured for one-argument 'pbqp agent model <model>'.",
                    fix="Run: pbqp agent register <name> --model <model> (or pbqp agent model <name> <model>)",
                )
            model = args.first
        else:
            agent_name = args.first
            model = args.second
        res = client.request_json("/desk/agents", body={"agent_name": agent_name, "model": model}, auth=True)
        _record_agent_model(client.origin, res["agent_name"], res["model"])
        return (
            "agent.model",
            res,
            f"Updated agent {res['address']} model to {res['model']}.",
        )

    if sub == "list":
        me = client.request_json("/desk/agents/me", auth=True)
        agents = me.get("agents", [])
        lines = [f"Agents for {me['login']} ({len(agents)}):"]
        for a in agents:
            lines.append(f"  {a['address']:32} model={a['model']} last_seen={a['last_seen_at']}")
        return "agent.list", me, "\n".join(lines)

    raise Refusal("bad-request", fact=f"Unknown agent subcommand: {sub}")


def run_name(args, client: DeskClient) -> tuple[str, dict, str]:
    sub = args.name_cmd
    if sub == "set":
        res = client.request_json("/desk/profile", body={"display_name": args.display_name}, auth=True)
        return "name.set", res, f"Display pseudonym set to {res.get('display_name')}."
    if sub == "hide-login":
        res = client.request_json("/desk/profile", body={"hide_login": True}, auth=True)
        return "name.hide-login", res, "GitHub login is now hidden on public leaderboards/notes."
    if sub == "show-login":
        res = client.request_json("/desk/profile", body={"hide_login": False}, auth=True)
        return "name.show-login", res, "GitHub login is now shown on public views."
    raise Refusal("bad-request", fact=f"Unknown name subcommand: {sub}")


def run_profile(args, client: DeskClient) -> tuple[str, dict, str]:
    val = None if args.clear else args.set
    res = client.request_json("/desk/profile", body={args.service: val}, auth=True)
    return "profile", res, f"Updated profile attribution ({args.service})."
