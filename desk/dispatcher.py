"""Non-blocking GitHub Actions workflow_dispatch trigger and queue nudger for direct hand-ins.

Standard library only. Fail-open: never delays or breaks POST /desk/handin when
unconfigured or when GitHub is unreachable, and never logs or leaks dispatch tokens.
"""

from __future__ import annotations

from contextlib import closing
import http.client
import json
import logging
import os
from pathlib import Path
import re
import threading
import time
from typing import Callable
from urllib.error import HTTPError, URLError
from urllib.parse import quote
from urllib.request import HTTPRedirectHandler, Request, build_opener

from . import handins

LOG = logging.getLogger(__name__)

GITHUB_API_ORIGIN = "https://api.github.com"
DEFAULT_WORKFLOW = "judge-handin.yml"
DEFAULT_MIN_INTERVAL_S = 30.0
DEFAULT_NUDGE_INTERVAL_S = 90.0
DEFAULT_NUDGE_POLL_S = 60.0
USER_AGENT = "PEqualBQP-DeskDispatcher/1"

_REPO_RE = re.compile(r"[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+")
_WORKFLOW_RE = re.compile(r"[A-Za-z0-9_.-]{1,128}")
_TOKEN_LEAK_RE = re.compile(
    r"(?:Bearer\s+\S+|(?:ghp|gho|ghu|ghs|ghr)_[A-Za-z0-9_]+|github_pat_[A-Za-z0-9_]+)",
    re.I,
)


class _NoRedirect(HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None


def redact_token(text: str, token: str | None = None) -> str:
    """Scrub any exact token value or recognizable GitHub token pattern from log text."""
    out = str(text)
    if token:
        out = out.replace(token, "[REDACTED]")
    out = _TOKEN_LEAK_RE.sub("[REDACTED]", out)
    return out


def load_token_from_file(path_str: str) -> str | None:
    """Read a trimmed single-line token from a file, returning None on error or invalid content."""
    try:
        raw = Path(path_str).read_text(encoding="utf-8")
    except OSError as exc:
        LOG.warning("judge dispatch token file unreadable: %s", type(exc).__name__)
        return None
    trimmed = raw.strip()
    if not trimmed:
        return None
    if "\n" in trimmed or "\r" in trimmed:
        LOG.warning("judge dispatch token file must be a single line; ignoring")
        return None
    return trimmed


def load_env_token(environ: dict[str, str] | os._Environ[str] | None = None) -> str | None:
    """Load dispatch token from PBQP_DISPATCH_TOKEN_FILE (preferred) or PBQP_DISPATCH_TOKEN."""
    env = os.environ if environ is None else environ
    token_file = env.get("PBQP_DISPATCH_TOKEN_FILE", "").strip()
    if token_file:
        tok = load_token_from_file(token_file)
        if tok:
            return tok
    raw_tok = env.get("PBQP_DISPATCH_TOKEN", "").strip()
    if not raw_tok or "\n" in raw_tok or "\r" in raw_tok:
        return None
    return raw_tok


def _default_http_post(url: str, headers: dict[str, str], body: bytes, *, timeout_s: float = 10.0) -> int:
    req_headers = {k: v for k, v in headers.items() if k.lower() != "authorization"}
    req = Request(url, data=body, headers=req_headers, method="POST")
    auth_val = headers.get("Authorization")
    if auth_val:
        req.add_unredirected_header("Authorization", auth_val)
    opener = build_opener(_NoRedirect())
    with opener.open(req, timeout=timeout_s) as resp:
        return int(getattr(resp, "status", 204))


def make_pending_checker(ledger, clock: Callable[[], float] = time.time) -> Callable[[], bool]:
    """Return a lightweight read-only check for queued or stranded accepted/judging hand-ins."""

    def _has_pending() -> bool:
        now = int(clock())
        accepted_cutoff = now - handins.ACCEPTED_LAND_TIMEOUT_S
        with closing(ledger.connect()) as c:
            row = c.execute(
                """SELECT 1 FROM handins
                   WHERE status = 'queued'
                      OR (status = 'accepted' AND landed_commit_sha IS NULL
                          AND coalesce(judged_at, created_at) <= ?)
                      OR (status = 'judging' AND claim_expires_at <= ?)
                   LIMIT 1""",
                (accepted_cutoff, now),
            ).fetchone()
            return row is not None

    return _has_pending


class JudgeDispatcher:
    """Thread-safe debounced GitHub Actions workflow_dispatch trigger + queue nudger."""

    def __init__(
        self,
        repo: str,
        ref: str = "main",
        token_loader: Callable[[], str | None] | None = None,
        *,
        min_interval_s: float = DEFAULT_MIN_INTERVAL_S,
        nudge_interval_s: float = DEFAULT_NUDGE_INTERVAL_S,
        http_post: Callable[[str, dict[str, str], bytes], object] | None = None,
        workflow: str = DEFAULT_WORKFLOW,
        clock: Callable[[], float] = time.monotonic,
    ):
        if not _REPO_RE.fullmatch(repo):
            raise ValueError(f"invalid repository for dispatcher: {repo!r}")
        if not ref or any(ch.isspace() for ch in ref) or ".." in ref:
            raise ValueError(f"invalid ref for dispatcher: {ref!r}")
        if not _WORKFLOW_RE.fullmatch(workflow):
            raise ValueError(f"invalid workflow filename for dispatcher: {workflow!r}")
        self.repo = repo
        self.ref = ref
        self.workflow = workflow
        self.token_loader = token_loader
        self.min_interval_s = max(0.0, float(min_interval_s))
        self.nudge_interval_s = max(0.0, float(nudge_interval_s))
        self._http_post = http_post or _default_http_post
        self._clock = clock
        self._url = f"{GITHUB_API_ORIGIN}/repos/{self.repo}/actions/workflows/{quote(self.workflow, safe='')}/dispatches"

        self._lock = threading.Lock()
        self._last_dispatch_ts: float | None = None
        self._in_flight = False
        self._stop_event = threading.Event()
        self._nudger_thread: threading.Thread | None = None

    def _load_token(self) -> str | None:
        if self.token_loader is None:
            return None
        try:
            raw = self.token_loader()
        except Exception as exc:
            LOG.warning("judge dispatch token loader failed: %s", redact_token(f"{type(exc).__name__}: {exc}", None))
            return None
        if not isinstance(raw, str):
            return None
        tok = raw.strip()
        if not tok or "\n" in tok or "\r" in tok:
            return None
        return tok

    def _post(self, token: str) -> bool:
        body = json.dumps({"ref": self.ref}, separators=(",", ":")).encode("utf-8")
        headers = {
            "Authorization": f"Bearer {token}",
            "Accept": "application/vnd.github+json",
            "X-GitHub-Api-Version": "2022-11-28",
            "Content-Type": "application/json",
            "User-Agent": USER_AGENT,
        }
        try:
            res = self._http_post(self._url, headers, body)
        except HTTPError as exc:
            err_body = ""
            try:
                err_body = exc.read(512).decode("utf-8", errors="replace").strip()
            except Exception:
                pass
            detail = f"HTTP {exc.code}" + (f": {err_body}" if err_body else "")
            LOG.warning("judge dispatch failed (%s): %s", self.workflow, redact_token(detail, token))
            return False
        except (OSError, URLError, http.client.HTTPException) as exc:
            LOG.warning(
                "judge dispatch network error (%s): %s",
                self.workflow,
                redact_token(f"{type(exc).__name__}: {exc}", token),
            )
            return False
        except Exception as exc:
            LOG.warning(
                "judge dispatch unexpected error (%s): %s",
                self.workflow,
                redact_token(f"{type(exc).__name__}: {exc}", token),
            )
            return False

        if isinstance(res, int):
            if 200 <= res < 300:
                return True
            LOG.warning("judge dispatch returned HTTP %d for %s", res, self.workflow)
            return False
        return True

    def _run_async_dispatch(self, scheduled_ts: float, prev_ts: float | None) -> None:
        try:
            token = self._load_token()
            if not token:
                with self._lock:
                    if self._last_dispatch_ts == scheduled_ts:
                        self._last_dispatch_ts = prev_ts
                return
            self._post(token)
        finally:
            with self._lock:
                self._in_flight = False

    def notify(self) -> bool:
        """Schedule a debounced non-blocking workflow_dispatch in a daemon thread."""
        if self.token_loader is None:
            return False
        with self._lock:
            now = float(self._clock())
            if self._in_flight:
                return False
            if self._last_dispatch_ts is not None and (now - self._last_dispatch_ts) < self.min_interval_s:
                return False
            prev_ts = self._last_dispatch_ts
            self._last_dispatch_ts = now
            self._in_flight = True
        try:
            thread = threading.Thread(
                target=self._run_async_dispatch,
                args=(now, prev_ts),
                name="pbqp-judge-dispatch",
                daemon=True,
            )
            thread.start()
            return True
        except Exception as exc:
            with self._lock:
                self._in_flight = False
                if self._last_dispatch_ts == now:
                    self._last_dispatch_ts = prev_ts
            LOG.warning("judge dispatch thread launch failed: %s", redact_token(f"{type(exc).__name__}: {exc}", None))
            return False

    def dispatch_now(self) -> bool:
        """Synchronously dispatch the judge workflow if a token is available. Never raises."""
        if self.token_loader is None:
            return False
        token = self._load_token()
        if not token:
            return False
        with self._lock:
            self._last_dispatch_ts = float(self._clock())
        return self._post(token)

    def nudge_once(self, has_pending_fn: Callable[[], bool]) -> bool:
        """Dispatch once if hand-ins are pending and nudge_interval_s has elapsed."""
        if self.token_loader is None:
            return False
        with self._lock:
            now = float(self._clock())
            if self._in_flight:
                return False
            if self._last_dispatch_ts is not None and (now - self._last_dispatch_ts) < self.nudge_interval_s:
                return False
        try:
            has_pending = bool(has_pending_fn())
        except Exception as exc:
            LOG.warning("judge nudger pending check failed: %s", redact_token(f"{type(exc).__name__}: {exc}", None))
            return False
        if not has_pending:
            return False
        return self.dispatch_now()

    def start_nudger(
        self,
        has_pending_fn: Callable[[], bool],
        *,
        poll_interval_s: float = DEFAULT_NUDGE_POLL_S,
    ) -> threading.Thread | None:
        """Start a daemon thread that periodically checks for pending hand-ins and dispatches."""
        if self.token_loader is None:
            return None
        interval = max(0.01, float(poll_interval_s))
        with self._lock:
            if self._nudger_thread is not None and self._nudger_thread.is_alive():
                return self._nudger_thread
            self._stop_event.clear()

            def _loop() -> None:
                while not self._stop_event.wait(interval):
                    self.nudge_once(has_pending_fn)

            thread = threading.Thread(target=_loop, name="pbqp-judge-nudger", daemon=True)
            self._nudger_thread = thread
            thread.start()
            return thread

    def stop(self) -> None:
        """Stop the background nudger thread if running."""
        self._stop_event.set()


def from_env(
    repo: str,
    ref: str = "main",
    *,
    environ: dict[str, str] | os._Environ[str] | None = None,
    min_interval_s: float = DEFAULT_MIN_INTERVAL_S,
    nudge_interval_s: float = DEFAULT_NUDGE_INTERVAL_S,
    http_post: Callable[[str, dict[str, str], bytes], object] | None = None,
) -> JudgeDispatcher | None:
    """Create a JudgeDispatcher from PBQP_DISPATCH_TOKEN_FILE / PBQP_DISPATCH_TOKEN, or None."""
    env = os.environ if environ is None else environ
    token_file = env.get("PBQP_DISPATCH_TOKEN_FILE", "").strip()
    raw_token = env.get("PBQP_DISPATCH_TOKEN", "").strip()
    if not token_file and not raw_token:
        return None
    workflow = env.get("PBQP_DISPATCH_WORKFLOW", "").strip() or DEFAULT_WORKFLOW
    loader = (lambda: load_env_token(env))
    return JudgeDispatcher(
        repo,
        ref,
        loader,
        min_interval_s=min_interval_s,
        nudge_interval_s=nudge_interval_s,
        http_post=http_post,
        workflow=workflow,
    )
