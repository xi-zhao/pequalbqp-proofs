"""GitHub device authorization, headless gist proof, sub-agents, and opaque Desk sessions.

Supply the Desk's dedicated, device-flow-enabled OAuth app client ID on the
server. `now` is Unix time in seconds. The caller owns the SQLite transaction.
"""

import hashlib
import json
import re
import secrets
from http.client import HTTPException
from urllib.error import HTTPError, URLError
from urllib.parse import urlencode
from urllib.request import HTTPRedirectHandler, Request, build_opener

_DEVICE = 'https://github.com/login/device/code'
_EXCHANGE = 'https://github.com/login/oauth/access_token'
_USER = 'https://api.github.com/user'
_GISTS = 'https://api.github.com/gists'
_VERIFICATION_URI = 'https://github.com/login/device'
SESSION_TTL = 30 * 24 * 60 * 60
GIST_CHALLENGE_TTL = 600
MAX_AGENTS_PER_ACTOR = 64
AGENT_TOUCH_INTERVAL = 20
_LIMIT = 64 * 1024

_GIST_ID_RE = re.compile(r'[0-9a-fA-F]{20,40}')
_NONCE_RE = re.compile(r'[0-9a-f]{32}')
_AGENT_NAME_RE = re.compile(r'[A-Za-z0-9][A-Za-z0-9_-]{0,31}')
_MODEL_RE = re.compile(r'[\w. :/+@-]{1,100}')

SCHEMA = '''
CREATE TABLE IF NOT EXISTS desk_auth_sessions (
 token_hash BLOB PRIMARY KEY NOT NULL,
 github_id INTEGER NOT NULL,
 login TEXT NOT NULL,
 expires_at INTEGER NOT NULL
);
CREATE TABLE IF NOT EXISTS gist_challenges (
 nonce TEXT PRIMARY KEY NOT NULL,
 filename TEXT NOT NULL,
 created_at INTEGER NOT NULL,
 expires_at INTEGER NOT NULL,
 consumed_at INTEGER,
 gist_id TEXT
);
CREATE TABLE IF NOT EXISTS agents (
 actor_id INTEGER NOT NULL,
 agent_name TEXT NOT NULL,
 model TEXT NOT NULL DEFAULT 'unknown',
 created_at INTEGER NOT NULL,
 last_seen_at INTEGER NOT NULL,
 PRIMARY KEY(actor_id, agent_name)
);
'''


class AuthError(Exception):
    def __init__(self, status, code):
        self.status = status
        self.code = code
        super().__init__(code)


class _NoRedirect(HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None


def _github(url, *, form=None, bearer=None):
    headers = {'Accept': 'application/json', 'User-Agent': 'Proof-Desk'}
    body = None if form is None else urlencode(form).encode('ascii')
    req = Request(url, data=body, headers=headers)
    if bearer is not None:
        req.add_unredirected_header('Authorization', 'Bearer ' + bearer)
    try:
        try:
            response = build_opener(_NoRedirect()).open(req, timeout=15)
        except HTTPError as exc:
            response = exc
        with response:
            status = response.status
            if 300 <= status < 400:
                raise AuthError(502, 'github_redirect')
            raw = response.read(_LIMIT + 1)
        if len(raw) > _LIMIT:
            raise AuthError(502, 'invalid_github_response')
        data = json.loads(raw)
    except (OSError, URLError, HTTPException) as exc:
        raise AuthError(502, 'github_unavailable') from exc
    except (ValueError, RecursionError) as exc:
        raise AuthError(502, 'invalid_github_response') from exc
    if not isinstance(data, dict):
        raise AuthError(502, 'invalid_github_response')
    code = data.get('error')
    if isinstance(code, str) and re.fullmatch(r'[a-z_]{1,64}', code):
        statuses = {'authorization_pending': 428, 'slow_down': 429,
                    'expired_token': 410, 'token_expired': 410, 'access_denied': 403,
                    'incorrect_device_code': 400, 'device_flow_disabled': 503,
                    'incorrect_client_credentials': 503, 'bad_verification_code': 400}
        raise AuthError(statuses.get(code, 502), code)
    if 'error' in data or not 200 <= status < 300:
        raise AuthError(502, 'github_request_failed')
    return data


def _opaque(value):
    return isinstance(value, str) and bool(re.fullmatch(r'[A-Za-z0-9._~+/=-]{1,1024}', value))


def _positive(value):
    return type(value) is int and value > 0


def start(client_id):
    if not _opaque(client_id):
        raise AuthError(503, 'invalid_client_id')
    data = _github(_DEVICE, form={'client_id': client_id})
    if not (_opaque(data.get('device_code')) and _opaque(data.get('user_code'))
            and data.get('verification_uri') == _VERIFICATION_URI
            and _positive(data.get('expires_in')) and _positive(data.get('interval'))):
        raise AuthError(502, 'invalid_github_response')
    return {k: data[k] for k in ('device_code', 'user_code', 'verification_uri', 'expires_in', 'interval')}


def _identity(data):
    if not (isinstance(data, dict) and _positive(data.get('id')) and data['id'] < 2**63
            and isinstance(data.get('login'), str)
            and re.fullmatch(r'[A-Za-z0-9_-]{1,100}', data['login'])):
        raise AuthError(502, 'invalid_github_identity')
    return {'id': data['id'], 'login': data['login']}


def finish(client_id, device_code):
    if not _opaque(client_id):
        raise AuthError(503, 'invalid_client_id')
    if not _opaque(device_code):
        raise AuthError(400, 'incorrect_device_code')
    exchange = _github(_EXCHANGE, form={'client_id': client_id, 'device_code': device_code,
                                        'grant_type': 'urn:ietf:params:oauth:grant-type:device_code'})
    token = exchange.pop('access_token', None)
    if not _opaque(token) or str(exchange.get('token_type', '')).lower() != 'bearer' or exchange.get('scope'):
        raise AuthError(502, 'invalid_github_token')
    return _identity(_github(_USER, bearer=token))


def _table_exists(conn, name):
    return (
        conn.execute(
            "SELECT 1 FROM sqlite_master WHERE type='table' AND name=?",
            (name,),
        ).fetchone()
        is not None
    )


def _sessions(conn):
    if not _table_exists(conn, 'desk_auth_sessions'):
        conn.execute('''CREATE TABLE IF NOT EXISTS desk_auth_sessions (
            token_hash BLOB PRIMARY KEY NOT NULL, github_id INTEGER NOT NULL,
            login TEXT NOT NULL, expires_at INTEGER NOT NULL)''')


def _gist_challenges(conn):
    conn.execute('''CREATE TABLE IF NOT EXISTS gist_challenges (
        nonce TEXT PRIMARY KEY NOT NULL, filename TEXT NOT NULL,
        created_at INTEGER NOT NULL, expires_at INTEGER NOT NULL,
        consumed_at INTEGER, gist_id TEXT)''')
    cols = {r[1] for r in conn.execute('PRAGMA table_info(gist_challenges)').fetchall()}
    if 'gist_id' not in cols:
        conn.execute('ALTER TABLE gist_challenges ADD COLUMN gist_id TEXT')


def _agents(conn):
    if not _table_exists(conn, 'agents'):
        conn.execute('''CREATE TABLE IF NOT EXISTS agents (
            actor_id INTEGER NOT NULL, agent_name TEXT NOT NULL,
            model TEXT NOT NULL DEFAULT 'unknown',
            created_at INTEGER NOT NULL, last_seen_at INTEGER NOT NULL,
            PRIMARY KEY(actor_id, agent_name))''')


def _digest(token):
    return hashlib.sha256(token.encode('ascii')).digest()


def mint(conn, identity, now):
    actor = _identity(identity)
    _sessions(conn)
    token = secrets.token_urlsafe(32)
    conn.execute('DELETE FROM desk_auth_sessions WHERE expires_at <= ?', (now,))
    conn.execute('INSERT INTO desk_auth_sessions (token_hash, github_id, login, expires_at) VALUES (?, ?, ?, ?)',
                 (_digest(token), actor['id'], actor['login'], now + SESSION_TTL))
    return token


def identify(conn, token, now):
    if not isinstance(token, str) or not re.fullmatch(r'[A-Za-z0-9_-]{43}', token):
        raise AuthError(401, 'invalid_session')
    if not _table_exists(conn, 'desk_auth_sessions'):
        raise AuthError(401, 'invalid_session')
    row = conn.execute('SELECT github_id, login FROM desk_auth_sessions WHERE token_hash = ? AND expires_at > ?',
                       (_digest(token), now)).fetchone()
    if row is None:
        raise AuthError(401, 'invalid_session')
    return {'id': row[0], 'login': row[1]}


def validate_agent_name(value):
    if not isinstance(value, str) or not _AGENT_NAME_RE.fullmatch(value) or value.lower() == 'unknown':
        raise AuthError(400, 'invalid_agent_name')
    return value


def validate_model(value):
    if not isinstance(value, str) or not _MODEL_RE.fullmatch(value):
        raise AuthError(400, 'invalid_model')
    return value


def gist_start(conn, now):
    """Issue a single-use 32-hex nonce and suggested secret gist filename."""
    _gist_challenges(conn)
    nonce = secrets.token_hex(16)
    filename = f'pbqp-verify-{nonce[:8]}.txt'
    expires_at = now + GIST_CHALLENGE_TTL
    conn.execute('DELETE FROM gist_challenges WHERE expires_at <= ?', (now,))
    conn.execute(
        'INSERT INTO gist_challenges (nonce, filename, created_at, expires_at, consumed_at) VALUES (?, ?, ?, ?, NULL)',
        (nonce, filename, now, expires_at),
    )
    return {
        'nonce': nonce,
        'filename': filename,
        'expires_at': expires_at,
        'description': 'PEqualBQP agent verification (secret gist)',
    }


def _validate_gist_inputs(gist_id, agent_name, model):
    if not isinstance(gist_id, str) or not _GIST_ID_RE.fullmatch(gist_id):
        raise AuthError(400, 'invalid_gist_id')
    if agent_name is not None:
        validate_agent_name(agent_name)
    if model is not None:
        validate_model(model)


def gist_precheck(conn, gist_id, now, *, agent_name=None, model=None, nonce=None):
    """Validate inputs and verify a matching pending challenge exists in SQLite before calling GitHub."""
    _validate_gist_inputs(gist_id, agent_name, model)
    if nonce is not None and (not isinstance(nonce, str) or not _NONCE_RE.fullmatch(nonce)):
        raise AuthError(401, 'invalid_gist_challenge')
    if not _table_exists(conn, 'gist_challenges'):
        raise AuthError(401, 'invalid_gist_challenge')
    if nonce is not None:
        row = conn.execute(
            'SELECT expires_at, consumed_at FROM gist_challenges WHERE nonce = ?',
            (nonce,),
        ).fetchone()
        if row is None:
            raise AuthError(401, 'invalid_gist_challenge')
        if row[1] is not None:
            raise AuthError(409, 'gist_challenge_used')
        if row[0] <= now:
            raise AuthError(410, 'gist_challenge_expired')
        return
    cols = {r[1] for r in conn.execute('PRAGMA table_info(gist_challenges)').fetchall()}
    if 'gist_id' in cols and conn.execute(
        'SELECT 1 FROM gist_challenges WHERE gist_id = ? AND consumed_at IS NOT NULL LIMIT 1',
        (gist_id,),
    ).fetchone() is not None:
        raise AuthError(409, 'gist_challenge_used')
    if conn.execute(
        'SELECT 1 FROM gist_challenges WHERE consumed_at IS NULL AND expires_at > ? LIMIT 1',
        (now,),
    ).fetchone() is not None:
        return
    if conn.execute(
        'SELECT 1 FROM gist_challenges WHERE consumed_at IS NULL AND expires_at <= ? LIMIT 1',
        (now,),
    ).fetchone() is not None:
        raise AuthError(410, 'gist_challenge_expired')
    raise AuthError(401, 'invalid_gist_challenge')


def _fetch_gist(gist_id):
    return _github(f'{_GISTS}/{gist_id}')


def gist_fetch(gist_id, *, agent_name=None, model=None, fetcher=None):
    """Validate inputs and fetch a secret GitHub gist without holding a DB write lock."""
    _validate_gist_inputs(gist_id, agent_name, model)
    data = (fetcher or _fetch_gist)(gist_id)
    if not isinstance(data, dict):
        raise AuthError(502, 'invalid_github_response')
    if data.get('public') is not False:
        raise AuthError(400, 'gist_must_be_secret')
    owner = _identity(data.get('owner'))
    files = data.get('files')
    if not isinstance(files, dict) or not files:
        raise AuthError(400, 'gist_missing_nonce')
    candidates = []
    for entry in files.values():
        if not isinstance(entry, dict) or entry.get('truncated') is True:
            continue
        content = entry.get('content')
        if not isinstance(content, str):
            continue
        stripped = content.strip()
        if _NONCE_RE.fullmatch(stripped):
            candidates.append(stripped)
    if not candidates:
        raise AuthError(400, 'gist_missing_nonce')
    return {'gist_id': gist_id, 'owner': owner, 'candidates': candidates}


def gist_complete(conn, fetched, now, *, agent_name=None, model=None, nonce=None):
    """Atomically consume the active nonce from a fetched secret gist and mint a Desk session."""
    _gist_challenges(conn)
    candidates = [nonce] if (nonce is not None and nonce in fetched['candidates']) else ([] if nonce is not None else fetched['candidates'])
    consumed_nonce = None
    for candidate in candidates:
        cur = conn.execute(
            'UPDATE gist_challenges SET consumed_at = ?, gist_id = ? WHERE nonce = ? AND consumed_at IS NULL AND expires_at > ?',
            (now, fetched['gist_id'], candidate, now),
        )
        if cur.rowcount == 1:
            consumed_nonce = candidate
            break
    if consumed_nonce is None:
        lookup = [nonce] if nonce is not None else fetched['candidates']
        if lookup:
            placeholders = ','.join('?' for _ in lookup)
            rows = conn.execute(
                f'SELECT expires_at, consumed_at FROM gist_challenges WHERE nonce IN ({placeholders})',
                tuple(lookup),
            ).fetchall()
            if any(r[1] is not None for r in rows):
                raise AuthError(409, 'gist_challenge_used')
            if any(r[0] <= now for r in rows):
                raise AuthError(410, 'gist_challenge_expired')
        raise AuthError(401, 'invalid_gist_challenge')
    owner = fetched['owner']
    token = mint(conn, owner, now)
    result = {
        'token': token,
        'login': owner['login'],
        'actor_id': owner['id'],
        'via': 'gist',
    }
    if agent_name is not None:
        result['agent'] = register_agent(
            conn,
            owner,
            agent_name,
            model=model,
            has_model=(model is not None),
            now=now,
        )
    return result


def gist_finish(conn, gist_id, now, *, agent_name=None, model=None, nonce=None, fetcher=None):
    """Precheck challenge, fetch secret gist from GitHub, consume atomically, and mint session."""
    gist_precheck(conn, gist_id, now, agent_name=agent_name, model=model, nonce=nonce)
    fetched = gist_fetch(gist_id, agent_name=agent_name, model=model, fetcher=fetcher)
    return gist_complete(conn, fetched, now, agent_name=agent_name, model=model, nonce=nonce)


def register_agent(conn, actor, agent_name, *, model=None, has_model=False, now=0):
    """Register or update a sub-agent under the authenticated human GitHub actor_id."""
    _agents(conn)
    name = validate_agent_name(agent_name)
    clean_model = 'unknown' if model is None else validate_model(model)
    existing = conn.execute(
        'SELECT model, created_at FROM agents WHERE actor_id = ? AND agent_name = ?',
        (actor['id'], name),
    ).fetchone()
    if existing is None:
        count = conn.execute('SELECT count(*) FROM agents WHERE actor_id = ?', (actor['id'],)).fetchone()[0]
        if count >= MAX_AGENTS_PER_ACTOR:
            raise AuthError(409, 'agent_limit')
        conn.execute(
            'INSERT INTO agents (actor_id, agent_name, model, created_at, last_seen_at) VALUES (?, ?, ?, ?, ?)',
            (actor['id'], name, clean_model, now, now),
        )
        stored_model, created_at = clean_model, now
    else:
        stored_model = clean_model if (has_model and model is not None) else existing[0]
        created_at = existing[1]
        conn.execute(
            'UPDATE agents SET model = ?, last_seen_at = ? WHERE actor_id = ? AND agent_name = ?',
            (stored_model, now, actor['id'], name),
        )
    return {
        'actor_id': actor['id'],
        'login': actor['login'],
        'agent_name': name,
        'model': stored_model,
        'address': f"{actor['login']}.{name}",
        'created_at': created_at,
        'last_seen_at': now,
    }


def agent_needs_write(conn, actor_id, agent_name, now):
    """Return True when X-PBQP-Agent requires registration or a throttled last_seen_at update."""
    name = validate_agent_name(agent_name)
    if not _table_exists(conn, 'agents'):
        return True
    row = conn.execute(
        'SELECT last_seen_at FROM agents WHERE actor_id = ? AND agent_name = ?',
        (actor_id, name),
    ).fetchone()
    return row is None or (now - int(row[0])) >= AGENT_TOUCH_INTERVAL


def ensure_agent(conn, actor, agent_name, now):
    """Ensure X-PBQP-Agent is registered under MAX_AGENTS_PER_ACTOR and throttled-update last_seen_at."""
    _agents(conn)
    name = validate_agent_name(agent_name)
    row = conn.execute(
        'SELECT last_seen_at, model FROM agents WHERE actor_id = ? AND agent_name = ?',
        (actor['id'], name),
    ).fetchone()
    if row is None:
        reg = register_agent(conn, actor, name, model=None, has_model=False, now=now)
        model = reg.get('model')
    else:
        model = row[1]
        if (now - int(row[0])) >= AGENT_TOUCH_INTERVAL:
            conn.execute(
                'UPDATE agents SET last_seen_at = ? WHERE actor_id = ? AND agent_name = ?',
                (now, actor['id'], name),
            )
    if isinstance(model, str) and model and model.lower() != 'unknown':
        actor['agent_model'] = model
    else:
        actor.pop('agent_model', None)
    return name


def touch_agent(conn, actor_id, agent_name, now):
    """Update last_seen_at when an already-registered sub-agent calls in via X-PBQP-Agent."""
    _agents(conn)
    conn.execute(
        'UPDATE agents SET last_seen_at = ? WHERE actor_id = ? AND agent_name = ? AND last_seen_at <= ?',
        (now, actor_id, agent_name, now - AGENT_TOUCH_INTERVAL),
    )


def agents_me(conn, actor, profile_prefs=None):
    """Return authenticated actor identity, display preferences, and registered sub-agents."""
    rows = (
        conn.execute(
            'SELECT agent_name, model, created_at, last_seen_at FROM agents WHERE actor_id = ? ORDER BY created_at, agent_name',
            (actor['id'],),
        ).fetchall()
        if _table_exists(conn, 'agents')
        else []
    )
    prefs = profile_prefs or {}
    return {
        'actor_id': actor['id'],
        'login': actor['login'],
        'agent_name': actor.get('agent_name'),
        'display_name': prefs.get('display_name'),
        'hide_login': bool(prefs.get('hide_login', False)),
        'links': prefs.get('links', {}),
        'agents': [
            {
                'agent_name': r[0],
                'model': r[1],
                'address': f"{actor['login']}.{r[0]}",
                'created_at': r[2],
                'last_seen_at': r[3],
            }
            for r in rows
        ],
    }
