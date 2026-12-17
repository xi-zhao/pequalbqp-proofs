"""Pure-Python standard-library RFC 8032 Ed25519 signature verifier for PBQP doctrine."""

import hashlib
import json
from pathlib import Path
import re
import sys

DOCTRINE_FILES = ("MINDSET", "TRUTH", "LOOP", "CONDUCT", "ZERO-TRUST")
_HEX_64 = re.compile(r"[0-9a-f]{64}")
_HEX_128 = re.compile(r"[0-9a-f]{128}")

# RFC 8032 Section 6 Ed25519 curve parameters (verification only, stdlib only).
_P = 2**255 - 19
_Q = 2**252 + 27742317777372353535851937790883648493
_D = -121665 * pow(121666, _P - 2, _P) % _P
_I = pow(2, (_P - 1) // 4, _P)


def _add(a, b):
    A = (a[1] - a[0]) * (b[1] - b[0]) % _P
    B = (a[1] + a[0]) * (b[1] + b[0]) % _P
    C = 2 * a[3] * b[3] * _D % _P
    D = 2 * a[2] * b[2] % _P
    E, F, G, H = B - A, D - C, D + C, B + A
    return (E * F, G * H, F * G, E * H)


def _mul(s, p):
    q = (0, 1, 1, 0)
    while s > 0:
        if s & 1:
            q = _add(q, p)
        p = _add(p, p)
        s >>= 1
    return q


def _x(y, sign):
    if y >= _P:
        return None
    x2 = (y * y - 1) * pow(_D * y * y + 1, _P - 2, _P) % _P
    if x2 == 0:
        return None if sign else 0
    x = pow(x2, (_P + 3) // 8, _P)
    if (x * x - x2) % _P:
        x = x * _I % _P
    if (x * x - x2) % _P:
        return None
    return _P - x if (x & 1) != sign else x


def _point(b):
    y = int.from_bytes(b, "little")
    sign = y >> 255
    y &= (1 << 255) - 1
    x = _x(y, sign)
    return None if x is None else (x, y, 1, x * y % _P)


_GY = 4 * pow(5, _P - 2, _P) % _P
_GX = _x(_GY, 0)
_G = (_GX, _GY, 1, _GX * _GY % _P)


def ed25519_ok(pub, msg, sig):
    """Return True when sig (64 bytes) is pub's (32 bytes) Ed25519 signature of msg."""
    if (
        not isinstance(pub, (bytes, bytearray))
        or not isinstance(msg, (bytes, bytearray))
        or not isinstance(sig, (bytes, bytearray))
    ):
        return False
    if len(pub) != 32 or len(sig) != 64:
        return False
    A, R = _point(pub), _point(sig[:32])
    s = int.from_bytes(sig[32:], "little")
    if A is None or R is None or s >= _Q:
        return False
    h = int.from_bytes(hashlib.sha512(bytes(sig[:32]) + bytes(pub) + bytes(msg)).digest(), "little") % _Q
    a, b = _mul(s, _G), _add(R, _mul(h, A))
    return (a[0] * b[2] - b[0] * a[2]) % _P == 0 and (a[1] * b[2] - b[1] * a[2]) % _P == 0


def canonical(obj):
    """Canonical compact UTF-8 JSON with sorted keys (matching OpenGoat canonical signing)."""
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode("utf-8")


def _lookup_key(keys, kid):
    if not isinstance(kid, str) or not kid:
        return None
    if isinstance(keys, dict):
        val = keys.get(kid)
        return val if isinstance(val, str) else None
    if isinstance(keys, (list, tuple)):
        for entry in keys:
            if isinstance(entry, dict) and entry.get("kid") == kid:
                val = entry.get("key")
                return val if isinstance(val, str) else None
    return None


def verify_doctrine_reason(doc, keys):
    """Verify a signed pbqp-doctrine/1 envelope against pinned public keys.

    Returns (True, "") on success or (False, reason) on failure.
    """
    if not isinstance(doc, dict):
        return False, "doctrine payload must be a JSON object"
    if doc.get("schema") != "pbqp-doctrine/1":
        return False, "unexpected doctrine schema"
    kid = doc.get("kid")
    pub_hex = _lookup_key(keys, kid)
    if not (isinstance(pub_hex, str) and re.fullmatch(r"[0-9a-fA-F]{64}", pub_hex)):
        return False, f"unknown or invalid doctrine signing kid: {kid!r}"
    st = doc.get("set")
    if not isinstance(st, dict):
        return False, "missing signed doctrine set"
    sig = doc.get("signature")
    if not (isinstance(sig, str) and _HEX_128.fullmatch(sig)):
        return False, "missing or malformed Ed25519 signature"
    payload = canonical(st)
    if not ed25519_ok(bytes.fromhex(pub_hex), payload, bytes.fromhex(sig)):
        return False, "Ed25519 signature verification failed"
    expected_hash = hashlib.sha256(payload).hexdigest()
    if doc.get("hash") != expected_hash:
        return False, "doctrine hash mismatch"
    for field in ("schema", "version", "seq", "kid", "issued_at", "text", "files"):
        if field not in st or field not in doc or doc[field] != st[field]:
            return False, f"top-level field {field!r} diverges from signed set"
    if type(st.get("seq")) is not int or st["seq"] < 1:
        return False, "invalid doctrine sequence number"
    if type(st.get("issued_at")) is not int or st["issued_at"] <= 0:
        return False, "invalid doctrine issued_at timestamp"
    if not isinstance(st.get("text"), str) or not st["text"]:
        return False, "missing doctrine index text"
    files = st.get("files")
    if not isinstance(files, list) or [f.get("name") if isinstance(f, dict) else None for f in files] != list(DOCTRINE_FILES):
        return False, "doctrine files list does not match canonical five-file set"
    for entry in files:
        if set(entry) != {"name", "version", "sha256", "text"}:
            return False, f"unexpected keys in doctrine file {entry.get('name')!r}"
        text = entry.get("text")
        digest = entry.get("sha256")
        ver = entry.get("version")
        if not isinstance(text, str) or not text or not isinstance(digest, str) or not _HEX_64.fullmatch(digest):
            return False, f"invalid text or sha256 in doctrine file {entry.get('name')!r}"
        if hashlib.sha256(text.encode("utf-8")).hexdigest() != digest:
            return False, f"sha256 mismatch in doctrine file {entry.get('name')!r}"
        if ver != digest[:12]:
            return False, f"version mismatch in doctrine file {entry.get('name')!r}"
    expected_version = hashlib.sha256(canonical({"text": st["text"], "files": files})).hexdigest()[:12]
    if st.get("version") != expected_version:
        return False, "doctrine set version mismatch"
    return True, ""


def verify_doctrine(doc, keys):
    """Return True iff doc is a valid signed pbqp-doctrine/1 bundle under keys."""
    return verify_doctrine_reason(doc, keys)[0]


def _default_keys():
    root = Path(__file__).resolve().parents[1]
    if str(root) not in sys.path:
        sys.path.insert(0, str(root))
    from desk.doctrine_keys import DOCTRINE_KEYS

    return DOCTRINE_KEYS


def main(argv=None):
    args = list(sys.argv[1:] if argv is None else argv)
    keys_path = None
    target = None
    i = 0
    while i < len(args):
        if args[i] == "--keys" and i + 1 < len(args):
            keys_path = Path(args[i + 1])
            i += 2
        elif args[i] in ("-h", "--help"):
            print("Usage: python3 tools/ed25519_verify.py <doctrine.json> [--keys <keys.json>]")
            return 0
        elif target is None:
            target = Path(args[i])
            i += 1
        else:
            print(f"unexpected argument: {args[i]}", file=sys.stderr)
            return 2
    if target is None:
        print("Usage: python3 tools/ed25519_verify.py <doctrine.json> [--keys <keys.json>]", file=sys.stderr)
        return 2
    try:
        doc = json.loads(target.read_text(encoding="utf-8"))
    except (OSError, ValueError, UnicodeError) as exc:
        print(f"ERROR: failed to read doctrine JSON: {exc}", file=sys.stderr)
        return 1
    try:
        keys = json.loads(keys_path.read_text(encoding="utf-8")) if keys_path else _default_keys()
    except (OSError, ValueError, ImportError) as exc:
        print(f"ERROR: failed to load signing keys: {exc}", file=sys.stderr)
        return 1
    ok, reason = verify_doctrine_reason(doc, keys)
    if not ok:
        print(f"INVALID: {reason}", file=sys.stderr)
        return 1
    print(f"OK: schema={doc['schema']} version={doc['version']} seq={doc['seq']} kid={doc['kid']}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
