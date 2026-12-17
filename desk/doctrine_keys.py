"""Pinned Ed25519 public keys for verifying signed PEqualBQP public doctrine.

Supports two-slot key rotation: keep both the outgoing and incoming `{kid, key}`
entries pinned here during rollout, sign `desk/doctrine.json` with the new
private key via `tools/sign_doctrine.py`, and remove the retired slot after
clients and servers have rolled forward. Never place private keys in this file.
"""

DOCTRINE_KEYS = (
    {
        "kid": "ef85f3ccd7b7a0fd",
        "key": "394e7620d17c1099c140359361e004019f8d05a5bb5a3ec6b491edcf00790167",
    },
)
