#!/bin/sh
# Standalone installer for pbqp.pyz (PEqualBQP v2); desk/cli_dist.py injects version, sha256, and origin.
# Usage: curl -fsSL https://desk.onemorebench.com/pbqp/install.sh | sh
# Downloads ONE pure-stdlib Python 3.9+ zipapp (pbqp.pyz), verifies its exact SHA-256 BEFORE installing
# to ~/.local/share/pbqp/pbqp.pyz, and creates ~/.local/bin/pbqp (PBQP_PREFIX moves share/ & bin/).
# Standalone archive (zero local repository checkout or fork prerequisite). Unzip pbqp.pyz anytime to inspect every line before running.
set -eu

PBQP_VERSION="__PBQP_VERSION__"
PBQP_SHA256="__PBQP_SHA256__"
PBQP_ORIGIN_DEFAULT="__PBQP_ORIGIN__"

case "$PBQP_ORIGIN_DEFAULT" in
  __PBQP_ORIGIN__|"") PBQP_ORIGIN_DEFAULT="https://desk.onemorebench.com" ;;
esac
PBQP_DESK_URL="${PBQP_DESK_URL:-$PBQP_ORIGIN_DEFAULT}"

stop() {
  echo "REFUSED: $1" >&2
  echo "  fix: $2" >&2
  exit 1
}

valid_ver=0
case "$PBQP_VERSION" in
  ""|__PBQP_*) valid_ver=0 ;;
  *) valid_ver=1 ;;
esac
valid_sha=0
case "$PBQP_SHA256" in
  *[!0-9a-fA-F]*|"") valid_sha=0 ;;
  *) [ "${#PBQP_SHA256}" -eq 64 ] && valid_sha=1 || valid_sha=0 ;;
esac
[ "$valid_ver" -eq 1 ] && [ "$valid_sha" -eq 1 ] || \
  stop "this install script carries no release (it is the template)" "use the one published at ${PBQP_ORIGIN_DEFAULT}/pbqp/install.sh"

PY=""
for p in python3 python py; do
  if "$p" -I -c 'import sys; sys.exit(0 if sys.version_info >= (3, 9) else 1)' >/dev/null 2>&1; then
    PY="$(command -v "$p" 2>/dev/null || printf '%s' "$p")"
    break
  fi
done
[ -n "$PY" ] || stop "pbqp needs Python 3.9 or newer and none runs here" "install Python 3.9+ and run this again"

prefix="${PBQP_PREFIX:-${HOME}/.local}"
lib="${prefix}/share/pbqp"
bin="${PBQP_BIN_DIR:-${prefix}/bin}"
mkdir -p "$lib" "$bin"

tmp="${lib}/.pbqp-${PBQP_VERSION}.$$.part"
launch_tmp="${bin}/.pbqp.launch.$$.tmp"
trap 'rm -f "$tmp" "$launch_tmp"' EXIT INT TERM

if [ -n "${PBQP_PYZ_FILE:-}" ]; then
  [ -f "$PBQP_PYZ_FILE" ] || stop "PBQP_PYZ_FILE does not exist ($PBQP_PYZ_FILE)" "check the path and try again"
  cp "$PBQP_PYZ_FILE" "$tmp" || stop "could not copy PBQP_PYZ_FILE ($PBQP_PYZ_FILE)" "check file permissions"
else
  command -v curl >/dev/null 2>&1 || stop "curl is not installed" "install curl, then run this again"
  download_url="${PBQP_PYZ_URL:-${PBQP_DESK_URL%/}/pbqp/pbqp.pyz}"
  case "$download_url" in
    http://127.0.0.1[:/]*|http://localhost[:/]*|http://\[::1\][:/]*)
      curl -fsSL -m 120 -o "$tmp" "$download_url" || stop "pbqp.pyz could not be downloaded from ${download_url}" "try again in a minute"
      ;;
    *)
      curl --proto '=https' --tlsv1.2 -fsSL -m 120 -o "$tmp" "$download_url" || stop "pbqp.pyz could not be downloaded from ${download_url}" "try again in a minute"
      ;;
  esac
fi

got="$("$PY" -I -c 'import hashlib,sys; print(hashlib.sha256(open(sys.argv[1],"rb").read()).hexdigest())' "$tmp")"
[ "$got" = "$PBQP_SHA256" ] || \
  stop "the downloaded file is not the release this script names (sha256 $got); nothing was installed" "try again; if it repeats, inspect ${PBQP_DESK_URL%/}/pbqp/version.json"

chmod 0755 "$tmp"
mv -f "$tmp" "$lib/pbqp.pyz"

cat >"$launch_tmp" <<LAUNCH
#!/bin/sh
exec "$PY" -I "$lib/pbqp.pyz" "\$@"
LAUNCH
chmod 0755 "$launch_tmp"
mv -f "$launch_tmp" "$bin/pbqp"
trap - EXIT INT TERM

echo "pbqp $PBQP_VERSION installed: $bin/pbqp (archive: $lib/pbqp.pyz, sha256: $PBQP_SHA256)"
pbqp_cmd="pbqp"
case ":${PATH:-}:" in
  *":$bin:"*) ;;
  *)
    pbqp_cmd="$bin/pbqp"
    echo "pbqp is not on your PATH yet: run it as $pbqp_cmd (export PATH=\"$bin:\$PATH\")"
    ;;
esac
echo "next: $pbqp_cmd auth login, $pbqp_cmd doctrine, $pbqp_cmd setup, $pbqp_cmd next"
