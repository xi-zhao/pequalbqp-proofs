# Reproducible offline OCI checker image for PEqualBQP (pbqp-verdict/1).
# Runtime usage (read-only rootfs, no network, writable /tmp tmpfs):
#   docker run --rm --network=none --read-only --tmpfs /tmp:rw,nosuid,nodev,size=1g \
#     -v /path/to/proof.lean:/work/proof.lean:ro \
#     -v /path/to/statement.txt:/work/statement.txt:ro \
#     ghcr.io/xi-zhao/pequalbqp-checker /work/proof.lean /work/statement.txt check

FROM node:22-bookworm-slim AS node-runtime
FROM debian:bookworm-slim

ARG ELAN_VERSION=v4.4.0
ARG ELAN_SHA256=0e8250aa2be86c7af929ade68db617af9edc8b9ccf6eaf5ece228250d0d032e2

RUN apt-get update && apt-get install -y --no-install-recommends \
      ca-certificates \
      curl \
      git \
      python3 \
      xz-utils \
      zstd \
    && rm -rf /var/lib/apt/lists/*

COPY --from=node-runtime /usr/local/bin/node /usr/local/bin/node

ENV ELAN_HOME=/opt/elan \
    PATH="/opt/elan/bin:/usr/local/bin:/usr/sbin:/usr/bin:/sbin:/bin"

WORKDIR /opt/pequalbqp

COPY .github/scripts/install-elan.sh /tmp/install-elan.sh
COPY lean/lean-toolchain /opt/pequalbqp/lean/lean-toolchain
RUN sh /tmp/install-elan.sh "${ELAN_VERSION}" "${ELAN_SHA256}" \
      /opt/elan "$(tr -d '\r\n' < /opt/pequalbqp/lean/lean-toolchain)" \
    && rm -f /tmp/install-elan.sh

# Pre-fetch locked dependencies and full Mathlib cache so runtime works with --network=none.
COPY lean/lakefile.toml lean/lake-manifest.json /opt/pequalbqp/lean/
RUN cd /opt/pequalbqp/lean \
    && lake env true \
    && lake exe cache get \
    && test -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Data/Complex/Basic.olean

# Build definitions root and standalone kernel verifier binary.
COPY lean /opt/pequalbqp/lean
RUN cd /opt/pequalbqp/lean \
    && lake build PEqualBQP.Defs checklemma \
    && test -f .lake/build/lib/lean/PEqualBQP/Defs.olean \
    && test -x .lake/build/bin/checklemma

COPY tools /opt/pequalbqp/tools

# Commit pinned Lean build configuration for check-lean.mjs configFault(), enforce permissions,
# and drop privileges to a dedicated non-root user.
RUN rm -rf /opt/pequalbqp/.git \
    && chmod 0644 /opt/pequalbqp/lean/lean-toolchain /opt/pequalbqp/lean/lakefile.toml /opt/pequalbqp/lean/lake-manifest.json \
    && chmod 0755 /opt/pequalbqp/tools/bin/lake /opt/pequalbqp/tools/build.sh /opt/pequalbqp/tools/file-guard.py /opt/pequalbqp/tools/checker_entry.py \
    && git -C /opt/pequalbqp init -q \
    && git -C /opt/pequalbqp config user.name "pequalbqp-builder" \
    && git -C /opt/pequalbqp config user.email "builder@pequalbqp.invalid" \
    && git -C /opt/pequalbqp add lean/lean-toolchain lean/lakefile.toml lean/lake-manifest.json \
    && git -C /opt/pequalbqp commit -qm "Pinned PEqualBQP Lean checker environment" \
    && /usr/sbin/groupadd -r -g 10001 pbqp \
    && /usr/sbin/useradd -r -u 10001 -g pbqp -d /tmp -s /usr/sbin/nologin pbqp \
    && mkdir -p /work \
    && chown -R root:root /opt/pequalbqp /opt/elan \
    && chmod -R a+rX /opt/pequalbqp /opt/elan \
    && chmod 0755 /work

ENV HOME=/tmp \
    PEQUALBQP_HOME=/tmp/.pequalbqp \
    PEQUALBQP_STAGE_TMP=1 \
    LAKE_ARTIFACT_CACHE=false \
    LANG=C.UTF-8 \
    GIT_CONFIG_COUNT=1 \
    GIT_CONFIG_KEY_0=safe.directory \
    GIT_CONFIG_VALUE_0=*

USER pbqp
WORKDIR /work

ENTRYPOINT ["python3", "-I", "/opt/pequalbqp/tools/checker_entry.py"]
