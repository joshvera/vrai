# linux/amd64. Keep the toolchain outside HOME, which Actions mounts at runtime.
FROM ghcr.io/vrai-lang/ubuntu:24.04@sha256:b70dd3c4c01054b2d52f59986b17a9b070612a0a8eee1bc8a8dde885bd120e18
SHELL ["/bin/bash", "-eo", "pipefail", "-c"]
ENV CARGO_HOME=/opt/cargo RUSTUP_HOME=/opt/rustup ELAN_HOME=/opt/elan
ENV PATH="/opt/cargo/bin:/opt/elan/bin:${PATH}"

RUN <<'SETUP'
export DEBIAN_FRONTEND=noninteractive
for attempt in 1 2 3; do
  if apt-get update --error-on=any &&
    apt-get install -y --no-install-recommends git ca-certificates curl build-essential \
      pkg-config libssl-dev python3 xz-utils unzip zstd z3; then
    break
  fi
  if [ "$attempt" -eq 3 ]; then exit 1; fi
  sleep "$((5 * attempt))"
done
rm -rf /var/lib/apt/lists/*
z3 --version
SETUP

RUN <<'SETUP'
cd /tmp
curl -fsSL --retry 3 -o rustup-init https://static.rust-lang.org/rustup/archive/1.29.3/x86_64-unknown-linux-gnu/rustup-init
echo 'b1c8cb14e30889e7e2999e6b69e62d9e9b9ffc0f4df8180564d306d9680e6c55  rustup-init' | sha256sum -c -
chmod +x rustup-init
# Keep the 1.97 alias used by cargo +1.97 in fragment-ci.
./rustup-init -y --profile minimal --default-toolchain 1.97 --no-modify-path
rustc +1.97 --version | grep '^rustc 1\.97\.1 '
cargo +1.97 --version
rm -f rustup-init
SETUP

RUN <<'SETUP'
cd /tmp
curl -fsSL --retry 3 -o just.tar.gz https://github.com/casey/just/releases/download/1.50.0/just-1.50.0-x86_64-unknown-linux-musl.tar.gz
echo '27e011cd6328fadd632e59233d2cf5f18460b8a8c4269acd324c1a8669f34db0  just.tar.gz' | sha256sum -c -
tar -xzf just.tar.gz -C /usr/local/bin just
just --version
curl -fsSL --retry 3 -o elan.tar.gz https://github.com/leanprover/elan/releases/download/v4.5.0/elan-x86_64-unknown-linux-gnu.tar.gz
echo '797beeb1244d07a6887942f85b32b5c03339c5a69adbb24ffa6ca747eb6bd5e4  elan.tar.gz' | sha256sum -c -
tar -xzf elan.tar.gz
./elan-init -y --no-modify-path --default-toolchain none
elan --version
rm -f just.tar.gz elan.tar.gz elan-init
SETUP

COPY formal/Pipeline/lean-toolchain /opt/fragment/lean-toolchain
RUN cd /opt/fragment && elan toolchain install "$(cat lean-toolchain)" && lean --version && lake --version
