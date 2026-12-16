"""Build the instrumented historical subject once on a fresh runner. Never run it."""

import base64
import hashlib
import os
from pathlib import Path
import shutil
import subprocess as sp

from provenance import BRANCH, REPO, canonical, fields, require, sha

SUBJECT = "905320967aaaeb434a348598536c4e64826cf59f"
PARENT = "4dcfcd690f3eb02981c73065df9e9923210f48c0"
BASE = "dbe127b87ae21d4032c0d20b9a6d9be02ec30719"
TREE = "257361aa2a77580d5c191ce1f66d55e871c4d7c4"
PATCH = "ci/experimental/invocation/observe.patch"
OBSERVER = "44270ae8c75bf86e58de1c24c15435341b5810f460a268aba27e569cfc2400d4"
LOCK = "7febbd18d1441a535c4c5c86977118e4f9ab03381e3f39a3ad93ecb72427ab5d"
POST = {
    "spock/crates/spock/src/suite/run.rs": "4b56c3982cd6a257286495ba5a78ab824e711dfd388160682f905a9c0a1cded2",
    "spock/crates/spock_types/src/files.rs": "fc33dea57bb957bc94dfe4f8aa95e49b3d0a8d88e1f982a24fc87c07ba83114a",
    "spock/crates/spock_types/src/lower.rs": "a241e90d577324cbb556b80e3e8a50bd2d7ca087c8e22e0d6d04df86a682912a",
}
LABEL = "9053209-dirty"
TOOLS = "214a3f43fef38b04b1457031fccda9ac85fd86041ff29978bcc78c0087b1a903"
ROOT = Path("/home/runner/work/vrai/vrai")
WORK = Path("/home/runner/work/_temp/invocation-273")
BUILD = "cargo +1.97 build --release --locked -p spock-cli --bin spock".split()
MARKER = "Sealed build SHA256 "
# Leave room for the ZIP, CMS, temporary plaintext and retained copy in 512 MiB.
MAX_BINARY = 120 << 20


def digest(path: Path) -> str:
    with path.open("rb") as src:
        return hashlib.file_digest(src, "sha256").hexdigest()


def check_source(source: dict) -> None:
    fields(
        source,
        subject=SUBJECT,
        parent=PARENT,
        base=BASE,
        observer=OBSERVER,
        lock=LOCK,
        tree=TREE,
        files=POST,
        short=LABEL.removesuffix("-dirty"),
        status=[" M " + path for path in POST],
    )


def source(root: Path, index: Path) -> dict:
    def git(*args: str, temporary: bool = False) -> str:
        env = dict(os.environ, GIT_INDEX_FILE=str(index)) if temporary else None
        return sp.check_output(["git", *args], cwd=root, env=env, text=True).rstrip("\n")

    # Preserve the ordinary unstaged patch for the CLI's build.rs.
    status = git("status", "--porcelain", "--untracked-files=no").splitlines()
    git("read-tree", "HEAD", temporary=True)
    git("add", "-u", "--", *POST, temporary=True)
    return dict(
        subject=git("rev-parse", "HEAD"),
        parent=git("log", "-1", "--format=%P"),
        base=git("rev-parse", "HEAD:spock"),
        observer=digest(root / PATCH),
        lock=digest(root / "spock/Cargo.lock"),
        status=status,
        files={path: digest(root / path) for path in POST},
        tree=git("write-tree", "--prefix=spock/", temporary=True),
        short=git("rev-parse", "--short", "HEAD"),
    )


def label(target: Path) -> str:
    outputs = list(target.glob("release/build/spock-cli-*/output"))
    require(len(outputs) == 1, "build script output")
    prefix = "cargo:rustc-env=SPOCK_COMMIT="
    values = [
        line[len(prefix) :] for line in outputs[0].read_text().splitlines() if line.startswith(prefix)
    ]
    require(len(values) == 1, "build script revision")
    return values[0]


def certificate(encoded: str, path: Path) -> str:
    require(0 < len(encoded) <= 4096, "public recipient required")
    der = base64.b64decode(encoded, validate=True)
    sp.run(["openssl", "x509", "-inform", "DER", "-out", path], input=der, check=True)
    require(sp.check_output(["openssl", "x509", "-in", path, "-outform", "DER"]) == der, "recipient")
    return sha(der)


def seal(work: Path, binary: Path, record: dict) -> str:
    size = binary.stat().st_size
    require(binary.is_file() and not binary.is_symlink() and 0 < size <= MAX_BINARY, "build output")
    header = canonical(dict(record, binary_sha256=digest(binary), binary_bytes=size))
    out = work / "spock.cms"
    args = [
        "openssl",
        "cms",
        "-encrypt",
        "-binary",
        "-outform",
        "DER",
        "-aes-256-gcm",
        "-recip",
        work / "recipient.pem",
        "-keyopt",
        "rsa_padding_mode:oaep",
        "-keyopt",
        "rsa_oaep_md:sha256",
        "-out",
        out,
    ]
    with sp.Popen(args, stdin=sp.PIPE) as proc:
        with proc.stdin as stream, binary.open("rb") as src:
            stream.write(header + b"\n")
            shutil.copyfileobj(src, stream)
        require(proc.wait() == 0, "encryption")
    return digest(out)


def main() -> None:
    os.umask(0o077)
    env = os.environ
    fields(
        dict(env),
        GITHUB_ACTIONS="true",
        RUNNER_OS="Linux",
        GITHUB_JOB="rebuild",
        GITHUB_REPOSITORY=REPO,
        GITHUB_REF="refs/heads/" + BRANCH,
        GITHUB_EVENT_NAME="workflow_dispatch",
        GITHUB_WORKFLOW_SHA=env["GITHUB_SHA"],
        GITHUB_WORKSPACE=str(ROOT),
        RUNNER_TEMP=str(WORK.parent),
    )
    WORK.mkdir()
    recipient = certificate(env["PUBLIC_RECIPIENT"], WORK / "recipient.pem")
    require(not sp.check_output(["git", "status", "--porcelain"], cwd=ROOT), "dirty checkout")
    require(digest(ROOT / PATCH) == OBSERVER, "observer")
    sp.run(["git", "apply", PATCH], cwd=ROOT, check=True)
    inputs = source(ROOT, WORK / "index")
    check_source(inputs)
    sp.run("rustup toolchain install 1.97 --profile minimal --no-self-update".split(), check=True)
    tools = sp.check_output(["rustc", "+1.97", "-Vv"]) + sp.check_output(["cargo", "+1.97", "-V"])
    require(sha(tools) == TOOLS, "toolchain")
    target = WORK / "target"
    flags = {
        k: v
        for k, v in env.items()
        if k
        in (
            "RUSTFLAGS",
            "CARGO_ENCODED_RUSTFLAGS",
            "RUSTC_WRAPPER",
            "RUSTC_WORKSPACE_WRAPPER",
            "CARGO_BUILD_RUSTFLAGS",
            "CARGO_TARGET_X86_64_UNKNOWN_LINUX_GNU_RUSTFLAGS",
            "CARGO_TARGET_X86_64_UNKNOWN_LINUX_GNU_LINKER",
        )
        or k.startswith("CARGO_PROFILE_RELEASE_")
    }
    require(not flags and not target.exists(), "build overrides or reused target")
    sp.run(
        BUILD,
        cwd=ROOT / "spock",
        env=dict(env, CARGO_TARGET_DIR=str(target), PWD=str(ROOT / "spock")),
        check=True,
    )
    check_source(source(ROOT, WORK / "index"))
    record = dict(
        driver=env["GITHUB_SHA"],
        run=int(env["GITHUB_RUN_ID"]),
        attempt=int(env["GITHUB_RUN_ATTEMPT"]),
        job=env["GITHUB_JOB"],
        recipient=recipient,
        source=inputs,
        revision=label(target),
        cwd=str(ROOT / "spock"),
        target=str(target),
        argv=BUILD,
        flags=flags,
        tools=tools.decode(),
        image=env["ImageVersion"],
        git=sp.check_output(["git", "--version"], text=True).strip(),
        linker=sp.check_output(["ld", "--version"], text=True).splitlines()[0],
    )
    require(record["revision"] == LABEL, f"build script revision {record['revision']!r}")
    print(MARKER + seal(WORK, target / "release/spock", record))


if __name__ == "__main__":
    main()
