"""Inputs and artifact boundaries for the experimental hosted #273 job."""

import argparse
import os
import subprocess
import tarfile
from pathlib import Path

import binding as b


def git(repo: Path, *args: str) -> str:
    return subprocess.check_output(["git", "-C", repo, *args], text=True).strip()


def context(base: Path, pilot: Path, head: str) -> dict:
    for repo, revision in ((base, b.BASE), (pilot, head)):
        b.require(repo.resolve() == Path(git(repo, "rev-parse", "--show-toplevel")),
                  "expected checkout root")
        b.require(git(repo, "rev-parse", "HEAD") == revision, "checkout revision")
        b.require(not git(repo, "status", "--porcelain", "--ignored"), "dirty checkout")
    b.require(base.resolve() != pilot.resolve(), "separate checkouts required")
    b.require(git(base, "rev-parse", "--is-shallow-repository") == "false", "shallow base")
    short = git(base / "spock", "rev-parse", "--short", "HEAD")
    b.require(7 <= len(short) <= 40 and b.BASE.startswith(short), "Git abbreviation")
    source = b.read(base / "spock" / b.ENTRY)
    request = b.read(pilot / "research/invocation-binding/request.json")
    b.require(b.sha(request) == b.REQUEST, "request drift")
    b.require(source == b.read(pilot / "spock" / b.ENTRY) and
              b.sha(source) == b.decode(request)["sources"][b.ENTRY], "source drift")
    return dict(base=b.BASE, pilot=head, short=short, request_sha256=b.REQUEST,
                source_sha256=b.sha(source), lock_sha256=b.sha(b.read(base / "spock/Cargo.lock")))


def hosted(action: str) -> None:
    env = os.environ
    b.require(env["RUNNER_ENVIRONMENT"] == "github-hosted" and env["RUNNER_OS"] == "Linux"
              and env["GITHUB_REF"] == "refs/heads/codex/evidence-273", "wrong runner or ref")
    workspace = Path(env["GITHUB_WORKSPACE"]).resolve(strict=True)
    root = Path(env["RUNNER_TEMP"]).resolve(strict=True) / "invocation-binding"
    b.require(workspace / "pilot" == b.HERE.parents[1] and workspace not in root.parents,
              "unexpected runner paths")
    info = context(workspace / "base", workspace / "pilot", env["GITHUB_SHA"])
    info.update(run=env["GITHUB_RUN_ID"], attempt=env["GITHUB_RUN_ATTEMPT"])
    ref = root / "reference"
    if action == "prepare":
        root.mkdir(mode=0o700)
        ref.mkdir()
        (root / "evidence").mkdir()
        (ref / "context.json").write_bytes(b.encode(info))
        return

    b.require(b.read(ref / "context.json") == b.encode(info), "build context changed")
    release = root / "target/release"
    cli, ast = release / "spock", release / "examples/ast_dump"
    digest = b.sha(b.read(cli))
    # Derive the expected version from the exact checkout used by build.rs.
    # Never use the observed --version response to construct a pin.
    version = f"spock 0.15.0 ({info['short']})"
    pins = dict(provenance="hosted-pin", revision=b.BASE, version=version,
                release_sha256=digest, executable_sha256=digest,
                ast_revision=b.BASE, ast_sha256=b.sha(b.read(ast)))
    with (ref / "build.json").open("xb") as file:
        file.write(b.encode(pins))
    print(b.encode(info).decode())
    print(b.encode(pins).decode())


def pack(root: Path) -> None:
    # A failed capture may have an unexpected inventory. Never follow links
    # out of it, include special files or glob the parent of a missing path.
    b.require(root.is_dir() and not root.is_symlink(), "invalid scratch directory")
    for name in ("reference", "evidence"):
        directory = root / name
        b.require(directory.is_dir() and not directory.is_symlink(), "invalid artifact directory")
        with tarfile.open(root / f"{name}.tar", "x") as archive:
            for path in sorted(directory.rglob("*")):
                b.require(not path.is_symlink(), "indirect artifact")
                if path.is_dir():
                    continue
                b.require(path.is_file() and path.stat().st_nlink == 1, "invalid artifact")
                archive.add(path, arcname=path.relative_to(root), recursive=False)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(allow_abbrev=False)
    parser.add_argument("--experimental", action="store_true", required=True)
    parser.add_argument("action", choices=("prepare", "pin", "pack"))
    parser.add_argument("root", nargs="?", type=Path)
    args = parser.parse_args()
    if args.action == "pack":
        if args.root is None:
            parser.error("pack requires a scratch directory")
        pack(args.root)
        for artifact in ("reference.tar", "evidence.tar"):
            print(artifact, b.sha(b.read(args.root / artifact)))
    else:
        hosted(args.action)
