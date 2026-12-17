"""Build the unmodified #273 tools in a fresh, digest-pinned Linux container."""

import mmap
import os
from pathlib import Path
import re
import shutil
import subprocess as sp
import sys
from tempfile import TemporaryDirectory
import tomllib

from bundle import ARCHIVE, FEATURE, IMAGE, TARGET, identity, inventory, pack
from provenance import canonical, require, sha
from rebuild import TOOLS, digest, label

ROOT = Path(__file__).resolve().parents[3]
DRIVER = Path(__file__).relative_to(ROOT)
PIPELINE = ROOT / "formal/Pipeline"
SPOCK = ROOT / "spock"
LOCK = SPOCK / "Cargo.lock"
RUST = "+1.97"  # Alias in the pinned image. Check both tools against the reviewed build.


def output(*args: str | Path, cwd: Path = ROOT) -> str:
    return sp.check_output(args, cwd=cwd, text=True).strip()


def clean(commit: str, *, initial: bool) -> None:
    require(output("git", "rev-parse", "HEAD") == commit, "wrong checkout")
    flags = ["--ignored"] if initial else []
    require(not output("git", "status", "--porcelain", "--untracked-files=all", *flags),
            "expected a clean clone without build products")


def container(commit: str, out: Path, control: bool) -> None:
    identity(commit)
    clean(commit, initial=True)
    require((ROOT / ".git").is_dir() and not out.is_relative_to(ROOT), "use a clone and external output")
    out.mkdir()
    # Vary the host checkout, but give all compilers (including build scripts)
    # the same logical paths. No host caches, credentials or Git config.
    sp.run(["docker", "run", "--rm", "--platform=linux/amd64",
            "-v", f"{ROOT}:/input:ro", "-v", f"{out}:/output", IMAGE,
            "bash", "-euc", 'cp -R /input /src && cd /src && exec python3 -EsBu "$@"',
            "build", DRIVER, "inside", commit, "/output/bundle", *(["control"] if control else [])],
           check=True)


def runtime(tools: Path) -> dict[str, str]:
    libs = set()
    for exe in (tools / "spock", tools / "ast_dump", tools / "certified-check", Path(sys.executable)):
        listing = output("ldd", exe)
        require("not found" not in listing, f"missing runtime library for {exe.name}")
        libs.update(re.findall(r"(/\S+) \(0x", listing))
    return {path: digest(Path(path)) for path in sorted(libs)}


def rust(commit: str, tools: Path, control: bool) -> str:
    target = Path("/target")
    target.mkdir()
    os.environ["CARGO_TARGET_DIR"] = str(target)
    cargo = ["cargo", RUST]
    sp.run([*cargo, "fetch", "--locked", "--target", TARGET], cwd=SPOCK, check=True)
    build = [*cargo, "build", "--release", "--frozen"]
    feature = ["--features", FEATURE]
    dump = [*build, "-p", "spock_types", "--example", "ast_dump"]
    sp.run([*build, "-p", "spock-cli", "--bin", "spock", *feature], cwd=SPOCK, check=True)
    sp.run([*dump, *feature], cwd=SPOCK, check=True)
    binary = tools / "spock"
    shutil.copy(target / "release/spock", binary)
    shutil.copy(target / "release/examples/ast_dump", tools / "ast_dump")
    version = tomllib.loads((SPOCK / "Cargo.toml").read_text())["workspace"]["package"]["version"]
    require(label(target) == commit and output(binary, "--version") == f"spock {version} ({commit})",
            "build.rs or CLI revision mismatch")
    log, = (target / "release/build").glob("spock-cli-*/output")
    require(f"cargo:rustc-env=SPOCK_LOCKFILE={LOCK}" in log.read_text().splitlines(),
            "build.rs chose a different workspace lockfile")
    with binary.open("rb") as data, mmap.mmap(data.fileno(), 0, access=mmap.ACCESS_READ) as elf:
        for source in (LOCK, SPOCK / "crates/spock/src/certified_run.py"):
            require(elf.find(source.read_bytes()) >= 0, f"missing embedded {source.name}")
    if control:
        sp.run(dump, cwd=SPOCK, check=True)  # Real feature drift, kept out of both candidates.
        shutil.copy(target / "release/examples/ast_dump", tools.parent / "ordinary-ast_dump")
    shutil.rmtree(target)  # Leave disk space for the clean Lake build.
    return version


def negative(commit: str, tools: Path, candidate: Path) -> None:
    changed = tools.parent / "changed"
    shutil.copy(tools.parent / "ordinary-ast_dump", tools / "ast_dump")
    pack(tools, changed)
    result = sp.run([sys.executable, "-EsB", Path(__file__).with_name("bundle.py"), "compare",
                     commit, candidate, changed], text=True, stderr=sp.PIPE)
    expected = f"not reproducible: ast_dump, {ARCHIVE}"
    require(result.returncode == 1 and result.stderr.strip() == expected,
            f"wrong result for changed feature: {result.returncode} {result.stderr}")
    print(f"changed feature rejected (exit 1): {expected}")


def build(commit: str, out: Path, control: bool) -> None:
    require(ROOT == Path("/src") and out == Path("/output/bundle"), "use the container recipe")
    clean(commit, initial=True)
    os.environ.update(LC_ALL="C.UTF-8", TZ="UTC", CARGO_INCREMENTAL="0", CARGO_BUILD_JOBS="2",
                      LEAN_NUM_THREADS="2", SOURCE_DATE_EPOCH=output("git", "log", "-1", "--format=%ct"),
                      GIT_CONFIG_COUNT="1", GIT_CONFIG_KEY_0="core.abbrev", GIT_CONFIG_VALUE_0="40")
    compiler = output("rustc", RUST, "-Vv") + "\n" + output("cargo", RUST, "-V") + "\n"
    require(sha(compiler.encode()) == TOOLS and f"host: {TARGET}" in compiler, "unexpected Rust toolchain")
    require((PIPELINE / "lean-toolchain").read_bytes() == Path("/opt/fragment/lean-toolchain").read_bytes(),
            "Lean pin differs from image")
    with TemporaryDirectory() as tmp:
        tools = Path(tmp) / "tools"
        tools.mkdir()
        version = rust(commit, tools, control)
        sp.run(["lake", "build", "certified-check"], cwd=PIPELINE, check=True)
        sp.run(["lake", "env", "lean", "../experimental/certified/Audit.lean"], cwd=PIPELINE, check=True)
        shutil.copy(PIPELINE / ".lake/build/bin/certified-check", tools / "certified-check")
        clean(commit, initial=False)
        metadata = dict(identity(commit), version=version, rust=compiler, lock=digest(LOCK),
                        epoch=int(os.environ["SOURCE_DATE_EPOCH"]), runtime=runtime(tools),
                        lean=output("lean", "--version", cwd=PIPELINE),
                        lake=output("lake", "--version", cwd=PIPELINE),
                        python=sys.version, cc=output("cc", "--version").splitlines()[0],
                        linker=output("ld", "--version").splitlines()[0],
                        trees={p: output("git", "rev-parse", f"HEAD:{p}") for p in ("spock", "formal")},
                        manifests={str(p.relative_to(ROOT)): digest(p)
                                   for p in (ROOT / "formal").glob("*/lake-manifest.json")})
        (tools / "build.txt").write_bytes(canonical(metadata) + b"\n")
        pack(tools, out)
        inventory(out, commit)
        print((tools / "build.txt").read_text(), (out / "SHA256SUMS").read_text())
        if control:
            negative(commit, tools, out)


if __name__ == "__main__":
    os.environ["GIT_NO_REPLACE_OBJECTS"] = "1"
    _, mode, revision, directory, *options = sys.argv
    require(options in ([], ["control"]), "expected optional control")
    {"build": container, "inside": build}[mode](revision, Path(directory).resolve(), bool(options))
