"""Cold, serial verification inside one resource-limited service."""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from limits import check_limits
from gate import ANCHOR, AUDIT, HEAD, LOCK, PARENT, PINS, checked, compiler, pins, require
import hosted

RELEASE = "7289597a44543246c9227b8cae501767e095ce17f6d448b95fc4a8dc97268f6d"
ARCHIVE = "https://github.com/leanprover/lean4/releases/download/v4.35.0/lean-4.35.0-linux.tar.zst"
DELTAS = (
    ("parent.patch", "ed1f37ab15a2d01e801daec3625ea7f7c0275af2cf61fb6fa97c3c6eb43cc507", PARENT),
    ("candidate.patch", "dbd33756ecf3959b6745e0a625143c178c58fd06afea0293dc1142fab9794454", HEAD),
)


def sha(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def cold(root):
    for _, dirs, names in os.walk(root):
        if ".git" in dirs:
            dirs.remove(".git")
        require(".lake" not in dirs + names and not any(name.endswith(
            (".olean", ".ilean", ".olean.private", ".olean.server")) for name in names),
            "inherited build products")


def fetch(root, url, rev):
    root.mkdir()
    for args in (("init", "-q"), ("remote", "add", "origin", url),
                 ("fetch", "--no-tags", "--depth=1", "origin", rev),
                 ("checkout", "--detach", rev)):
        hosted.git(root, *args)
    require(hosted.checkout(root) == rev and hosted.git(root, "remote", "get-url", "origin") == url,
            "unexpected checkout")
    cold(root)


def reconstruct(root, subject):
    require(subject in (PARENT, HEAD), "unknown source")
    for filename, expected, tree in DELTAS:
        patch = HERE / filename
        checked(patch, expected)
        hosted.git(root, "apply", "--index", "--unidiff-zero", "--whitespace=error", str(patch))
        hosted.source_tree(root, tree)
        if tree == subject:
            return
    raise ValueError("missing delta")


def prepare(root, subject):
    fetch(root, "https://github.com/vrai-lang/vrai.git", ANCHOR)
    reconstruct(root, subject)
    project = root / hosted.PROJECT
    raw = checked(project/"lake-manifest.json", LOCK)
    pins(raw, PINS["git"])
    packages = project/".lake/packages"
    packages.mkdir(parents=True)
    for row in json.loads(raw)["packages"]:
        if row["type"] == "git":
            require(row["subDir"] is None and row["url"].startswith("https://github.com/"), "origin")
            fetch(packages/row["name"], row["url"], row["rev"])
    require({p.name for p in packages.iterdir()} == set(PINS["git"]), "package inventory")
    hosted.verify(root, subject, fresh=True)


def toolchain(work):
    archive = work/"lean.tar.zst"
    with archive.open("xb") as f:
        subprocess.run(["curl", "-fsSL", "--proto", "=https", "--proto-redir", "=https",
                        "--max-time", "900", ARCHIVE], stdout=f, check=True)
    require(sha(archive) == RELEASE, "wrong Lean archive")
    tool = work/"tool"
    tool.mkdir()
    subprocess.run(["tar", "--zstd", "--strip-components=1", "-xf", archive], cwd=tool, check=True)
    os.environ["PATH"] = str(tool/"bin") + ":/usr/bin:/bin"
    for binary in ["lean", "lake"]:
        require((tool/"bin"/binary).resolve(strict=True).is_relative_to(tool), "foreign tool")
    prefix = subprocess.check_output(["lean", "--print-prefix"], text=True).strip()
    require(Path(prefix).resolve(strict=True) == tool, "wrong sysroot")
    return compiler(subprocess.check_output(["lean", "--version"], text=True))


def provision(work, selected, subjects):
    (work/"limits-ok").touch(exist_ok=False)
    # Direct release binaries only. Never enter the path packages' own toolchains.
    os.environ.clear()
    os.environ.update(selected, HOME=str(work), PATH="/usr/bin:/bin", LANG="C.UTF-8",
                      GIT_CONFIG_NOSYSTEM="1", GIT_CONFIG_GLOBAL="/dev/null", GIT_NO_REPLACE_OBJECTS="1",
                      GIT_TERMINAL_PROMPT="0", GIT_NO_LAZY_FETCH="1", LEAN_NUM_THREADS="1",
                      MAKEFLAGS="-j1", CMAKE_BUILD_PARALLEL_LEVEL="1", PYTHONDONTWRITEBYTECODE="1")
    for stage, subject in subjects:
        (work/("prepare-" + stage)).touch(exist_ok=False)
        prepare(work/stage, subject)
    subprocess.run([sys.executable, "-I", "-B", "-O", HERE/"controls.py",
                    work/"parent"/hosted.PROJECT/"lake-manifest.json"], check=True)
    (work/"controls-ok").touch(exist_ok=False)
    (work/"release").touch(exist_ok=False)
    return toolchain(work)


def main():
    selected = check_limits()
    mode = hosted.checked_mode(os.environ["VEIL_MODE"])
    work = Path.cwd()
    revision = provision(work, selected, (("parent", PARENT), ("candidate", HEAD)))
    output = work/"checks"
    receipt_sha = hosted.execute(work/"parent", work/"candidate", output, mode)
    receipt = output/"verified.json"
    record = json.loads(checked(receipt, receipt_sha))
    require(record["mode"] == mode, "wrong Lake mode")
    require((record["parent"], record["candidate"], record["audit"], record["stages"]["compiler"]) ==
            (PARENT, HEAD, AUDIT, revision), "wrong receipt")
    for tag, subject in (("parent", PARENT), ("candidate", HEAD)):
        require(record["stages"][tag+"-pins"] == PINS["git"], tag)
        hosted.verify(work/tag, subject)
    check_limits()
    hosted.save(work/"complete.json", dict(receipt=receipt_sha, release=RELEASE, mode=mode))


if __name__ == "__main__":
    main()
