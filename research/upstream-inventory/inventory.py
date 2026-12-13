"""Offline comparison of upstream Git trees with Vrai's squash imports."""
import argparse
import hashlib
import os
import re
import subprocess
import tempfile
import tomllib
from collections import Counter
from pathlib import Path

VRAI = "68c866b25fc90dd28d6ae40cca40176ce58627d0"
PERF = "e8cf7034b34d8b755793f15f5ba43c8313d893c9"
IMPORT = "5e74e1ce6193b9cd7208ac11952cffbc5475f43f"
RELEASE_016 = "d0c9d4501b0873ec6705ec94af1e9666d6ae63e1"
RELEASE_017 = "43eac45ed70fa17f063b2670107b8b53f637ad7b"
TARGET = "53d7304e4dc959c2cdd231c42d91583f27237dcc"
MIRROR = Path.home() / ".local/share/vrai-evidence/spock-upstream.git"
Tree = dict[str, str]


def git_bytes(repo: Path, *args: str) -> bytes:
    return subprocess.check_output(
        ["git", "--no-replace-objects", "-C", repo, *args],
        env={**os.environ, "GIT_ALLOW_PROTOCOL": "file", "GIT_NO_LAZY_FETCH": "1"},
    )


def git(repo: Path, *args: str) -> str:
    return git_bytes(repo, *args).decode().rstrip("\n")


def tree(repo: Path, ref: str) -> Tree:
    # Compare mode, type and object ID. A move counts as deletion plus addition.
    entries = git(repo, "ls-tree", "-rz", ref).split("\0")
    return {path: meta for meta, path in (e.split("\t", 1) for e in entries if e)}


def changed(before: Tree, after: Tree) -> set[str]:
    return {p for p in before.keys() | after.keys() if before.get(p) != after.get(p)}


def status(before: Tree, after: Tree, path: str) -> str:
    if path not in before:
        return "A"
    if path not in after:
        return "D"
    return "M" if before[path] != after[path] else "-"


def compare(label: str, base: Tree, upstream: Tree, vendor: Tree, detail: bool) -> None:
    left = changed(base, upstream)
    right = changed(base, vendor)
    both = left & right
    different = both & changed(upstream, vendor)
    print(f"| {label} | {len(left)} | {len(right)} | {len(both)} | "
          f"{len(both - different)} | {len(different)} |")
    if detail:
        for path in sorted(left | right):
            print(status(base, upstream, path), status(base, vendor, path),
                  "divergent" if path in different else "shared" if path in both else "-", path)
    if label == "import":
        for group in (both, different):
            print(sorted(Counter(status(base, upstream, p) + status(base, vendor, p)
                                 for p in group).items()))
        groups = Counter(p.split("/")[1] if p.startswith("crates/") else "other"
                         for p in different)
        print("Divergent:", sorted(groups.items()))
        print("Identical under:", sorted(Counter(p.split("/")[0] for p in both - different).items()))
        for p in sorted(different):
            print("Divergent path:", p)


def inventory(repo: Path, detail: bool) -> None:
    root = Path.cwd()
    git(root, "clone", "--quiet", "--no-hardlinks", "--no-checkout", str(MIRROR), str(repo))
    releases = {RELEASE_016: "v0.16.0", RELEASE_017: "v0.17.0"}
    for expected, tag in releases.items():
        actual = git(repo, "rev-parse", "--verify", f"refs/tags/{tag}^{{commit}}")
        if actual != expected:
            raise SystemExit(f"{tag} resolves to {actual}, expected {expected}")

    vendor = tree(root, VRAI + ":spock")
    target = tree(repo, TARGET)
    print("Vrai", VRAI, "target", TARGET)
    for pin, receipt in [(PERF, "114f17fa"), (IMPORT, "c83c8767")]:
        git(root, "merge-base", "--is-ancestor", receipt, VRAI)
        subject = git(root, "show", "-s", "--format=%H %s", receipt)
        if pin[:7] not in subject or git(repo, "rev-parse", pin[:7]) != pin:
            raise ValueError(subject)
        print(subject, pin)
        before = tree(repo, pin + "^" if pin == PERF else PERF)
        after = tree(repo, pin)
        imported = tree(root, receipt + ":spock")
        delta = changed(before, after)
        matches = delta - changed(after, imported)
        print("Imported identical:", len(matches), "/", len(delta), sorted(matches))
        print("Reconciled:", sorted(delta - matches))

    git(root, "merge-base", "--is-ancestor", "57d75b34", VRAI)
    print(git(root, "show", "-s", "--format=%H %B", "57d75b34").splitlines()[:3])
    print(git(root, "grep", "exit 2", VRAI, "--", "spock/crates/spock/src/main.rs"))
    print("Perf through v0.16.0", git(repo, "rev-list", "--count", f"{PERF}..{RELEASE_016}"),
          "commits", len(changed(tree(repo, PERF), tree(repo, RELEASE_016))), "paths")
    refs = [PERF, IMPORT, RELEASE_016, RELEASE_017, TARGET]
    for start, end in zip(refs, refs[1:]):
        git(repo, "merge-base", "--is-ancestor", start, end)
        span = f"{start}..{end}"
        package = tomllib.loads(git(repo, "show", end + ":Cargo.toml"))["workspace"]["package"]
        print(releases.get(end, end), end, package["version"],
              git(repo, "rev-list", "--count", span), "commits",
              len(changed(tree(repo, start), tree(repo, end))), "paths")
        if detail:
            print(git(repo, "log", "--format=%H %s", "--name-status", "--no-renames",
                      "--diff-merges=first-parent", span))

    for pin in (PERF, IMPORT):
        print("Base", pin, tomllib.loads(git(repo, "show", pin + ":Cargo.toml"))["workspace"]["package"])
        compare("perf" if pin == PERF else "import", tree(repo, pin), target, vendor, detail)

    print("Target workspace", package)
    lock = git_bytes(repo, "cat-file", "blob", TARGET + ":Cargo.lock")
    print("Cargo.lock", tomllib.loads(lock.decode())["version"],
          git(repo, "rev-parse", TARGET + ":Cargo.lock"), hashlib.sha256(lock).hexdigest())
    print(git(repo, "grep", "-n", "-E", "RUSTUP_TOOLCHAIN:", TARGET, "--", ".github/workflows"))
    print(git(repo, "show", TARGET + ":formal/TypedTLA/lean-toolchain"))
    print(git(repo, "grep", "const SPEC_ERROR:", TARGET, "--", "crates/spock/src/main.rs"))
    print(git(repo, "grep", "-n", "-E", "ExitCode::|let mut (seeds|steps):",
              TARGET, "--", "crates/spock/src/test_cmd.rs",
              "crates/spock_types/src/tests_check.rs"))
    report = root / "docs/research/upstream-017-inventory.md"
    if report.exists():
        for short in sorted(set(re.findall(r"`([0-9a-f]{7})`", report.read_text()))):
            git(repo, "merge-base", "--is-ancestor", short, TARGET)
            print(git(repo, "show", "-s", "--format=%H %s", short))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("summary", "detail"))
    with tempfile.TemporaryDirectory() as tmp:
        inventory(Path(tmp) / "upstream", parser.parse_args().mode == "detail")
