"""Experimental F0024 cache fixtures for offline M2 tests."""

import argparse
from functools import cache
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile

ORIGINAL = "21e8aed02535b35faacb25950b1df1008941006f53f0a30b0a4ad310d6d99cf4"
HASH = Path("/private/tmp/vrai-rehash-0ffa094/digest")
CHECKER = Path("/private/tmp/vrai-replay-corruption-2526236/debug/spock")
Files = dict[str, bytes]


def require(ok: bool, reason: str) -> None:
    if not ok:
        raise ValueError(reason)


def pin(path: Path, expected: str) -> None:
    with path.open("rb") as source:
        require(hashlib.file_digest(source, "sha256").hexdigest() == expected, f"wrong SHA-256: {path}")


@cache
def digest(data: bytes) -> str:
    return subprocess.check_output([HASH], input=data, timeout=10).decode().strip()


def encode(value: object) -> bytes:
    return json.dumps(value, ensure_ascii=False, separators=(",", ":")).encode()


def read_tree(root: Path) -> Files:
    result = {}
    for path in root.rglob("*"):
        require(not path.is_symlink(), f"unexpected link: {path}")
        if not path.is_dir():
            require(path.is_file(), f"unexpected entry: {path}")
            result[path.relative_to(root).as_posix()] = path.read_bytes()
    return result


def graph(files: Files) -> str:
    # M1 package.rs composite, fixed ASCII paths without control characters.
    manifest = json.loads(files["manifest.json"])
    rows = [(p, digest(files[p])) for p in sorted(files) if p.startswith("model/")]
    return digest(encode([manifest["entry"], rows, manifest["imports"]]))


def cases() -> dict[str, Files]:
    base = read_tree(Path("../replay-corruption/sealed"))
    require(digest(base["manifest.json"]) == ORIGINAL, "wrong control ID")
    manifest = json.loads(base["manifest.json"])
    done = json.loads(base["done.json"])
    report = json.loads(base["report.json"])
    inputs = done["inputs"]
    rows = done["trace"].split("\n")
    require(len(rows) == 13 and len(inputs) == 12, "wrong control length")
    initial = json.loads(rows[0])
    del initial["state"]["pending"]
    partial = "\n".join([encode(initial).decode(), *rows[1:]])
    receipt = {**manifest["receipt"], "checker_exit": 0}
    edits = {
        "init-no-pending": ("done.json", encode({**done, "trace": partial})),
        "seed": ("manifest.json", encode({**manifest, "seed": 4})),
        "terminal": ("manifest.json", encode({**manifest, "receipt": receipt})),
        "done-seed": ("done.json", encode({**done, "seed": 4})),
        "order": ("done.json", encode({**done, "inputs": [inputs[1], inputs[0], *inputs[2:]]})),
        "duplicate": ("done.json", base["done.json"].replace(b'"seed":3', b'"seed":3,"seed":3')),
        "import-stale": ("model/shared.spock", b"const B: Int = 2;\n"),
        "import": ("model/shared.spock", b"const B: Int = 2;\n"),
    }
    for count in range(13):
        name = "truncated" if count == 12 else f"prefix-{count:02}"
        edits[name] = ("done.json", encode({**done, "trace": "\n".join(rows[:count])}))

    miss, = report["outcome"]["misses"]
    why = miss["why"]
    shorter = {**miss, "why": {**why, "differences": why["differences"][:-1]}}
    for name, misses in [("missing", []), ("repeated", [miss, miss]), ("short", [shorter])]:
        outcome = {**report["outcome"], "misses": misses}
        edits[name] = ("report.json", encode({**report, "outcome": outcome}) + b"\n")

        require(edits[name][1] == base["report.json"].replace(encode([miss]), encode(misses)),
                f"{name}: edited bytes outside misses")
    packages = {"control": base}
    for name, (path, data) in edits.items():
        require(data != base[path], f"{name}: no change")
        files = {**base, path: data}
        if path != "manifest.json":
            updated = {**manifest, "files": {**manifest["files"], path: digest(data)}}
            if name == "import":
                updated["graph"] = graph(files)
            files["manifest.json"] = encode(updated)
        packages[name] = files
    require(len(packages) == 25, "expected 25 packages")
    return packages


def export(root: Path, packages: dict[str, Files]) -> None:
    root.mkdir()
    ids = {}
    for name, files in packages.items():
        ids[name] = digest(files["manifest.json"])
        for path, data in files.items():
            target = root / name / path
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(data)
    (root / "ids.json").write_bytes(encode({"original": ORIGINAL, "computed": ids}) + b"\n")


def verify(root: Path, packages: dict[str, Files]) -> None:
    require({p.name for p in root.iterdir()} == set(packages) | {"ids.json"}, "wrong case set")
    index = root / "ids.json"
    require(not index.is_symlink() and index.read_bytes() == Path("ids.json").read_bytes(),
            "wrong ID inventory")
    ids = json.loads(index.read_bytes())
    require(ids["original"] == ORIGINAL and set(ids["computed"]) == set(packages)
            and len(set(ids["computed"].values())) == 25, "wrong IDs")
    for name, expected in packages.items():
        package = root / name
        files = read_tree(package)
        require(not package.is_symlink() and files == expected, f"{name}: wrong bytes")
        raw = files.pop("manifest.json")
        manifest = json.loads(raw)
        require(digest(raw) == ids["computed"][name], f"{name}: wrong computed ID")
        require((digest(raw) == ORIGINAL) == (name == "control"), f"{name}: original ID")
        require(manifest["files"] == {p: digest(b) for p, b in files.items()}, f"{name}: files")
        files["manifest.json"] = raw
        require((manifest["graph"] == graph(files)) == (name != "import-stale"), f"{name}: graph")
    print("verified 25 packages, 25 file maps, 24 graph matches, 1 original ID match")


def batch(root: Path, packages: dict[str, Files]) -> None:
    pin(CHECKER, "52887403af395e4d58e6e1e09af141c55d0626567e39d1a129e6e5885a3a9e25")
    with CHECKER.open("rb") as binary:
        identity = subprocess.check_output([HASH], stdin=binary, timeout=30).decode().strip()
    print("checker BLAKE3", identity)
    for name, files in packages.items():
        require(json.loads(files["manifest.json"])["checker"]["binary"] == identity,
                f"{name}: checker identity mismatch")
    reference = json.loads(packages["control"]["report.json"])["outcome"]
    for name in packages:
        package = root / name
        # Allow the deliberately repeated identical seed here to isolate batch behavior.
        trace = json.loads((package / "done.json").read_bytes())["trace"]
        saved = json.loads((package / "report.json").read_bytes())["outcome"]
        run = subprocess.run(
            [CHECKER, "trace", "check", "model/cache.spock", "-", "--root", "model",
             "--model", "hook", "--max-states", "4567", "--json"],
            cwd=package, input=trace.encode(), capture_output=True, timeout=30,
        )
        fresh = json.loads(run.stdout)
        outcome = fresh["outcome"]
        same = outcome == saved
        print(name, run.returncode, outcome["kind"], outcome.get("line"), f"same={same}", f"unchecked={fresh['unchecked']}")
        require(fresh["unchecked"] == [], f"{name}: unchecked")
        if name == "prefix-00":
            require(run.returncode == 150 and outcome["message"] == "the trace has no states", name)
        elif name.startswith("prefix-") or name == "truncated":
            require(run.returncode == 0 and outcome["kind"] == "matches", name)
        else:
            require(run.returncode == 14 and outcome == reference, name)
            require(same == (name not in {"missing", "repeated", "short"}), f"{name}: witness")


def regression(root: Path, packages: dict[str, Files]) -> None:
    accepted = []

    def reject(reason: str) -> None:
        try:
            verify(root, packages)
        except ValueError as error:
            require(str(error) == reason, str(error))
            print("rejected", reason)
            return
        print("accepted", reason)
        accepted.append(reason)

    root.mkdir()
    reject("wrong case set")
    root.rmdir()
    export(root, packages)
    index = root / "ids.json"
    inventory = index.read_bytes()
    index.write_bytes(inventory.replace(ORIGINAL.encode(), b"0" * 64))
    reject("wrong ID inventory")
    index.write_bytes(inventory)
    for name, files in packages.items():
        path = root / name / "manifest.json"
        other = "seed" if name != "seed" else "terminal"
        path.write_bytes(packages[other]["manifest.json"])
        reject(f"{name}: wrong bytes")
        path.write_bytes(files["manifest.json"])
    partial = root / "init-no-pending" / "done.json"
    partial.write_bytes(packages["control"]["done.json"])
    reject("init-no-pending: wrong bytes")
    partial.write_bytes(packages["init-no-pending"]["done.json"])

    # Isolate batch preflight from package verification with a wrong checker claim.
    control = packages["control"]
    manifest = json.loads(control["manifest.json"])
    manifest["checker"]["binary"] = "0" * 64
    wrong = {**control, "manifest.json": encode(manifest)}
    try:
        batch(root, {"control": wrong})
    except ValueError as error:
        require(str(error) == "control: checker identity mismatch", str(error))
        print("rejected", error)
    else:
        print("accepted wrong checker identity")
        accepted.append("wrong checker identity")
    require(not accepted, f"accepted {len(accepted)} invalid probes")
    verify(root, packages)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--experimental", required=True, action="store_true", help="experimental fixtures only")
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--export", type=Path)
    mode.add_argument("--verify", type=Path)
    mode.add_argument("--batch", action="store_true")
    mode.add_argument("--regression", action="store_true")
    args = parser.parse_args()
    pin(HASH, "2341355ff24a2f0d9a73ab3d0dfc80443bc07ab69a105c8fb8ef849c9cf0e6ee")
    packages = cases()
    with tempfile.TemporaryDirectory() as temp:
        root = args.export or args.verify or Path(temp) / "packages"
        if args.regression:
            regression(root, packages)
            return
        if not args.verify:
            export(root, packages)
        verify(root, packages)
        if args.batch:
            batch(root, packages)


if __name__ == "__main__":
    main()
