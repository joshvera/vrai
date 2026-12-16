"""Experimental F0024 freeze of a Lean module's selected theorem statements."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile


FORMAL = Path(__file__).resolve().parents[1] / "formal"
MANIFEST = "spec-freeze.json"


def encode(value: dict) -> bytes:
    return (json.dumps(value, indent=2, sort_keys=True) + "\n").encode()


def request(package: str, module: str, targets: list[str]) -> dict:
    if not isinstance(package, str) or not package.isidentifier():
        raise ValueError("expected a package directly under formal/")
    if not isinstance(targets, list) or not targets:
        raise ValueError("expected at least one theorem")
    for name in [module, *targets]:
        if not isinstance(name, str) or not all(
            part.replace("'", "_").isidentifier() for part in name.split(".")
        ):
            raise ValueError(f"expected a qualified Lean identifier, got {name!r}")
    if len(set(targets)) != len(targets):
        raise ValueError("duplicate theorem")
    return {"version": 1, "package": package, "module": module, "targets": sorted(targets)}


def digest(spec: dict, output: Path, recording: bool) -> str:
    audit = (output / "audit").read_text()
    if audit == "sorryAx" and recording:
        print("Recording an unfinished proof. The check will require it to be complete.")
    elif audit != "ok":
        raise ValueError(f"proof audit failed: {audit}")
    result = sha256(encode(spec))
    with (output / "records").open("rb") as stream:
        for chunk in iter(lambda: stream.read(65536), b""):
            result.update(chunk)
    return result.hexdigest()


def capture(formal: Path, spec: dict, recording: bool) -> str:
    package = formal / spec["package"]
    if package.is_symlink() or not (package / "lean-toolchain").is_file():
        raise ValueError(f"expected a pinned Lake package at {package}")
    module = spec["module"]
    subprocess.run(["lake", "build", f"+{module}:olean"], cwd=package, check=True)
    with tempfile.TemporaryDirectory() as tmp:
        output = Path(tmp).resolve()
        source = output / "SpecFreeze.lean"
        shutil.copyfile(formal / source.name, source)
        (output / "targets").write_text("\n".join([module, *spec["targets"]]) + "\n")
        subprocess.run(
            ["lake", "env", "lean", "-j1", "-s", "32768", "-R", output, source],
            cwd=package, check=True,
        )
        return digest(spec, output, recording)


def record(formal: Path, spec: dict) -> None:
    pin = formal / MANIFEST
    if pin.exists() or pin.is_symlink():
        raise ValueError(f"refusing to overwrite {pin}")
    actual = capture(formal, spec, recording=True)
    with pin.open("xb") as stream:
        stream.write(encode({**spec, "sha256": actual}))
    print(f"Recorded {pin} at {actual}")


def check(formal: Path, base: str | None = None, *, trusted: Path | None = None) -> None:
    if formal.is_symlink():
        raise ValueError("formal must be a real directory")
    pin = formal / MANIFEST
    if pin.is_symlink():
        raise ValueError("expected a regular freeze manifest")
    if base is not None:
        # A missing object or invalid base is an error, never an absent pin.
        path = f"formal/{MANIFEST}"
        repo = formal.parent
        if subprocess.check_output(["git", "ls-tree", base, "--", path], cwd=repo):
            original = subprocess.check_output(["git", "show", f"{base}:{path}"], cwd=repo)
            if not pin.is_file() or pin.read_bytes() != original:
                raise ValueError("base freeze manifest removed or replaced")
        elif not pin.exists():
            print("No freeze manifest on either side")
            return
    raw = pin.read_bytes()
    saved = json.loads(raw)
    spec = request(saved["package"], saved["module"], saved["targets"])
    if raw != encode({**spec, "sha256": saved["sha256"]}):
        raise ValueError("invalid or noncanonical freeze manifest")
    if trusted is None:
        actual = capture(formal, spec, recording=False)
    else:
        from spec_freeze_isolated import verify
        actual = verify(trusted, formal, spec)
    if actual != saved["sha256"]:
        raise ValueError(f"spec changed: expected {saved['sha256']}, got {actual}")
    print(f"Verified {pin} at {actual}")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--experimental", action="store_true", required=True)
    actions = parser.add_subparsers(dest="action", required=True)
    freeze = actions.add_parser("record")
    freeze.add_argument("package")
    freeze.add_argument("module")
    freeze.add_argument("targets")
    actions.add_parser("check")
    ci = actions.add_parser("ci")
    ci.add_argument("base")
    ci.add_argument("subject", type=Path)
    args = parser.parse_args()
    if args.action == "record":
        record(FORMAL, request(args.package, args.module, args.targets.split()))
    elif args.action == "check":
        check(FORMAL)
    else:
        check(args.subject / "formal", args.base, trusted=FORMAL)


if __name__ == "__main__":
    try:
        main()
    except (OSError, TypeError, KeyError, ValueError, subprocess.CalledProcessError) as exc:
        sys.exit(f"spec freeze: {exc}")
