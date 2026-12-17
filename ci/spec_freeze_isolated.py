"""Linux CI boundary for F0024. Build and verify in separate containers."""

from functools import cache
import json
import os
from pathlib import Path
import shutil
import stat
import subprocess
import sys
import tempfile
from time import sleep
import tomllib

import spec_freeze


# The runner supplies the base-pinned toolchain at /tool. Neither phase uses
# the image's bundled Lean or inherits the host's registry credentials.
IMAGE = "ghcr.io/vrai-lang/fragment-ci@sha256:d02cc3ffa84a9205358ea8d218a0616546ed2f70649d2f28e5a2d72b339fafcf"


@cache
def pull_image() -> None:
    """Fetch once per checker process, before any candidate code runs."""
    for attempt in range(1, 4):
        try:
            subprocess.run(["docker", "pull", "--quiet", IMAGE], check=True, timeout=300,
                           stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL)
            return
        except (subprocess.CalledProcessError, subprocess.TimeoutExpired) as exc:
            message = f"spec-freeze infrastructure: Docker pull of {IMAGE} failed"
            if attempt == 3:
                raise OSError(f"{message} after 3 attempts: {exc}") from exc
            delay = 5 * attempt
            print(f"{message} on attempt {attempt}, retrying in {delay}s", file=sys.stderr)
            sleep(delay)


def stage(trusted: Path, head: Path, src: Path, root: str) -> list[str]:
    """Accept only base-pinned local TOML packages and regular head sources."""
    pending = [root]
    packages = []
    while pending:
        name = pending.pop()
        if name in packages:
            continue
        base, subject, dest = trusted / name, head / name, src / name
        if any(p.is_symlink() or not p.is_dir() for p in (base, subject)):
            raise ValueError(f"expected a base and head package for {name}")
        for path in subject.rglob("*"):
            if path.is_symlink() or path.name in (".lake", "lakefile.lean"):
                raise ValueError(f"unsupported package input: {path}")
        dest.mkdir(parents=True)
        for file in ("lean-toolchain", "lakefile.toml", "lake-manifest.json"):
            before, after = base / file, subject / file
            if (before.is_symlink() or not before.is_file() or not after.is_file()
                    or before.read_bytes() != after.read_bytes()):
                raise ValueError(f"missing or changed {file} in {name}")
            shutil.copyfile(before, dest / file)
        if (dest / "lean-toolchain").read_bytes() != (trusted / root / "lean-toolchain").read_bytes():
            raise ValueError(f"inconsistent toolchain in {name}")
        config = tomllib.loads((dest / "lakefile.toml").read_text())
        for dep in config.get("require", []):
            pkg = dep["name"]
            if not pkg.isidentifier() or dep.get("path") != f"../{pkg}":
                raise ValueError(f"nonlocal Lake dependency in {name}")
            pending.append(pkg)
        manifest = json.loads((dest / "lake-manifest.json").read_text())
        for dep in manifest["packages"]:
            pkg = dep["name"]
            if (dep["type"] != "path" or not pkg.isidentifier()
                    or (dest / dep["dir"]).resolve() != src / pkg
                    or dep["configFile"] != "lakefile.toml"):
                raise ValueError(f"nonlocal Lake manifest entry in {name}")
            pending.append(pkg)
        for path in subject.rglob("*.lean"):
            rel = path.relative_to(subject)
            (dest / rel).parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(path, dest / rel)
        (dest / ".lake").mkdir()
        packages.append(name)
    return packages


def collect(build: Path, src: Path, objects: Path, packages: list[str], module: str) -> None:
    """After the builder exits, copy only module data with matching source paths."""
    objects.mkdir()
    for pkg in packages:
        tree = build / pkg
        lib = tree / "build/lib/lean"
        for path in tree.rglob("*"):
            mode = path.lstat().st_mode
            if stat.S_ISDIR(mode):
                continue
            if not stat.S_ISREG(mode) or path.is_relative_to(tree / "build/bin"):
                raise ValueError(f"unexpected build output: {path}")
            if not path.is_relative_to(lib):
                continue
            rel = path.relative_to(lib)
            suffix = "".join(rel.suffixes)
            if suffix not in (".olean", ".olean.server", ".olean.private", ".ir", ".ir.sig"):
                continue
            source = rel.with_name(rel.name.removesuffix(suffix) + ".lean")
            if (source.parts[0] not in (pkg, pkg + ".lean")
                    or not (src / pkg / source).is_file() or (objects / rel).exists()):
                raise ValueError(f"unexpected module: {rel}")
            (objects / rel).parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(path, objects / rel)
    if not (objects / Path(*module.split(".")).with_suffix(".olean")).is_file():
        raise ValueError("missing compiled target")


def container(toolchain: Path, cwd: str, mounts: list[str], command: list[str]) -> None:
    # Neither phase gets the runner workspace, credentials, network or Docker socket.
    # Never forward candidate stdout as Actions workflow commands.
    if os.getuid() == 0:
        raise ValueError("run the freeze as an unprivileged Linux user")
    pull_image()
    args = ["docker", "run", "--pull=never", "--rm", "--network=none", "--read-only",
            "--cap-drop=ALL", "--security-opt=no-new-privileges", "--pids-limit=512",
            "--user", f"{os.getuid()}:{os.getgid()}", "--tmpfs", "/tmp:mode=1777",
            "--workdir", cwd, "-e", "HOME=/tmp", "-e", "PATH=/tool/bin:/usr/bin:/bin",
            "-v", f"{toolchain}:/tool:ro"]
    for mount in mounts:
        args.extend(["-v", mount])
    if cwd == "/check":
        args.extend(["-e", "LEAN_PATH=/tool/lib/lean:/objects"])
    subprocess.run([*args, IMAGE, *command], check=True,
                   stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)


def verify(trusted: Path, head: Path, spec: dict) -> str:
    pkg, module = spec["package"], spec["module"]
    with tempfile.TemporaryDirectory() as temp:
        root = Path(temp).resolve()
        src, build, objects, output = (root / p for p in ("src", "build", "objects", "check"))
        packages = stage(trusted, head, src, pkg)
        # Resolve elan only in the clean base checkout, before starting any build.
        pin = (trusted / pkg / "lean-toolchain").read_text().strip()
        subprocess.run(["elan", "toolchain", "install", pin], cwd=trusted, check=True)
        lean = subprocess.check_output(["elan", "which", "lean"], cwd=trusted / pkg,
                                       env={**os.environ, "ELAN_TOOLCHAIN": pin}, text=True)
        toolchain = Path(lean.strip()).resolve(strict=True).parents[1]
        output.mkdir()
        extractor = output / "SpecFreeze.lean"
        shutil.copyfile(trusted / extractor.name, extractor)
        (output / "targets").write_text("\n".join([module, *spec["targets"]]) + "\n")
        mounts = [f"{src}:/src:ro"]
        for name in packages:
            (build / name).mkdir(parents=True)
            mounts.append(f"{build / name}:/src/{name}/.lake:rw")
        container(toolchain, f"/src/{pkg}", mounts, ["/tool/bin/lake", "build", f"+{module}:olean"])
        collect(build, src, objects, packages, module)
        # No Lake, package environment, native plugins or writable build mount here.
        container(toolchain, "/check", [
            f"{objects}:/objects:ro", f"{output}:/check:rw",
            f"{extractor}:/check/SpecFreeze.lean:ro", f"{output / 'targets'}:/check/targets:ro",
        ], ["/tool/bin/lean", "-j1", "-s", "32768", "-R", "/check", "/check/SpecFreeze.lean"])
        return spec_freeze.digest(spec, output, recording=False)
