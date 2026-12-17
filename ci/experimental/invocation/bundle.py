"""Build and check the unsigned #273 archive. Never execute or extract downloaded members."""

import gzip
import hashlib
import json
from pathlib import Path
import re
import sys
import tarfile

from provenance import canonical, require, unique
from rebuild import digest

IMAGE = "ghcr.io/vrai-lang/fragment-ci@sha256:d02cc3ffa84a9205358ea8d218a0616546ed2f70649d2f28e5a2d72b339fafcf"
TARGET = "x86_64-unknown-linux-gnu"
FEATURE = "experimental-certified-run"
ARCHIVE = f"spock-{TARGET}.tar.gz"
MEMBERS = {"spock": 0o755, "ast_dump": 0o755, "certified-check": 0o755, "build.txt": 0o644}


def identity(commit: str) -> dict[str, str]:
    require(bool(re.fullmatch("[a-f0-9]{40}", commit)), "expected full source commit")
    return dict(commit=commit, image=IMAGE, target=TARGET, profile="release", feature=FEATURE)


def sums(hashes: dict[str, str]) -> bytes:
    return "".join(f"{value}  {name}\n" for name, value in hashes.items()).encode()


def checksums(tools: Path, archive: Path) -> bytes:
    return sums({name: digest(tools / name) for name in MEMBERS} | {ARCHIVE: digest(archive)})


def pack(tools: Path, out: Path) -> None:
    out.mkdir()
    archive = out / ARCHIVE
    with archive.open("xb") as raw, gzip.GzipFile("", "wb", fileobj=raw, mtime=0) as gz:
        with tarfile.open(fileobj=gz, mode="w|", format=tarfile.USTAR_FORMAT) as tar:
            for name, mode in MEMBERS.items():
                path = tools / name
                info = tarfile.TarInfo(name)  # Fixed zero uid, gid, mtime and empty owner names.
                info.mode, info.size = mode, path.stat().st_size
                with path.open("rb") as src:
                    tar.addfile(info, src)
    (out / "SHA256SUMS").write_bytes(checksums(tools, archive))


def inventory(directory: Path, commit: str) -> dict[str, str]:
    archive = directory / ARCHIVE
    hashes = {}
    with tarfile.open(archive, "r:gz") as tar:
        require(tar.getnames() == list(MEMBERS), "unexpected archive members")
        for info in tar.getmembers():
            require(info.isfile() and info.mode == MEMBERS[info.name] and info.size > 0,
                    f"invalid member: {info.name}")
            with tar.extractfile(info) as src:
                hashes[info.name] = hashlib.file_digest(src, "sha256").hexdigest()
        with tar.extractfile("build.txt") as src:
            metadata = json.load(src, object_pairs_hook=unique)
        require(all(metadata.get(k) == v for k, v in identity(commit).items()),
                "wrong source identity or recipe")
    hashes[ARCHIVE] = digest(archive)
    require(sums(hashes) == (directory / "SHA256SUMS").read_bytes(), f"stale SHA256SUMS in {directory}")
    return hashes


def compare(commit: str, first: Path, second: Path, report: Path | None = None) -> int:
    require(not first.samefile(second), "need two builds")
    a, b = inventory(first, commit), inventory(second, commit)
    print(f"{first}\n{sums(a).decode()}{second}\n{sums(b).decode()}", flush=True)
    changed = [name for name in a if a[name] != b[name]]
    if changed:
        print("not reproducible: " + ", ".join(changed), file=sys.stderr)
        return 1
    if report is not None:
        report.write_bytes(canonical(dict(identity(commit), first=a, second=b)) + b"\n")
    print(f"reproduced {ARCHIVE} at {commit}")
    return 0


if __name__ == "__main__":
    try:
        _, command, revision, *paths = sys.argv
        require(command == "compare" and len(paths) in (2, 3), "expected compare SHA FIRST SECOND [REPORT]")
        sys.exit(compare(revision, *map(Path, paths)))
    except (OSError, ValueError, tarfile.TarError) as exc:
        print(f"invalid release: {exc}", file=sys.stderr)
        sys.exit(2)
