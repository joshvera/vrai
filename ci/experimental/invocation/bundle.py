"""Build and check the unsigned #273 archive. Never execute or extract downloaded members."""

import gzip
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import tarfile

from provenance import REPO, canonical, require, unique
from rebuild import digest

IMAGE = "ghcr.io/vrai-lang/fragment-ci@sha256:d02cc3ffa84a9205358ea8d218a0616546ed2f70649d2f28e5a2d72b339fafcf"
TARGET = "x86_64-unknown-linux-gnu"
FEATURE = "experimental-certified-run"
ARCHIVE = f"spock-{TARGET}.tar.gz"
MEMBERS = {"spock": 0o755, "ast_dump": 0o755, "certified-check": 0o755, "build.txt": 0o644}


def identity(commit: str) -> dict[str, str]:
    require(bool(re.fullmatch("[a-f0-9]{40}", commit)), "expected full source commit")
    return dict(commit=commit, image=IMAGE, target=TARGET, profile="release", feature=FEATURE)


def run_in_image(root: Path, out: Path, *args: str | Path) -> None:
    # Keep the registry pin visible to the CI image audit. The host checkout
    # varies, but every compiler sees the same paths and no host caches.
    subprocess.run(["docker", "run", "--rm", "--platform=linux/amd64",
                    "-v", f"{root}:/input:ro", "-v", f"{out}:/output", IMAGE,
                    "bash", "-euc", 'cp -R /input /src && cd /src && exec python3 -EsBu "$@"',
                    "build", *args], check=True)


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


def subjects(directory: Path, hashes: dict[str, str]) -> dict[str, str]:
    return hashes | {name: digest(directory / name) for name in ("SHA256SUMS", "comparison.json")}


def compare(commit: str, first: Path, second: Path, *, stage: bool = False) -> int:
    require(not first.samefile(second), "need two builds")
    a, b = inventory(first, commit), inventory(second, commit)
    print(f"{first}\n{sums(a).decode()}{second}\n{sums(b).decode()}", flush=True)
    changed = [name for name in a if a[name] != b[name]]
    if changed:
        print("not reproducible: " + ", ".join(changed), file=sys.stderr)
        return 1
    if stage:
        report = dict(identity(commit), first=a, second=b)
        (first / "comparison.json").write_bytes(canonical(report) + b"\n")
        (first / "subjects.sha256").write_bytes(sums(subjects(first, a)))
    print(f"reproduced {ARCHIVE} at {commit}")
    return 0


def verify(commit: str, directory: Path, ref: str) -> None:
    identity(commit)
    # Take policy from this reviewed checkout and the caller, never the download.
    raw = subprocess.check_output([
        "gh", "attestation", "verify", directory / ARCHIVE, "-R", REPO, "--format", "json",
        "--bundle", directory / "provenance.json", "--deny-self-hosted-runners",
        "--signer-workflow", f"{REPO}/.github/workflows/release-repro.yml",
        "--signer-digest", commit, "--source-digest", commit, "--source-ref", ref,
    ])
    result, = json.loads(raw)
    signed = result["verificationResult"]["statement"]["subject"]
    hashes = inventory(directory, commit)
    expected = subjects(directory, hashes)
    require(len(signed) == len(expected) and
            {s["name"]: s["digest"] for s in signed} == {k: {"sha256": v} for k, v in expected.items()},
            "signed subjects differ from archive or evidence")
    report = json.loads((directory / "comparison.json").read_bytes(), object_pairs_hook=unique)
    require(report == dict(identity(commit), first=hashes, second=hashes), "comparison mismatch")
    print(f"verified {len(expected)} subjects at {commit} on {ref}\n{sums(expected).decode()}")


if __name__ == "__main__":
    try:
        _, command, revision, path, other = sys.argv
        if command == "verify":
            verify(revision, Path(path), other)
        else:
            require(command in ("compare", "stage"), "expected compare, stage or verify")
            sys.exit(compare(revision, Path(path), Path(other), stage=command == "stage"))
    except (OSError, ValueError, tarfile.TarError) as exc:
        print(f"invalid release: {exc}", file=sys.stderr)
        sys.exit(2)
