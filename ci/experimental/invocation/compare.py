"""Offline only. Trust Delivery's separate API/log retrieval and pinned reviewed driver.
A byte match does not prove historical execution, release identity or freshness.
"""

import argparse
import json
import os
from pathlib import Path
import shutil
import stat
import subprocess as sp
from tempfile import TemporaryFile
from zipfile import BadZipFile, ZIP_DEFLATED, ZIP_STORED, ZipFile

from provenance import Pins, canonical, check_upload, fields, require, sha, unique
from rebuild import BUILD, LABEL, MARKER, MAX_BINARY, ROOT, TOOLS, WORK, check_source, digest

# Reviewed run 49519565277 attempt 1, artifact 16868163448. Never take the
# expected executable digest from the rebuild, its logs or its uploader.
PLAN = "7918a20f7b6586f090c8c62643ab5a6ed0449ab2ce3405ba14f8d24412ff5e8c"
LIMIT = MAX_BINARY + (1 << 20)


def read(path: Path, limit: int) -> bytes:
    require(
        path.is_file() and not path.is_symlink() and 0 < path.stat().st_size <= limit, "input size/type"
    )
    return path.read_bytes()


def historical(plan: Path) -> str:
    raw = read(plan, 65536)
    require(sha(raw) == PLAN, "historical plan")
    return json.loads(raw, object_pairs_hook=unique)["instrumented_release_sha256"]


def collect(
    directory: Path, output: Path, head: str, run: int, attempt: int, job: int, artifact: int
) -> Pins:
    archive = directory / "artifact.zip"
    size = archive.stat().st_size
    require(archive.is_file() and not archive.is_symlink() and 0 < size <= LIMIT, "archive size/type")
    sealed = output / "spock.cms"
    archive_sha = digest(archive)
    records = [
        json.loads(read(directory / (k + ".json"), 1 << 20), object_pairs_hook=unique)
        for k in ("run", "job", "artifact")
    ]
    fields(records[2], digest="sha256:" + archive_sha, size_in_bytes=size)
    with ZipFile(archive) as z:
        members = z.infolist()
        require(len(members) == 1, "archive inventory")
        member = members[0]
        require(
            member.orig_filename == member.filename == sealed.name
            and stat.S_IFMT(member.external_attr >> 16) in (0, stat.S_IFREG)
            and member.compress_type in (ZIP_STORED, ZIP_DEFLATED)
            and not member.flag_bits & 1
            and 0 < member.file_size <= LIMIT,
            "archive member",
        )
        with z.open(member) as src, sealed.open("xb") as dest:
            shutil.copyfileobj(src, dest)
        require(sealed.stat().st_size == member.file_size, "sealed length")

    pins = Pins(head, run, attempt, job, artifact, archive_sha, digest(sealed))
    check_upload(pins, *records, read(directory / "job.log", 8 << 20), size, "rebuild", MARKER)
    return pins


def retain(vault: Path, output: Path, pins: Pins) -> Path:
    cert = vault / "recipient.pem"
    recipient = sha(sp.check_output(["openssl", "x509", "-in", cert, "-outform", "DER"]))
    binary = output / "spock"
    # OpenSSL can emit plaintext before checking the tag. Only read after success.
    with TemporaryFile(dir=output) as tmp:
        sp.run(
            [
                "openssl",
                "cms",
                "-decrypt",
                "-binary",
                "-inform",
                "DER",
                "-recip",
                cert,
                "-inkey",
                vault / "recipient.key",
                "-in",
                output / "spock.cms",
            ],
            stdin=sp.DEVNULL,
            stdout=tmp,
            check=True,
        )
        tmp.seek(0)
        line = tmp.readline(16384)
        require(line.endswith(b"\n"), "record size")
        record = json.loads(line, object_pairs_hook=unique)
        require(line == canonical(record) + b"\n", "canonical record")
        (output / "record.json").write_bytes(line)
        with binary.open("xb") as dest:
            shutil.copyfileobj(tmp, dest)
    require(0 < binary.stat().st_size <= MAX_BINARY, "binary length")
    fields(
        record, driver=pins.head, run=pins.run, attempt=pins.attempt, job="rebuild", recipient=recipient
    )
    check_source(record["source"])
    fields(
        record,
        revision=LABEL,
        cwd=str(ROOT / "spock"),
        target=str(WORK / "target"),
        argv=BUILD,
        flags={},
        binary_sha256=digest(binary),
        binary_bytes=binary.stat().st_size,
    )
    require(sha(record["tools"].encode()) == TOOLS, "toolchain")
    require(
        all(isinstance(record[k], str) and record[k] for k in ("image", "linker", "git")), "environment"
    )
    return binary


def compare(binary: Path, expected: str) -> str:
    actual = digest(binary)
    require(actual == expected, f"executable mismatch, measured {actual}, historical {expected}")
    return actual


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("vault", "directory", "plan"):
        parser.add_argument(name, type=Path)
    parser.add_argument("head")
    for name in ("run", "attempt", "job", "artifact"):
        parser.add_argument(name, type=int)
    args = parser.parse_args()
    os.umask(0o077)
    expected = historical(args.plan)
    output = args.vault / "retained"
    output.mkdir(mode=0o700)
    pins = collect(args.directory, output, args.head, args.run, args.attempt, args.job, args.artifact)
    print("Bound archive", pins.archive, "sealed payload", pins.manifest, flush=True)
    binary = retain(args.vault, output, pins)
    print("Instrumented build matches historical SHA256", compare(binary, expected))


if __name__ == "__main__":
    try:
        main()
    except (
        OSError,
        ValueError,
        KeyError,
        TypeError,
        RuntimeError,
        BadZipFile,
        sp.CalledProcessError,
    ) as exc:
        raise SystemExit(f"Comparison stopped: {exc}") from exc
