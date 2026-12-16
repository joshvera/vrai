"""Offline input verification for the experimental #273 hosted trial."""

import argparse
import io
import stat
import tarfile
import zipfile
from collections.abc import Collection
from pathlib import Path

from binding import CAPTURE, REFERENCE, bind, read, require, sha

PINS = {
    "reference": "9bea9952e5c624944998ac814789830952afaf6091e7e8b42a96f7762d205088",
    "evidence": "acbf1acc8666fe9ba49fb93ef38d09785198c599d09ee2fd6db3847f82c50300",
}


def copy_inputs(raw: bytes, kind: str, root: Path, prefix: str, names: Collection[str]) -> None:
    with zipfile.ZipFile(io.BytesIO(raw)) as archive:
        entry, = archive.infolist()
        require(entry.orig_filename == kind + ".tar" and
                stat.S_ISREG(entry.external_attr >> 16), "unexpected ZIP entry")
        data = archive.read(entry)

    # Only the checkout's inventory determines destination paths.
    # Ignore collector diagnostics and never restore archive metadata.
    wanted = {f"{prefix}/{name}": root / prefix / name for name in names}
    seen = set()
    with tarfile.open(fileobj=io.BytesIO(data), mode="r:") as tar:
        for item in tar:
            require(item.isfile() and not item.issparse() and item.name not in seen and
                    "\\" not in item.name and
                    all(part not in ("", ".", "..") for part in item.name.split("/")),
                    "invalid or duplicate tar entry")
            seen.add(item.name)
            if not item.name.startswith(prefix + "/"):
                require(kind == "evidence" and item.name.startswith("evidence/"),
                        "unexpected archive root")
                continue
            require(item.name in wanted, "unexpected certificate input")
            dest = wanted.pop(item.name)
            dest.parent.mkdir(parents=True, exist_ok=True)
            with tar.extractfile(item) as source, dest.open("xb") as target:
                target.write(source.read())
    require(not wanted, "missing certificate inputs")


def extract(archives: Path, out: Path) -> None:
    # Verify both complete downloads before opening either ZIP. Parse those same bytes.
    verified = {}
    for kind, digest in PINS.items():
        path = archives / f"{kind}.zip"
        require(path.is_file() and not path.is_symlink(), f"missing or indirect {kind} ZIP")
        raw = path.read_bytes()
        require(sha(raw) == digest, f"{kind} ZIP digest mismatch")
        print(f"{kind}.zip SHA256 {digest}")
        verified[kind] = raw

    out.mkdir(mode=0o700)
    copy_inputs(verified["reference"], "reference", out, "reference", REFERENCE)
    copy_inputs(verified["evidence"], "evidence", out, "evidence/capture", CAPTURE)
    bind(read(out / "reference", set(REFERENCE)), read(out / "evidence/capture", CAPTURE))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(allow_abbrev=False)
    parser.add_argument("--experimental", action="store_true", required=True)
    parser.add_argument("archives", type=Path)
    parser.add_argument("out", type=Path)
    args = parser.parse_args()
    extract(args.archives, args.out)
