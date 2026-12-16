"""Byte admission for exactly the archived #316 run, without its executables."""

import hashlib
import json
from pathlib import Path

ENTRY = "specs/lost_update.spock"
REFERENCE = {
    "context.json": "b5e42f4fccadef01afbc9ea665b19c04b8c8c2b2135a04d76095633800148827",
    "build.json": "dbb23c80077a0badd0cdddfeb837fc58a36c951222fb8b9eeb9e5ff13bc5ef96",
    "receipt.json": "05b7b285a6c4ebac312f0095f61bcd2cea167a7eb4a661a1196fb69b6e3ac8e2",
}
CAPTURE = {
    ENTRY, "build.json", "request.json", "version.txt", "graph.json", "ir.json",
    "report.json", "stderr", "exit", "evidence.json", "manifest.bin",
}
REPORT = "b7a08602e7020052d957565d0d65260144e6618df6e22deaf04c8179bd729fae"
Files = dict[str, bytes]


def require(condition: bool, reason: str) -> None:
    if not condition:
        raise ValueError(reason)


def sha(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def read(root: Path, names: set[str]) -> Files:
    require(root.is_dir() and not root.is_symlink(), "directory")
    expected = {name.partition("/")[0] for name in names}
    require({p.name for p in root.iterdir()} == expected, "inventory")
    if ENTRY in names:
        specs = root / "specs"
        require(not specs.is_symlink() and list(specs.iterdir()) == [root / ENTRY], "sources")
    files = {}
    for name in names:
        path = root / name
        require(not path.is_symlink() and path.is_file(), name)
        files[name] = path.read_bytes()
    return files


def manifest(run: str, files: Files) -> bytes:
    """Reconstruct the length-delimited invocation-binding/1 transcript."""
    def frame(data: bytes) -> bytes:
        return len(data).to_bytes(8, "big") + data

    parts = [frame(b"vrai/invocation-binding/1"), frame(bytes.fromhex(run))]
    for name in sorted(CAPTURE - {"manifest.bin"}):
        data = files[name]
        parts.extend((frame(name.encode()), len(data).to_bytes(8, "big"),
                      hashlib.sha256(data).digest()))
    return b"".join(parts)


def bind(reference: Files, capture: Files) -> None:
    # Parse only after pinning bytes. The receipt commits to the complete
    # observation, including version, run ID, stdout and empty diagnostics.
    for name, digest in REFERENCE.items():
        require(sha(reference[name]) == digest, name)
    context = json.loads(reference["context.json"])
    receipt = json.loads(reference["receipt.json"])
    require(capture["build.json"] == reference["build.json"], "executable pin")
    require(sha(capture["request.json"]) == context["request_sha256"], "request")
    request = json.loads(capture["request.json"])
    source = (Path(__file__).resolve().parents[2] / "spock" / ENTRY).read_bytes()
    require(capture[ENTRY] == source and sha(source) == context["source_sha256"], "source")
    for key in ("graph", "ir"):
        require(sha(capture[key + ".json"]) == request[key + "_sha256"], key)
    require(sha(capture["report.json"]) == REPORT, "report")
    require(capture["exit"] == b"0\n" and not capture["stderr"], "completion")
    sealed = manifest(receipt["run_id"], capture)
    require(sealed == capture["manifest.bin"], "manifest")
    require(sha(sealed) == receipt["manifest_sha256"], "receipt")


def seal(manifest_bytes: bytes, states: bytes) -> bytes:
    # Separate from the collector's record. Anyone can reseal a candidate.
    pair = hashlib.sha256(manifest_bytes).digest() + hashlib.sha256(states).digest()
    return (sha(b"vrai/experimental/certificate273/1\0" + pair) + "\n").encode()
