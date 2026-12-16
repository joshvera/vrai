"""Stage the exact #273 Lean sources only after replaying the retained capture offline."""

import argparse
import json
from pathlib import Path

import capture
from provenance import Pins, canonical, fields, require, sha, unique, verify

RUN = Pins(
    head="905320967aaaeb434a348598536c4e64826cf59f",
    run=49519565277,
    attempt=1,
    job=152455163776,
    artifact=16868163448,
    archive="4fcda6d264483254295684c514104e67d4e33a5d61cf7f1350ef110743cd9ef6",
    manifest="0a5a872b0bd352ef703ff2966efd0649aab8ae98fcfc488d45ce8a477cfd42b4",
)
MODULES = {
    "IRClosure.lean": "f8e16cf525487b0b5d6e55d1d087769763d86218590dc0cfa87925094a314de9",
    "Bridge.lean": "b79d09dd184f4e0aead22dae27e205783ffdaa78404eb0406280a62a548a38f8",
}
PROOF = "f03a176030d7cc105d84ae6d02b9a3298108e1184e89f4096a6458d15870cc1b"
CANDIDATE = "4e59f3ab0d7d8123d85c5d18906315b9f782b946035f458a209f5426cc971233"
BINARY = "7e0dabc57fdc1ac160f83e928111de544ce53d50bf3b1df3f5bac34aebaef0d4"
ROOT = capture.HERE.parents[2] / "formal/experimental/invocation"


def bind(data: dict[str, bytes], candidate: bytes, proof: bytes) -> None:
    """Join the verified host payloads, independently pinned cover and Lean guards."""
    request, files = capture.fixture()
    plan = json.loads(data["plan.json"], object_pairs_hook=unique)
    fields(
        plan,
        reviewed_source_pin=capture.PIN,
        source=request,
        argv=["/home/runner/work/_temp/invocation-273/target/release/spock", *capture.ARGS],
        env=capture.ENV,
        observer=capture.meta((capture.HERE / "observe.patch").read_bytes()),
        instrumented_release_sha256=BINARY,
    )
    replay = capture.observe(data["stderr.txt"], data["stdout.json"], files)
    require(
        replay == {k: v for k, v in data.items() if k not in {"plan.json", "toolchain.txt"}},
        "observer replay",
    )
    cover = json.loads(candidate, object_pairs_hook=unique)
    fields(cover, request_sha256=capture.PIN, ir_sha256=sha(data["ir.json"]))
    require(sha(candidate) == CANDIDATE, "independent cover")
    settings = json.loads(data["input.json"], object_pairs_hook=unique)
    # observe already compared the original root and imported bytes with the request.
    del settings["source"]
    settings["property"] = request["property"]
    settings["deadlock"] = json.loads(data["ir.json"], object_pairs_hook=unique)["model"][
        "deadlock"
    ]
    inputs = {
        "raw": data["ir.json"],
        "values": canonical(cover["states"]),
        "settings": canonical(settings),
    }
    # Match complete literal lines in the frozen proof, without parsing arbitrary Lean.
    lines = proof.splitlines()
    for name, raw in inputs.items():
        line = f"  let {name} := ".encode() + canonical(raw.decode())
        require(lines.count(line) == 1, f"Lean input {name}")
    require(sha(proof) == PROOF, "pinned proof source")


def pinned_sources() -> dict[Path, bytes]:
    """Use only the current checkout, including on a shallow CI clone."""
    sources = {}
    for name, digest in MODULES.items():
        path = Path("Certificate273") / name
        source = (ROOT.parents[1] / path).read_bytes()
        require(sha(source) == digest, name)
        sources[path] = source
    proof = (ROOT / "Proof.lean").read_bytes()
    require(sha(proof) == PROOF, "pinned proof source")
    sources[Path("experimental/invocation/Proof.lean")] = proof
    return sources


def stage(host: Path, out: Path) -> None:
    sources = pinned_sources()
    bind(
        verify(RUN, host),
        (ROOT / "candidate.json").read_bytes(),
        sources[Path("experimental/invocation/Proof.lean")],
    )
    out.mkdir(mode=0o700)
    for name, source in sources.items():
        (out / name).parent.mkdir(parents=True, exist_ok=True)
        with (out / name).open("xb") as target:
            target.write(source)
        print(sha(source), name)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--experimental", action="store_true", required=True)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--check-sources", action="store_true")
    mode.add_argument("--stage", nargs=2, type=Path, metavar=("HOST", "OUT"))
    args = parser.parse_args()
    if args.check_sources:
        require(sha((ROOT / "candidate.json").read_bytes()) == CANDIDATE, "independent cover")
        for name, source in pinned_sources().items():
            print(sha(source), name)
    else:
        stage(*args.stage)
