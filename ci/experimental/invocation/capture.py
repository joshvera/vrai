"""One Linux observation of the #273 fixture. No issuance or safe-cover verification."""

import hashlib
import json
import os
from pathlib import Path
import subprocess
from typing import BinaryIO

HERE = Path(__file__).resolve().parent
ENTRY, LEAF = "specs/lost_update.spock", "specs/rules.spock"
# Frozen separately in b483570b, before this instrumented build or any checker run.
PIN = "8cdb5550e9db2fb2f27b3793c4b38c83ed09709b2581c8f7bfc1bfba17a384a1"
BODY = "9b999852ebecab83dac30165cf1eed1f2dbef0223b61b0535d64e8ae277d8c60"
EDGE = "cbd27a2b85f3dbffd984b5413046345a08cd2769ec1fdde7fe4824c289f753d0"
ENV = {"SPOCK_VM": "1", "SPOCK_PACK": "0", "SPOCK_SROA": "0", "SPOCK_FLAT": "0"}
ARGS = (
    "check specs/lost_update.spock --root specs --model one_proc --workers 1 "
    "--no-config --no-cache --no-gpu --ignore-expect --json"
).split()


def require(ok: bool, why: str) -> None:
    if not ok:
        raise ValueError(why)


def encode(value: object) -> bytes:
    return json.dumps(value, sort_keys=True, separators=(",", ":"), allow_nan=False).encode()


def meta(data: bytes) -> dict:
    return {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest()}


def fixture() -> tuple[dict, dict[str, bytes]]:
    raw = (HERE / "request.json").read_bytes()
    require(meta(raw)["sha256"] == PIN, "reviewed request")
    request = json.loads(raw)
    files = {name: (HERE / name).read_bytes() for name in (ENTRY, LEAF)}
    require({k: meta(v) for k, v in files.items()} == request["files"], "fixture")
    return request, files


def function(ir: dict, index: int, file: int) -> dict:
    require(type(index) is int and 0 <= index < len(ir["fns"]), "function index")
    fn = ir["fns"][index]
    require(fn["span"]["file"] == file, "declaration file")
    return fn


def observe(stderr: bytes, stdout: bytes, files: dict[str, bytes]) -> dict[str, bytes]:
    records = [line.split(b" ", 2) for line in stderr.splitlines() if line.startswith(b"#273 ")]
    require([tag for _, tag, _ in records] == [b"graph", b"input", b"ir", b"result"], "one check")
    graph, settings, ir, result = (json.loads(data) for _, _, data in records)
    require(
        graph["imports"] == [[LEAF, files[LEAF].decode()]]
        and settings["source"].encode() == files[ENTRY],
        "parsed bytes",
    )
    expected = dict(
        cache=False,
        gpu=False,
        workers=1,
        progress=False,
        coi=False,
        por=False,
        max_distinct=None,
        expected_distinct=None,
        backend="Vm",
    )
    require(all(settings[k] == v for k, v in expected.items()), "explicit settings")
    require(isinstance(settings["total_actions"], list), "derived actions")

    model = ir["model"]
    require(
        ir["files"] == [ENTRY, LEAF]
        and model["name"] == settings["model"]
        and model["deadlock"] is False,
        "selected model",
    )
    (index,) = model["invariants"]
    prop = function(ir, index, 0)
    op, _, rhs = prop["body"]["kind"]["Binary"]
    target, args = rhs["kind"]["Call"]
    helper = function(ir, target, 1)
    require(
        op == "Implies"
        and len(args) == 2
        and helper["name"] == "rules::right_count"
        and helper["body"]["kind"]["Binary"][0] == "Eq",
        "invariant call",
    )

    report = result["report"]
    cli = json.loads(stdout)
    require(
        result["checked"] is True
        and report["outcome"] == "Ok"
        and report["unchecked"] == cli["unchecked"] == []
        and report["search"]["seen"] == cli["seen_set"] == "plain"
        and report["search"]["distinct_by_depth"] == cli["distinct_by_depth"] == [1, 2, 3]
        and all(report[k] == cli[k] == 3 for k in ("distinct", "generated", "depth")),
        "complete uncached search",
    )
    require(
        cli["version"] == 1
        and cli["spec"] == settings["entry"]
        and cli["model"] == model["name"]
        and cli["outcome"] == {"kind": "ok"}
        and cli["trace"] == []
        and cli["passed"] is True
        and cli["expectation_matched"] is True,
        "positive CLI report",
    )

    evidence = {tag.decode() + ".json": data for _, tag, data in records}
    evidence.update(
        {
            "stdout.json": stdout,
            "stderr.txt": stderr,
            "property.json": encode(dict(invariant=prop, callee=helper)),
        }
    )
    # Keep the same root, IR, settings and result. Only the claimed source graph changes.
    changed = files[LEAF].replace(b"x == count", b"x != count")
    evidence["changed-body.spock"] = changed
    comparisons = {}
    for name, body, edges, digest in (
        ("baseline", files[LEAF], graph["edges"], PIN),
        ("changed-body", changed, graph["edges"], BODY),
        ("missing-edge", files[LEAF], [], EDGE),
    ):
        request = dict(
            schema="synthetic-source-request-v1",
            head="4dcfcd690f3eb02981c73065df9e9923210f48c0",
            root=settings["root"],
            entry=settings["entry"],
            model=model["name"],
            property=prop["name"],
            edges=edges,
            files={ENTRY: meta(settings["source"].encode()), LEAF: meta(body)},
        )
        raw = encode(request)
        matches = meta(raw)["sha256"] == PIN
        require(matches == (name == "baseline") and meta(raw)["sha256"] == digest, name)
        evidence[name + ".request.json"] = raw
        comparisons[name] = dict(
            matches_pin=matches,
            request=meta(raw),
            graph=meta(encode(dict(files=request["files"], edges=edges))),
            ir=meta(evidence["ir.json"]),
            report=meta(stdout),
        )
    evidence["comparisons.json"] = encode(comparisons)
    return evidence


def digest(handle: BinaryIO) -> str:
    handle.seek(0)
    return hashlib.file_digest(handle, "sha256").hexdigest()


def main() -> None:
    request, files = fixture()
    work = Path(os.environ["RUNNER_TEMP"]) / "invocation-273"
    out = work / "evidence"
    case = work / "case"
    (case / "specs").mkdir(parents=True)
    for name, data in files.items():
        (case / name).write_bytes(data)
    exe = work / "target/release/spock"
    argv = [str(exe), *ARGS]
    run = {
        key: os.environ["GITHUB_" + key]
        for key in ("REPOSITORY", "REF", "SHA", "WORKFLOW_SHA", "RUN_ID", "RUN_ATTEMPT", "JOB")
    }
    # Execute via the same open Linux file descriptor we hashed. No runner credentials.
    with exe.open("rb") as binary:
        before = digest(binary)
        plan = dict(
            run=run,
            reviewed_source_pin=PIN,
            source=request,
            argv=argv,
            env=ENV,
            observer=meta((HERE / "observe.patch").read_bytes()),
            instrumented_release_sha256=before,
        )
        (out / "plan.json").write_bytes(encode(plan))
        child = subprocess.run(
            argv,
            executable=f"/proc/self/fd/{binary.fileno()}",
            pass_fds=(binary.fileno(),),
            cwd=case,
            env=ENV,
            stdin=subprocess.DEVNULL,
            capture_output=True,
            timeout=30,
        )
        require(digest(binary) == before, "executable changed")
    require(child.returncode == 0, f"checker exit {child.returncode}")
    evidence = observe(child.stderr, child.stdout, files)
    for name, data in evidence.items():
        (out / name).write_bytes(data)
    manifest = encode(
        dict(exit=child.returncode, files={p.name: meta(p.read_bytes()) for p in out.iterdir()})
    )
    (out / "manifest.json").write_bytes(manifest)
    print("One observed check. Request matches baseline only. Manifest SHA256", meta(manifest)["sha256"])


if __name__ == "__main__":
    main()
