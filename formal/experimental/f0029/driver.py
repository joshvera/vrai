"""Experimental proof_only supervisor. Only verify can issue a kernel receipt."""

import hashlib
import json
import shutil
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
VERSION = "leanprover/lean4:v4.37.0"
LEAN = Path.home() / ".elan/toolchains/leanprover--lean4---v4.37.0/bin/lean"
MODULES = HERE / "modules"


def require(condition: bool, reason: str) -> None:
    if not condition:
        raise ValueError(reason)


def distinct(pairs: list) -> dict:
    obj = dict(pairs)
    require(len(obj) == len(pairs), "duplicate field")
    return obj


def decode(data: bytes | str):
    return json.loads(data, object_pairs_hook=distinct, parse_float=reject_number,
                      parse_constant=reject_number)


def reject_number(value: str):
    raise ValueError(f"non-integer data: {value}")


def encode(value: object) -> bytes:
    return json.dumps(value, sort_keys=True, separators=(",", ":"), allow_nan=False).encode()


def digest(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def runner() -> Path:
    path = Path((HERE / "runner").read_text().strip())
    require(path.is_absolute() and path.parts[-2:] == ("delivery-v2", "lane_lean.py"),
            "expected lane_lean.py")
    return path


def pins() -> str:
    files = [LEAN, runner(), runner().with_name("lean_guard.py"), HERE / "runner"]
    files.extend(sorted(HERE.glob("*.lean")))
    files.extend(sorted(p for p in MODULES.rglob("*") if p.is_file()))
    return digest(encode([(str(path), digest(path.read_bytes())) for path in files]))


def selection(q: dict) -> str:
    return q["identity"]["model"]["binding"]["model"]


def strategy(q: dict) -> str:
    return q["identity"]["certification"]["strategy"]


def check_request(q: dict) -> None:
    run = q["identity"]
    require(run["certification"]["toolchain"] == VERSION, "wrong toolchain")
    require(run["profile"] == "standard" and not run["model"]["binding"]["bindings"], "profile")
    require(q["surface"]["entry"] == run["model"]["entry"], "entry")
    require(selection(q) in q["surface"]["models"], "selection")
    limit = q["limits"]["states"]
    require(q["limits"]["memory_mib"] == 16384 and q["limits"]["threads"] == 1, "guard")
    require(q["domain"] == "instance" and not q["inductive"], "wrong proof scope")
    if strategy(q) == "finite":
        require(type(limit) is int and 1 <= limit <= 1024, "invalid search limit")
    else:
        require(strategy(q) == "replay" and limit is None, "wrong strategy")


def prepare(work: Path, q: dict) -> None:
    (work / "surface.json").write_bytes(encode(q["surface"]))
    (work / "selection").write_text(selection(q))
    (work / "limit").write_text(str(q["limits"]["states"]))


def run_leaf(work: Path, leaf: str, *, module: bool = False) -> dict:
    """Exit, guard and fresh outputs must agree. No stdout marker suffices."""
    name = leaf + ".lean"
    shutil.copyfile(HERE / name, work / name)
    args = [sys.executable, "-B", str(runner()), "--lean-path", f"{MODULES}:{work}",
            str(LEAN), "-j1", "-M16384", "-DwarningAsError=true"]
    if module:
        args.extend(["-o", str(work / (leaf + ".olean"))])
    proc = subprocess.run([*args, name], cwd=work, capture_output=True)
    if proc.returncode:
        raise ValueError(f"{leaf} exit {proc.returncode}: "
                         + (proc.stdout + proc.stderr)[-1600:].decode(errors="replace"))
    status = json.loads(proc.stderr.splitlines()[-1])
    require(status["exit"] == 0 and status["mode"] == "direct" and status["stop_reason"] is None,
            "guard rejected verification")
    return {"phase": leaf, "wall": status["wall"], "peak_bytes": status["peak_bytes"]}


def inventory(q: dict, summary: dict) -> None:
    """Map the kernel subject to every ordered occurrence and effective setting."""
    require(summary["entry"] == q["surface"]["entry"] and summary["selection"] == selection(q),
            "wrong graph or selection")
    refs = summary["invariants"]
    require(len(q["requests"]) == len(refs), "incomplete requests")
    for i, (req, (owner, member)) in enumerate(zip(q["requests"], refs, strict=True)):
        key = req["key"]
        require(req["resolution"] == "resolved" and key["kind"] == "invariant"
                and key["occurrence"] == i and key["origin"]["setting"]["position"] == i
                and key["model"] == q["identity"]["model"] and not key["specialization"]
                and key["name"] == f"{owner}::{member}", f"wrong invariant {i}")
    mandatory = ["initialization", "type_checks"]
    if summary["deadlock"]:
        mandatory.append("deadlock")
    if summary["assumptions"]:
        mandatory.insert(0, "assumptions")
    require(mandatory == q["mandatory"] and summary["assumptions"] == q["assumptions"],
            "mandatory coverage, assumptions or deadlock mismatch")
    require(summary["generated"] in (0, 1), "unexpected generated predicates")


def safe(q: dict) -> dict:
    keys = [req["key"] for req in q["requests"]]
    return dict(status="safe", covered=keys, mandatory=q["mandatory"],
                obligations=len(keys) + len(q["mandatory"]))


def finite(q: dict, artifact: dict, checked: dict | None = None) -> dict:
    require(set(artifact) == {"surface", "selection", "evidence"}
            and encode(artifact["surface"]) == encode(q["surface"])
            and artifact["selection"] == selection(q), "artifact subject mismatch")
    evidence = artifact["evidence"]
    if checked is not None:
        inventory(q, checked)
        require(checked["scope"] == "finite safety", "scope mismatch")
    if set(evidence) == {"closure"}:
        states = evidence["closure"]["states"]
        require(strategy(q) == "finite" and 0 < len(states) <= q["limits"]["states"],
                "wrong closure size or strategy")
        if checked is not None:
            require(checked["candidate"] == "closure" and checked["entries"] == len(states),
                    "kernel closure size mismatch")
        return safe(q)
    require(set(evidence) == {"failure"}, "expected a replay")
    trace = evidence["failure"]["trace"]
    cause = evidence["failure"]["reason"]
    require(isinstance(trace, list) and trace, "empty trace")
    if checked is not None:
        require(checked["candidate"] == "failure" and checked["traceStates"] == len(trace)
                and encode(cause) == encode(checked["failure"]), "kernel diagnosis mismatch")
        cause = checked["failure"]
    common = dict(origin=q["identity"]["model"], trace=digest(encode(trace)))
    if isinstance(cause, dict) and "invariant" in cause:
        ref = cause["invariant"]
        i = ref["occurrence"]
        require(type(i) is int and 0 <= i < len(q["requests"]), "unknown occurrence")
        key = q["requests"][i]["key"]
        require(key["name"] == ref["owner"] + "::" + ref["member"], "wrong predicate")
        if checked is not None:
            require(ref["slot"] == i + checked["generated"], "wrong predicate slot")
        return dict(status="violation", key=key, slot=ref["slot"], **common)
    return dict(status="required_violation", failure=cause, **common)


def propose(work: Path, q: dict, witness: str | None) -> dict:
    if strategy(q) == "replay":
        artifact = decode(witness)
    else:
        require(witness is None, "unexpected witness")
        run_leaf(work, "FiniteGenerate")
        result = decode((work / "proposal.json").read_bytes())
        if result["outcome"] == "unsupported":
            return dict(conclusion=dict(status="unsupported", reason=result["reason"], affected=[]),
                        artifact=None)
        if result["outcome"] == "inconclusive":
            return dict(conclusion=dict(status="inconclusive", obligation=result["reason"]),
                        artifact=None)
        require(result["outcome"] == "candidate", "no finite proposal")
        artifact = decode((work / "candidate.json").read_bytes())
    return dict(conclusion=finite(q, artifact), artifact=artifact)


def verify(work: Path, q: dict, artifact: dict) -> tuple[dict, list]:
    (work / "candidate.json").write_bytes(encode(artifact))
    metrics = run_leaf(work, "FiniteVerify")
    summary = decode((work / "claim.json").read_bytes())
    return finite(q, artifact, summary), [metrics]


def main(phase: str) -> None:
    if phase == "pins":
        print(json.dumps(pins()))
        return
    raw = sys.stdin.buffer.read()
    data = decode(raw)
    q = data["request"]
    check_request(q)
    with TemporaryDirectory(dir="/private/tmp") as directory:
        work = Path(directory)
        prepare(work, q)
        if phase == "propose":
            result = propose(work, q, data["witness"])
        else:
            require(phase == "verify" and set(data) == {"request", "artifact"}, "verifier packet")
            conclusion, metrics = verify(work, q, data["artifact"])
            checked = dict(schema="vrai.certification/2", policy="proof_only",
                           scope="surface_and_core", domain=q["domain"],
                           identity=q["identity"], conclusion=conclusion)
            result = dict(receipt=digest(raw), requests=q["requests"], mandatory=q["mandatory"],
                          checked=checked)
            print(json.dumps(metrics), file=sys.stderr)
    sys.stdout.buffer.write(encode(result))


if __name__ == "__main__":
    main(sys.argv[1])
