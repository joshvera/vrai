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
    if strategy(q) == "parametric" or (strategy(q) == "replay" and q["domain"] != "instance"):
        require(q["domain"]["positive_atoms"]["carrier"] and limit is None
                and not q["inductive"], "wrong family")
        return
    require(q["domain"] == "instance", "wrong proof scope")
    if strategy(q) == "inductive":
        require(limit is None, "induction cannot use a state cap")
        return
    require(not q["inductive"], "explicit strengthening requires induction")
    if strategy(q) == "finite":
        require(type(limit) is int and 1 <= limit <= 1024, "invalid search limit")
    else:
        require(strategy(q) == "replay" and limit is None, "wrong strategy")


def prepare(work: Path, q: dict) -> None:
    (work / "surface.json").write_bytes(encode(q["surface"]))
    (work / "selection").write_text(selection(q))
    (work / "limit").write_text(str(q["limits"]["states"]))
    carrier = q["domain"]["positive_atoms"]["carrier"] if q["domain"] != "instance" else ""
    (work / "family").write_text(carrier)


class OpenObligation(Exception):
    """Only proposal may classify an unfinished proof as inconclusive."""


def run_leaf(work: Path, leaf: str, *, module: bool = False, proposing: bool = False) -> dict:
    """Exit, guard and fresh outputs must agree. No stdout marker suffices."""
    name = leaf + ".lean"
    template = "DriverSelect.lean" if leaf == "InductionSelect" else name
    require(not (MODULES / (leaf + ".olean")).exists(), "prebuilt per-request proof")
    shutil.copyfile(HERE / template, work / name)
    args = [sys.executable, "-B", str(runner()), "--lean-path", f"{work}:{MODULES}",
            str(LEAN), "-j1", "-M16384", "-DwarningAsError=true"]
    if module:
        args.extend(["-o", str(work / (leaf + ".olean"))])
    proc = subprocess.run([*args, name], cwd=work, capture_output=True)
    if proc.returncode == 1 and proposing:
        status = json.loads(proc.stderr.splitlines()[-1])
        diagnostic = proc.stdout.decode(errors="replace")
        if (status["exit"] == 1 and status["stop_reason"] is None
                and "error: unsolved goals" in diagnostic):
            # Rust's Text requires a single line. Retain the first actual goal.
            goal = diagnostic.split("error: unsolved goals", 1)[1].split("\n'F0029.", 1)[0]
            goal = goal.split("\n" + name + ":", 1)[0]
            detail = " ".join(goal.split())
            if len(detail) > 800:
                detail = detail[:380] + " ... " + detail[-400:]
            raise OpenObligation(f"{leaf}: {detail}".strip())
    if proc.returncode:
        raise ValueError(f"{leaf} exit {proc.returncode}: "
                         + (proc.stdout + proc.stderr)[-1600:].decode(errors="replace"))
    status = json.loads(proc.stderr.splitlines()[-1])
    require(status["exit"] == 0 and status["mode"] == "direct" and status["stop_reason"] is None,
            "guard rejected verification")
    return {"phase": leaf, "wall": status["wall"], "peak_bytes": status["peak_bytes"]}


def constraint_refs(q: dict) -> list[list[str]]:
    """The filtered producer admits a single inline selection and a final constraint list."""
    files = q["surface"]["files"]
    require(len(files) == 1, "expected one constrained unit")
    models = [item["Model"] for item in files[0]["ast"]["items"]
              if "Model" in item and item["Model"]["name"]["text"] == selection(q)]
    require(len(models) == 1 and models[0]["base"] is None, "expected one constrained selection")
    entry = models[0]["entries"][-1]["Set"]
    require(entry["key"]["text"] == "constraints", "missing final constraints")
    refs = [[seg["text"] for seg in ref["kind"]["Path"]["segments"]]
            for ref in entry["value"]["kind"]["Seq"]]
    require(refs and all(len(ref) == 2 for ref in refs), "expected qualified state constraints")
    return refs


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
    if "constraints" in summary:
        require("constraints" in q["mandatory"] and summary["constraints"] == constraint_refs(q),
                "wrong state constraints or occurrence order")
        mandatory.append("constraints")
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
    extra = {}
    if q["domain"] != "instance":
        artifact = artifact.copy()
        size, carrier = artifact.pop("size"), artifact.pop("carrier")
        require(strategy(q) == "replay" and type(size) is int and size > 0
                and carrier == q["domain"]["positive_atoms"]["carrier"], "invalid family member")
        if checked is not None:
            require(checked["size"] == size and checked["carrier"] == carrier,
                    "family replay on a different instance")
        extra["size"] = size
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
    common = dict(origin=q["identity"]["model"], trace=digest(encode(trace)), **extra)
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


def induction_claim(q: dict, summary: dict) -> dict:
    inventory(q, summary)
    hints = ["::".join(ref) for ref in summary["inductive"]]
    require(hints == q["inductive"], "strengthening mismatch")
    if strategy(q) == "parametric":
        require(summary["carrier"] == q["domain"]["positive_atoms"]["carrier"]
                and summary["anchor"] > 0, "wrong family carrier or anchor")
    return {"proof": strategy(q), "subject": summary}


def induction(work: Path, q: dict, *, proposing: bool) -> tuple[dict, list]:
    phases = (["ParametricInput", "ParametricBase", "ParametricStep", "DriverUniversal"]
              if strategy(q) == "parametric"
              else ["InductionInput", "InductionBase", "InductionSafety", "InductionAdvance",
                    "DriverResult"])
    metrics = []
    for leaf in ["InductionSelect", *phases]:
        metrics.append(run_leaf(work, leaf, module=leaf != phases[-1], proposing=proposing))
    summary = decode((work / "claim.json").read_bytes())
    return induction_claim(q, summary), metrics


def propose(work: Path, q: dict, witness: str | None) -> dict:
    if strategy(q) == "replay":
        artifact = decode(witness)
    else:
        require(witness is None, "unexpected witness")
        inductive = strategy(q) in ("inductive", "parametric")
        generator = "FilteredGenerate" if "constraints" in q["mandatory"] else "FiniteGenerate"
        run_leaf(work, "DriverProbe" if inductive else generator)
        result = decode((work / "proposal.json").read_bytes())
        if result["outcome"] == "unsupported":
            return dict(conclusion=dict(status="unsupported", reason=result["reason"], affected=[]),
                        artifact=None)
        if result["outcome"] == "inconclusive":
            return dict(conclusion=dict(status="inconclusive", obligation=result["reason"]),
                        artifact=None)
        require(result["outcome"] == "candidate", "no proposal")
        if inductive:
            try:
                artifact, _ = induction(work, q, proposing=True)
            except OpenObligation as error:
                return dict(conclusion=dict(status="inconclusive", obligation=str(error)),
                            artifact=None)
            return dict(conclusion=safe(q), artifact=artifact)
        artifact = decode((work / "candidate.json").read_bytes())
    return dict(conclusion=finite(q, artifact), artifact=artifact)


def verify(work: Path, q: dict, artifact: dict) -> tuple[dict, list]:
    if strategy(q) in ("inductive", "parametric"):
        checked, metrics = induction(work, q, proposing=False)
        require(encode(checked) == encode(artifact), "wrong induction subject")
        return safe(q), metrics
    payload = artifact.copy()
    if q["domain"] != "instance":
        (work / "size").write_text(str(payload.pop("size")))
        payload.pop("carrier")
        phases = ["InductionSelect", "ParametricInput", "DriverReplay"]
    else:
        phases = ["FilteredVerify" if "constraints" in q["mandatory"] else "FiniteVerify"]
    (work / "candidate.json").write_bytes(encode(payload))
    metrics = [run_leaf(work, leaf, module=leaf != phases[-1]) for leaf in phases]
    summary = decode((work / "claim.json").read_bytes())
    return finite(q, artifact, summary), metrics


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
