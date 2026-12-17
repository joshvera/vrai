"""Experimental L0 recovery slice. Only the plain prover can accept a candidate."""
import csv
import hashlib
import itertools
import json
import re
import subprocess
from pathlib import Path

BIN = Path("spock/target/release").resolve()
OUT = Path("infer-l0")
VALUES = (1, 2, 3)
WALKS = 64
CASES = [
    ("coffee_can", model, "MAX_BEAN_COUNT")
    for model in ("hundred_beans", "thousand_beans", "three_thousand_beans")
] + [("real_time_hour_clock", "mc", c) for c in ("RHO", "MAX_REAL", "SECONDS_PER_HOUR")]


def require(ok: bool, detail: object) -> None:
    if not ok:
        raise ValueError(detail)


def lift(spec: str, model: str, const: str) -> tuple[Path, str]:
    """The selected archive U.tsv caps. Only handle these simple, top-level bindings."""
    work = OUT / f"{spec}__{model}__{const}"
    work.mkdir()
    src = Path(f"spock/specs/{spec}.spock").read_text()
    (work / "original.spock").write_text(src)
    start = src.index(f"model {model} {{")
    end = src.index("\n}", start)
    block, n = re.subn(rf"\bconst {const} = \d+;", "", src[start:end])
    require(n == 1 and "expect =" not in block, work)
    if "assumptions = [" in block:
        block = block.replace("assumptions = [", "assumptions = [lift_ok, ", 1)
    else:
        block += "\n    assumptions = [lift_ok];"
    cap = 2**62 - int(spec == "coffee_can")
    text = src[:start] + block + src[end:]
    text += f"\nfn lift_ok() -> Bool {{ {const} >= 1 && {const} <= {cap} }}\n"
    return work, text


def bind(text: str, model: str, const: str, value: int) -> str:
    start = f"model {model} {{"
    return text.replace(start, f"{start}\n    const {const} = {value};", 1)


def report(work: Path, name: str, text: str, model: str, *, prove: bool = True) -> dict:
    source = work / f"{name}.spock"
    source.write_text(text)
    mode = ["prove", "--timeout", "5", "--triage-depth", "0"] if prove else ["check"]
    cmd = [BIN / "spock", *mode, source.name, "--model", model, "--json",
           "--no-cache", "--ignore-expect", "--workers", "1"]
    result = subprocess.run(cmd, cwd=work, stdout=subprocess.PIPE, timeout=180)
    source.with_suffix(".json").write_bytes(result.stdout)
    row = json.loads(result.stdout)
    kind = row["outcome"]["kind"]
    exits = ({"proved": [0], "failed": [10, 12, 13], "unknown": [15]} if prove
             else {"ok": [0], "invariant": [12], "step_property": [13]})
    require(row["model"] == model and result.returncode in exits.get(kind, []),
            (source, result.returncode, row["outcome"]))
    if prove:
        require(row["obligations"] == row["proved"] + row["failed"] + row["unknown"] > 0,
                source)
    return row


def sample(work: Path, text: str, model: str, const: str, value: int) -> set[tuple[int, ...]]:
    # walk_dump visits every model in a file. Keep just this model to avoid seeding
    # the 3000-bean sibling. Both target files end in independent model blocks.
    prefix = text[:text.index("\nmodel ")]
    start = text.index(f"model {model} {{")
    selected = prefix + "\n" + text[start:text.index("\n}", start) + 2] + text[text.index("\nfn lift_ok"):]
    name = f"sample{value}"
    (work / f"{name}.spock").write_text(bind(selected, model, const, value))
    subprocess.run([BIN / "examples/walk_dump", ".", str(WALKS), "6", f"{name}.spock"],
                   cwd=work, check=True, timeout=30)
    doc = json.loads((work / f"{name}__{model}.json").read_text())
    require(doc["model"] == model and len(doc["walks"]) == WALKS, (work, doc["run_outcome"]))
    points = set()
    for walk in doc["walks"]:
        require(walk["refused"] is None and walk["states"], (work, walk["outcome"]))
        for state in walk["states"]:
            fields = tuple(field["Int"] for field in state["fields"])
            require(all(type(x) is int for x in fields), fields)
            points.add(fields)
    return points


def learn(terms: list[str], const: str, samples: dict[int, set[tuple[int, ...]]]) -> list[str]:
    """Tier 0 subset. Keep only tight, unconditional bounds agreed by every instance."""
    candidates = []
    for i, j in itertools.permutations(range(len(terms)), 2):
        x, y = terms[i], terms[j]
        if all(max(s[i] - s[j] for s in states) == 0 for states in samples.values()):
            candidates.append(f"{x} <= {y}")
        if i < j and all(max(s[i] + s[j] for s in states) == k for k, states in samples.items()):
            candidates.append(f"({x} <= {const} && {y} <= {const} - {x})")
    return candidates


def measure(spec: str, model: str, const: str) -> dict:
    work, text = lift(spec, model, const)
    print(work)
    base = report(work, "plain", text, model)
    fields = text.split("struct State {", 1)[1].split("}", 1)[0]
    terms = ["self." + name for name in re.findall(r"^    (\w+):", fields, re.M)]
    samples = {k: sample(work, text, model, const, k) for k in VALUES}
    require(all(len(s) == len(terms) for states in samples.values() for s in states), work)
    candidates = learn(terms, const, samples)
    require(candidates, work)
    cert = text.replace("impl State {", "impl State {\n    fn learned(self) -> Bool { "
                        + " && ".join(candidates) + " }", 1)
    cert = cert.replace(f"model {model} {{", f"model {model} {{\n    inductive = [State::learned];", 1)
    checked = report(work, "certificate", cert, model)
    require(base["outcome"]["kind"] == "failed" and base["unknown"] == 0, work)
    require(checked["outcome"]["kind"] == "proved" and checked["obligations"] == checked["proved"]
            and checked["obligations"] > base["obligations"]
            and checked["unchecked"] == base["unchecked"], work)
    return dict(variant=work.name, learner_source="walk-bounds-v1", tier=0, instances=len(samples),
                instance_values=",".join(map(str, samples)),
                sampled_states=",".join(str(len(s)) for s in samples.values()),
                facts=0, terms=len(terms), candidate=" && ".join(candidates),
                plain=f'{base["proved"]}/{base["obligations"]}',
                closed=",".join(f["kind"] for f in base["failures"]),
                rechecked=f'{checked["proved"]}/{checked["obligations"]}',
                unchecked=",".join(checked["unchecked"]))


def control(path: str, model: str) -> dict:
    spec, selected, const = Path(path).stem.split("__")
    require(model == selected, path)
    work, text = lift(spec, model, const)
    print(work)
    # R=5 also tests the initial safety obligation with only four nodes.
    values = (*VALUES, 5) if spec == "stale_shrink" else VALUES
    witnesses = []
    for k in values:
        row = report(work, f"check{k}", bind(text, model, const, k), model, prove=False)
        if row["outcome"]["kind"] != "ok":
            require(row["trace"], work)
            witnesses.append(f'{k}:{row["outcome"]["name"]}')
            break
    # Structured states are outside the flat miner. Use the declared invariants
    # themselves as candidate strengthening, retaining all original obligations.
    inv = re.search(r"invariants = (\[[^;]+\]);", text.split(f"model {model} {{")[1])[1]
    cert = text.replace(f"model {model} {{", f"model {model} {{\n    inductive = {inv};", 1)
    proof = report(work, "promoted", cert, model)
    require(proof["outcome"]["kind"] == "failed" and proof["failed"] > 0, work)
    return dict(variant=work.name, tested=",".join(str(v) for v in values if v <= k),
                witness=",".join(witnesses) or "none", failed=proof["failed"], unknown=proof["unknown"])


def write(name: str, rows: list[dict]) -> None:
    with (OUT / name).open("w") as f:
        writer = csv.DictWriter(f, rows[0].keys(), delimiter="\t", lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)
    print((OUT / name).read_text())


if __name__ == "__main__":
    targets = [measure(*case) for case in CASES]
    require(any("step_type" in row["closed"] for row in targets), targets)
    write("targets.tsv", targets)
    ur = Path(__file__).with_name("UR5.tsv").read_bytes()
    require(hashlib.sha256(ur).hexdigest() ==
            "97fb9b54bc1436e7cc321d52da70b00cd2070ea16a18299e31ffc81d65efff83", "UR5 changed")
    write("controls.tsv", [control(*row) for row in csv.reader(ur.decode().splitlines(), delimiter="\t")])
