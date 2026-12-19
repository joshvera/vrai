"""Generate specialization families, observe Spock and compare the two Lean frontends (#551)."""
import argparse
import collections
import json
import random
import subprocess
from dataclasses import dataclass
from pathlib import Path
from typing import Iterator, Literal


@dataclass(frozen=True)
class Family:
    name: str
    shape: Literal["number", "mixed", "binary", "assign", "Set", "Seq"]
    x: int
    p: bool = False
    q: bool = True
    depth: int = 0

    @property
    def types(self) -> tuple[str, str]:
        if self.shape in ("mixed", "binary"):
            return "Bool", "Int"
        if self.shape in ("Seq", "Set"):
            return f"{self.shape}<Nat>", f"{self.shape}<Int>"
        return "Nat", "Int"

    def body(self) -> str:
        if self.shape == "binary":
            return "if p { n } else { x }"
        body = "x"
        for _ in range(self.depth + 1):
            body = f"if p {{ n }} else if q {{ {body} }} else {{ n }}"
        return body

    def args(self, ty: str) -> list[bool | int]:
        if ty == "Bool":
            return [self.p, self.q, False, True]
        return [self.p, self.q, 5, self.x]

    def value(self, ty: str) -> int | str:
        _, _, n, x = self.args(ty)
        value = int(n if self.p or (not self.q and self.shape != "binary") else x)
        return "fault" if value < 0 and "Nat" in ty else value

    def call(self, ty: str) -> str:
        p, q, n, x = [str(a).lower() for a in self.args(ty)]
        if self.shape == "Seq":
            n, x = f"[{n}]", f"[{x}]"
        if self.shape == "Set":
            n, x = f"{{{n}}}", f"{{{x}}}"
        call = f"Box::<{ty}>::pick_value({p}, {q}, {n}, {x})"
        if ty == "Bool":
            return f"if {call} {{ 1 }} else {{ 0 }}"
        if self.shape in ("Seq", "Set"):
            # Compare the complete collection and evaluate the call only once.
            return (f"{{ let items = {call}; if items == {n} {{ 5 }} "
                    f"else if items == {x} {{ {self.x} }} else {{ 999 }} }}")
        return call

    def program(self, target: str, order: list[str]) -> str:
        n, x = "Nat", "Int"
        if self.shape in ("mixed", "binary", "Seq"):
            n = x = "T"
        if self.shape == "Set":
            n = x = "Set<Int>"
        bindings, results = [], []
        for i, ty in enumerate(order):
            if ty == "other":
                bindings.append("let unrelated = Other::<Bool>::pick_value(true);")
                continue
            call = self.call(ty)
            if ty != target:
                # Force checking and translation, but never execute a sibling's fault.
                call = f"if false {{ {call} }} else {{ 0 }}"
            else:
                results.append(f"v{i}")
            ann = ": Nat" if self.shape == "assign" and ty == target else ""
            bindings.append(f"let v{i}{ann} = {call};")
        result = results[0]
        if len(results) == 2:
            result = f"if {result} == {results[1]} {{ {result} }} else {{ 999 }}"
        lets = "\n        ".join(bindings)
        return f"""struct Box<T> {{ value: T }}
impl<T> Box<T> {{
    fn pick_value(p: Bool, q: Bool, n: {n}, x: {x}) -> T {{ {self.body()} }}
}}
struct Other<T> {{ value: T }}
impl<T> Other<T> {{ fn pick_value(x: T) -> T {{ x }} }}
struct S {{ n: Int }}
impl S {{
    action init() -> S {{
        {lets}
        S {{ n: {result} }}
    }}
    action next(self) -> S {{ require self.n >= 0; self }}
    fn ok(self) -> Bool {{ self.n != -7 }}
    fn expose(self) -> Bool {{ false }}
}}
model m {{ init = S::init; next = S::next; invariants = [S::ok]; deadlock = false; }}
model readout {{ ..m; invariants = [S::expose]; }}
"""

    def requests(self, order: list[str]) -> list[dict]:
        # F0029 M2 accepts scalar declarations only. Supply the explicit requests in order.
        return [dict(owner="Other", ty="Bool", args=[True]) if t == "other" else
                dict(owner="Box", ty=t, args=self.args(t)) for t in order if "<" not in t]


def families(start: int, count: int) -> Iterator[Family]:
    yield Family("negative", "number", -1)
    yield Family("unsafe", "number", -7)
    yield Family("positive", "number", 4)
    yield Family("narrow", "assign", -1)
    yield Family("nested", "number", -3, depth=1)
    yield Family("layout", "mixed", -1)
    yield Family("single", "binary", -1)
    yield Family("sequence", "Seq", 2)
    yield Family("set", "Set", -1)
    for seed in range(start, start + count):
        rng = random.Random(seed)
        shape = rng.choice(["number", "assign", "mixed", "Seq", "Set"])
        x = rng.randint(1, 50) if shape == "Seq" else rng.choice([-7, -1, rng.randint(-50, 50)])
        yield Family(f"seed{seed}", shape, x, rng.choice([True, False]),
                     rng.choice([True, False]), rng.randrange(4))


def variants(a: str, b: str) -> dict[str, list[str]]:
    return {"alone": [a], "combined": [a, b], "reverse": [b, a],
            "repeat": [a, b, a], "unrelated": [a, "other"], "extended": [a, "other", b]}


def observe(binary: Path, path: Path) -> dict:
    def run(model: str) -> dict:
        result = subprocess.run([binary, "check", path, "--model", model, "--json",
                                 "--workers", "1"], capture_output=True, text=True, timeout=30)
        if result.returncode not in (0, 1, 150):
            raise RuntimeError((path, result.returncode, result.stderr))
        return json.loads(result.stdout)

    report = run("m")
    outcome = report["outcome"]
    if outcome.get("cause") == "undefined" and "is not a Nat" in outcome["message"]:
        return {"fault": True}
    if outcome["kind"] not in ("ok", "invariant"):
        raise RuntimeError((path, outcome))
    readout = run("readout")
    if readout["outcome"] != {"kind": "invariant", "name": "S::expose"}:
        raise RuntimeError((path, readout))
    value = readout["trace"][0]["state"]["n"]
    if outcome["kind"] == "invariant":
        return {"value": value, "verdict": "unsafe"}
    # Exactly one initial state and either one self-loop or a refused input.
    if report["generated"] not in (1, 2) or report["distinct"] != 1:
        raise RuntimeError((path, report))
    return {"value": value, "verdict": "safe", "refused": report["generated"] == 1}


def prepare(out: Path, binary: Path, dump: Path, start: int, count: int) -> None:
    out.mkdir(parents=True, exist_ok=False)
    rows = {}
    for family in families(start, count):
        for a, b in (family.types, family.types[::-1]):
            for variant, order in variants(a, b).items():
                key = f"{family.name}-{a.split('<')[-1].rstrip('>')}-{variant}"
                path = out / f"{key}.spock"
                path.write_text(family.program(a, order))
                value = family.value(a)
                if family.shape == "assign" and isinstance(value, int) and value < 0:
                    value = "fault"
                expected = ({"fault": True} if value == "fault" else
                            {"value": value, "verdict": "unsafe"} if value == -7 else
                            {"value": value, "verdict": "safe", "refused": value < 0})
                rows[key] = dict(expected=expected, rust=observe(binary, path),
                                 known=family.shape == "mixed" and b in order,
                                 requests=family.requests(order),
                                 provider=[1 if t == "other" else family.value(t)
                                           for t in order if "<" not in t])
    paths = sorted(out.glob("*.spock"))
    with (out / "inputs.jsonl").open("w") as stream:
        for offset in range(0, len(paths), 100):
            batch = paths[offset:offset+100]
            result = subprocess.run([dump, *batch], capture_output=True, text=True,
                                    check=True, timeout=60)
            for line, path in zip(result.stdout.splitlines(), batch, strict=True):
                graph = json.loads(line)
                if Path(graph["entry"]).name != path.name or graph.get("lowered") != {"m": None, "readout": None}:
                    raise RuntimeError((path, graph.get("error"), graph.get("lowered")))
                print(json.dumps(dict(key=path.stem, graph=graph,
                                      requests=rows[path.stem]["requests"])), file=stream)
    (out / "expected.json").write_text(json.dumps(rows, indent=2))
    print(f"Prepared {len(rows)} parsed models")


WRONG_LAYOUT = {"rejected": "translator: a block has the wrong type"}


def read_results(out: Path, side: str, rows: dict) -> dict:
    data = {}
    for line in (out / side / "observed.jsonl").read_text().splitlines():
        row = json.loads(line)
        key = row.pop("key")
        if key in data:
            raise ValueError(f"duplicate result {key}")
        data[key] = row
    if not rows or data.keys() != rows.keys():
        raise ValueError(f"{side} missing or unexpected results {rows.keys() ^ data.keys()}")
    return data


def differences(rows: dict, results: dict) -> tuple[set[str], list[str]]:
    changed, known = set(), []
    for key, row in rows.items():
        result = results[key]
        family, target, _ = key.split("-")
        alone = f"{family}-{target}-alone"
        expected = row["expected"]
        if row["rust"] != rows[alone]["rust"] or row["rust"] != expected:
            changed.add(key)
        # For #550, only the first instantiated type loses its suffix.
        # Never exempt the sibling, a changed value or a different refusal.
        bodies = result["bodies"]
        provider = result["provider"]
        requests = row["requests"]
        if len(bodies) != len(requests) or provider != row["provider"]:
            changed.add(key)
            continue
        refused = row["known"] and result["current"] == WRONG_LAYOUT
        if refused:
            known.append(key)
        elif result["current"] != results[alone]["current"] or result["current"] != expected:
            changed.add(key)
        for i, req in enumerate(requests):
            if req["owner"] == "Other":
                if bodies[i] != 1:
                    changed.add(key)
                continue
            base = results[f"{family}-{req['ty']}-alone"]
            if provider[i] != base["provider"][0]:
                changed.add(key)
            if refused and req["ty"] == requests[0]["ty"]:
                if bodies[i] != WRONG_LAYOUT:
                    changed.add(key)
            elif bodies[i] != base["bodies"][0] or bodies[i] != provider[i]:
                changed.add(key)
    return changed, known


def check(out: Path, strict: bool) -> None:
    rows = json.loads((out / "expected.json").read_text())
    original = read_results(out, "Original", rows)
    changed, known = differences(rows, original)
    if known:
        print(f"#550 translator refusal in {len(known)} models: {', '.join(known)}")
    if strict:
        changed.update(known)
    if changed:
        for key in sorted(changed)[:10]:
            print(key, rows[key], original[key])
        raise SystemExit(f"{len(changed)} specialization differences")
    refusals = sum(r["rust"].get("refused", False) for r in rows.values())
    counts = collections.Counter(
        "fault" if result.get("fault") else result["verdict"]
        for result in (r["rust"] for r in rows.values()))
    print(f"{len(rows)} Rust models {dict(counts)}, {refusals} refused steps, {len(rows)-len(known)} translated, "
          f"{sum(len(r['provider']) for r in original.values())} F0029 scalar requests")

    for side, key, witness in [
        ("Shared", "single-Bool-combined", [WRONG_LAYOUT, -1]),
        ("Drop", "negative-Nat-combined", [-1, -1]),
        ("Move", "negative-Nat-combined", [-1, "fault"]),
    ]:
        mutant = read_results(out, side, rows)
        hits, _ = differences(rows, mutant)
        if key not in hits or mutant[key]["bodies"] != witness:
            raise SystemExit(f"{side} missed its witness: {key} {mutant[key]}")
        for k, r in mutant.items():
            if r["provider"] != original[k]["provider"] or (k.endswith("-alone") and r != original[k]):
                raise SystemExit(f"{side} changed a control: {k}")
        print(f"{side} detected in {len(hits)} models, {key} {original[key]['bodies']} -> {witness}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="command", required=True)
    make = sub.add_parser("prepare")
    make.add_argument("out", type=Path)
    make.add_argument("binary", type=Path)
    make.add_argument("dump", type=Path)
    make.add_argument("--start", type=int, default=0)
    make.add_argument("--count", type=int, default=0)
    compare = sub.add_parser("check")
    compare.add_argument("out", type=Path)
    compare.add_argument("--strict", action="store_true", help="also fail on #550")
    args = parser.parse_args()
    if args.command == "prepare":
        if args.start < 0 or args.count < 0:
            parser.error("seeds and counts must be nonnegative")
        prepare(args.out, args.binary, args.dump, args.start, args.count)
    else:
        check(args.out, args.strict)
