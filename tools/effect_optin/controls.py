"""Integration controls for Surface, benchmark consumers and missing audit inputs."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys

from compare import DUAL, HERE, read_exports, require


def surface(head, out):
    fixtures = {
        "tools/surface/opt_in/ordered.spock": {"m": None},
        "tools/surface/opt_in/inherent.spock": {"m": None},
        "tools/surface/opt_in/shared.spock": {"m": None},
        "tools/surface/opt_in/swapped.spock": {"m": None},
        "tools/surface/opt_in/effect_swap.spock": {"m": "a must get the Cell the last operation on it returned"},
        "tools/surface/opt_in/enumerated.spock": {f"m[First=A, Second={ty}]": None for ty in ("B", "C")},
        DUAL: {f"dual_{n}": None for n in (8, 20, 50)},
    }
    raw = out / "ast.jsonl"
    with raw.open("w") as log:
        subprocess.run([head / "spock/target/gate/examples/ast_dump", "--types", *fixtures],
                       cwd=head, check=True, stdout=log)
    rows = [json.loads(line) for line in raw.read_text().splitlines()]
    require(len(rows) == len(fixtures) and {r["entry"]: r["lowered"] for r in rows} == fixtures,
            "Surface control inputs or Rust verdicts differ")
    cwd = head / "formal/Surface"
    with (out / "surface.log").open("w") as log:
        subprocess.run(["lake", "build", "+Main"], cwd=cwd, check=True, stdout=log, stderr=subprocess.STDOUT)
    for command, minimum in [("d0", str(sum(map(len, fixtures.values())))), ("d05", "309")]:
        subprocess.run(["lake", "env", "lean", "--run", "Main.lean", command, raw, minimum],
                       cwd=cwd, check=True)
    subprocess.run(["lake", "env", "lean", "--run", HERE / "Callables.lean", raw],
                   cwd=cwd, check=True)


def consumers(work, out):
    spock = work / "head/spock"
    cli = spock / "target/gate/spock"
    inventory = {}
    for side in ("base", "head"):
        folder = out / side
        command = [sys.executable, "-B", "bench/effects/rq1.py", "--spock",
                   work / side / "spock/target/gate/spock"]
        subprocess.run([*command, "--ir-only", "--out", folder / "ir"], cwd=spock, check=True)
        results = json.loads((folder / "ir/rq1.json").read_text())["results"]
        inventory[side] = {(r["bench"], r["model"]) for r in results if r["same_ir"] is True}
        require(len(results) == len(inventory[side]) == 14, results)
        subprocess.run([*command, "--only", "token_ring/bag", "--backends", "vm",
                        "--repeats", "1", "--out", folder], cwd=spock, check=True)
        row, = json.loads((folder / "rq1.json").read_text())["results"]
        require(row["bench"] == "token_ring/bag" and row["backend"] == "vm"
                and row["same_ir"] is True and row["same_answer"] is True
                and row["answer"] == {v: [["ok", 6, 6]] for v in ("effect", "wrapped", "inline")}, row)
    require(inventory["base"] == inventory["head"], inventory)
    subprocess.run([sys.executable, "-B", "-m", "unittest",
                    "redteam.engine.test_rewrite_fuzz.Oracles.test_a_type_parameter_spelled_as_a_trait_keeps_the_program"],
                   env=dict(os.environ, SPOCK=str(cli)), cwd=spock, check=True)

    root = out / "fault"
    root.mkdir()
    spec = root / Path(DUAL).name
    for diagnostic in [f"{root}: no interface files",
                       f"{spec}: exact model mismatch, missing={{'dual_20'}} extra=set()"]:
        result = subprocess.run([sys.executable, "-B", HERE.parents[1] / "spock/redteam/engine/effects_reduce_diff.py",
                                 "--base", cli, "--spock", HERE / "drop_model.py", root],
                                cwd=spock, env=dict(os.environ, REAL_SPOCK=str(cli)), text=True, capture_output=True)
        require(result.returncode == 1 and result.stderr.strip() == diagnostic, result)
        print("expected refusal", result.returncode, diagnostic)
        if not spec.exists():
            shutil.copy(work / "head" / DUAL, spec)


def missing_export(out):
    rows = json.loads((out / "head-plain.json").read_text())
    row = next(r for r in rows if r.get("model") == "dual_20")
    empty = out / "empty"
    empty.mkdir()
    for inputs, expected in [([], f"{empty}: empty inventory"),
                             ([row], f"missing export {(DUAL, 'dual_20')} at "
                                     f"{empty}/spock_bench_traits_dual_pipeline_traits__dual_20.json")]:
        try:
            read_exports(empty, inputs)
        except ValueError as error:
            require(str(error) == expected, error)
            print("expected refusal", error)
        else:
            raise ValueError(f"accepted invalid inventory {inputs}")


if __name__ == "__main__":
    work, out = (Path(arg).resolve() for arg in sys.argv[1:])
    missing_export(out)
    surface(work / "head", out)
    consumers(work, out)
