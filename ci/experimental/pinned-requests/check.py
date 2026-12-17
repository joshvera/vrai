"""#191 experiment: compare the omitted C8/C9 rows to historical, bound Spock IR."""
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import tomllib

from props import ITEMS, claim_scopes, decode, exact, expectations, headline_inventory, require

CLI = Path("legacy/spock/target/debug/spock").resolve()
PINS = {
    "C8": "4fe6f535acebe1cfb04239606b2497d62ad8f519",
    "C9": "21f8d8cbcc43f923f8b3350bb783e627ced3d92a",
}


def export(claim: str, model: str) -> list[str]:
    root = Path(claim).resolve()
    pin = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=root, text=True).strip()
    require(pin == PINS[claim], f"{claim}: wrong checkout")
    prefix = f"testbed@{pin[:7]}/"
    require(model.startswith(prefix), f"{model}: review pin changed")
    entry, name = model.removeprefix(prefix).split()
    with TemporaryDirectory() as tmp:
        output = Path(tmp) / "ir.json"
        subprocess.run([CLI, "check", entry, "--model", name, "--ir-json", output],
                       cwd=root, check=True, timeout=60)
        program = decode(output.read_text())

    def source(item: dict) -> str:
        file = program["files"][item["span"]["file"]]
        return (root / file).resolve().relative_to(root).as_posix()

    ir = program["model"]
    require(ir["name"] == name and source(ir) == entry, f"{model}: wrong exported model")
    requests = []
    for index in ir["invariants"]:
        fn = program["fns"][index]
        require(source(fn) == entry, f"{model}: unexpected external invariant")
        requests.append(f"invariant {fn['name']}")

    # In these pins each refinement generates exactly one step and one initial
    # property. Account for them once under the spec's own source identity.
    steps = [program["fns"][i]["name"] for i in ir["step_properties"]]
    temporal = [p["name"] for p in ir["properties"]]
    for ref in ir.get("refinements", []):
        spec = source(program["actions"][ref["init"]])
        require(spec == source(program["actions"][ref["next"]]) and spec != entry,
                f"{model}: inconsistent refinement source")
        steps.remove(ref["name"])
        temporal.remove(ref["name"] + ": initial states")
        requests.append(f"refinement {spec}::{ref['name']}")
    require(not steps and not temporal and not ir["fairness"],
            f"{model}: unexpected additional requests or fairness")
    return requests


def compare(derived: list[tuple[str, str]], ledger: dict) -> None:
    require(len(derived) == len(set(derived)), "duplicate exported request")
    external = {key: row for key, row in ledger.items() if key[0].startswith("testbed@")}
    exact("pinned requests", derived, external)
    for key, row in external.items():
        require(row == ("external", "unchecked:legacy effects", "unchecked:legacy effects"),
                f"{key}: historical export grants no checker credit")


def main() -> None:
    manifest = tomllib.loads(Path(ITEMS).read_text())
    _, models = claim_scopes(manifest)
    ledger = expectations("ci/props_expected.txt", None)
    derived = []
    for model, claim in models.items():
        for request in export(claim, model):
            print(model, request, flush=True)
            derived.append((model, request))
    compare(derived, ledger)
    print(f"{len(derived)} requests across {len(models)} models, both tiers omitted")

    # The existing generator validates model coverage, but a missing inherited
    # request still leaves that model represented. Exercise this with real IR.
    key, = [k for k in derived if k[0].endswith(" cert3_small")
            and k[1] == "invariant State::election_safety"]
    reduced = ledger.copy()
    del reduced[key]
    headline_inventory(reduced, manifest)
    try:
        compare(derived, reduced)
    except ValueError as error:
        require(str(key) in str(error), f"wrong rejection: {error}")
        print("Rejected omission accepted by the inventory generator:", error)
    else:
        raise ValueError("missing inherited invariant went unnoticed")


if __name__ == "__main__":
    main()
