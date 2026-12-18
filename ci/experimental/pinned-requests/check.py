"""Generate the omitted C8/C9 rows from historical, bound Spock IR."""
import argparse
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory
import tomllib

from props import (INVENTORY, ITEMS, claim_scopes, decode, exact, headline_inventory,
                   parse_expectations, require)

EXPECTED = Path("ci/props_expected.txt")
MARKER = "# Generated from the C8/C9 review pins by pinned-requests. No checker credit.\n"
OMITTED = ("external", "unchecked:legacy effects", "unchecked:legacy effects")

CLI = Path("legacy/spock/target/debug/spock").resolve()
# Expand only the two historical abbreviations. New pins must be full SHAs.
ABBREVIATIONS = {
    "4fe6f53": "4fe6f535acebe1cfb04239606b2497d62ad8f519",
    "21f8d8c": "21f8d8cbcc43f923f8b3350bb783e627ced3d92a",
}


def revision(model: str) -> str:
    rev = model.removeprefix("testbed@").split("/", 1)[0]
    pin = ABBREVIATIONS.get(rev, rev)
    require(re.fullmatch("[0-9a-f]{40}", pin), f"{model}: need full testbed SHA")
    return pin


def export(claim: str, model: str) -> list[str]:
    root = Path(claim).resolve()
    pin = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=root, text=True).strip()
    require(pin == revision(model), f"{claim}: wrong checkout for {model}")
    entry, name = model.split("/", 1)[1].split()
    require((root / entry).resolve().is_relative_to(root) and entry.startswith("specs/"),
            f"{model}: expected a testbed spec")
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
        require(not ref["fairness"], f"{model}: unexpected refinement fairness")
        spec = source(program["actions"][ref["init"]])
        require(spec == source(program["actions"][ref["next"]]) and spec != entry,
                f"{model}: inconsistent refinement source")
        steps.remove(ref["name"])
        temporal.remove(ref["name"] + ": initial states")
        requests.append(f"refinement {spec}::{ref['name']}")
    require(not steps and not temporal and not ir["fairness"],
            f"{model}: unexpected additional requests or fairness")
    return requests


def generate(manifest, models, text):
    require(text.count(MARKER) == 1, f"{EXPECTED}: missing or duplicate generated marker")
    prefix, tail = text.split(MARKER)
    require(all(line.startswith("testbed@") for line in tail.splitlines()),
            f"{EXPECTED}: refusing to replace non-testbed rows")
    corpus = parse_expectations(EXPECTED, None, prefix.splitlines())
    require(not any(model.startswith("testbed@") for model, _ in corpus),
            f"{EXPECTED}: testbed row outside generated section")
    rows = []
    for model, claim in models.items():
        for request in export(claim, model):
            print(model, request, flush=True)
            rows.append(" | ".join((model, request, *OMITTED)) + "\n")
    generated = prefix + MARKER + "".join(rows)
    ledger = parse_expectations(EXPECTED, None, generated.splitlines())
    snapshot = headline_inventory(ledger, manifest)
    print(f"{len(rows)} requests across {len(models)} models, both tiers omitted")
    return generated, snapshot


def external(text):
    ledger = parse_expectations(EXPECTED, None, text.splitlines())
    return {k: v for k, v in ledger.items() if k[0].startswith("testbed@")}


def control(original, manifest):
    # Delete one inherited invariant and sync the headline counts. This passes
    # model coverage, so the pinned export must be what rejects the change.
    ledger = parse_expectations(EXPECTED, None, original.splitlines())
    key, = [k for k in ledger if k[0].endswith(" cert3_small")
            and k[1] == "invariant State::election_safety"]
    row = " | ".join((*key, *ledger.pop(key))) + "\n"
    with TemporaryDirectory() as tmp:
        root = Path(tmp)
        for folder in ("docs", "legacy", "C8", "C9"):
            (root / folder).symlink_to(Path(folder).resolve())
        (root / "ci").mkdir()
        (root / EXPECTED).write_text(original.replace(row, ""))
        (root / INVENTORY).write_text(headline_inventory(ledger, manifest))
        cmd = [sys.executable, "-BOO", str(Path(__file__).resolve())]
        red = subprocess.run([*cmd, "check"], cwd=root, text=True, stderr=subprocess.PIPE)
        reason = f"ValueError: pinned requests: missing {[key]}, unexpected []"
        require(red.returncode == 1 and red.stderr.rstrip().endswith(reason),
                f"expected rejection of {key}, got exit {red.returncode}: {red.stderr}")
        print("Rejected inherited request deletion:", reason, flush=True)
        subprocess.run([*cmd, "write"], cwd=root, check=True)
        for path in (EXPECTED, Path(INVENTORY)):
            require((root / path).read_bytes() == path.read_bytes(), f"failed to restore {path}")
        print("Regenerated both files byte for byte")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=["pins", "check", "write", "control"])
    mode = parser.parse_args().mode
    manifest = tomllib.loads(Path(ITEMS).read_text())
    _, models = claim_scopes(manifest)
    if mode == "pins":
        for claim in ("C8", "C9"):
            pin, = {revision(model) for model, cid in models.items() if cid == claim}
            print(f"{claim}={pin}")
        return

    original = EXPECTED.read_bytes().decode()
    if mode == "control":
        control(original, manifest)
        return
    generated, snapshot = generate(manifest, models, original)
    if mode == "write":
        EXPECTED.write_text(generated)
        Path(INVENTORY).write_text(snapshot)
    else:
        exact("pinned requests", external(generated), external(original))
        require(original == generated, f"stale {EXPECTED}: regenerate pinned requests")
        require(Path(INVENTORY).read_bytes() == snapshot.encode(), f"stale {INVENTORY}")


if __name__ == "__main__":
    main()
