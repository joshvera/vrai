"""Cross-check the experimental temporal obligations on actual Spock models."""

import json
import os
import subprocess
import tempfile
from copy import deepcopy
from pathlib import Path

from obligations import PIPELINE, evidence, matches

SPEC = Path("formal/Pipeline/scripts/obligations.spock")
BIN = Path("spock/target/release")
EXPORT = Path(os.environ.get("SPOCK_EXPORT", BIN / "examples/ast_dump"))

# Counter/bit flip loop. Each entry is (enabled bits, taken bits, fair).
FLIPS = {
    "identity": ("11", "11", True), "identity_sf": ("11", "11", True),
    "projected": ("11", "00", False), "projected_sf": ("11", "00", False),
    "disabled": ("00", "00", True), "disabled_sf": ("00", "00", True),
    "weak": ("10", "00", True), "strong": ("10", "00", False),
}
OTHER_COUNTERS = {"bound_rules", "closing", "different_pair"}
INCONCLUSIVE = {
    "trapped", "pruned", "prune_step", "excluded", "no_fair_run",
    "fault_view", "fault_action", "different_pair", "unsupported",
}


def cycle(row: dict, states: list) -> tuple[str, str, bool]:
    """Close the loop, allowing implicit stutter. Use the actual target index."""
    rule, = row["engine"]["fairness"]
    nodes = [s["state"] for s in row["states"]]
    indices = [nodes.index(s) for s in states]
    enabled, taken = "", ""
    for i, j in zip(indices, indices[1:] + indices[:1]):
        assert i == j or j in row["states"][i]["edges"], (row["model"], i, j)
        enabled += "1" if i in rule["enabled"] else "0"
        taken += "1" if [i, j] in rule["taken"] else "0"
    owes = "1" in enabled if rule["strong"] else "0" not in enabled
    return enabled, taken, not owes or "1" in taken


def check_counters(rows: dict, rust: dict) -> None:
    for name, expected in FLIPS.items():
        row = rows[name]
        assert row["engine"] == row["constrained"], name
        rule, = row["engine"]["fairness"]
        assert rule["strong"] == (name.endswith("_sf") or name == "strong")
        assert rule["projected"] == (not name.startswith("identity"))
        assert (rule["activation"] == "absent") == name.startswith("disabled")
        assert cycle(row, [[0, False], [0, True]]) == expected, name
        assert cycle(row, [[0, True]])[2] == (expected[0][-1] == "0"), name
        failed = expected[2]
        prop, = row["engine"]["properties"]
        assert prop["search"] == ("fair counterexample" if failed else "no counterexample")
        result = rust[name]
        assert result["outcome"]["kind"] == ("property" if failed else "ok"), result
        if failed:
            loop = result["trace"][result["back_to"]:]
            assert cycle(row, [[s["state"]["n"], s["state"]["b"]] for s in loop])[2]
    increments = [[n, False] for n in range(3)]
    assert cycle(rows["strong"], increments) == ("111", "111", True)
    assert cycle(rows["closing"], increments) == ("001", "001", True)
    other, = rows["different_pair"]["engine"]["fairness"]
    assert len(other["enabled"]) == 3 and not other["taken"]
    rules = rows["bound_rules"]["engine"]["fairness"]
    assert len({r["site"] for r in rules}) == len(rules) == 5
    assert rules[0]["taken"] == rules[-1]["taken"]
    for k, rule in enumerate(rules[1:4]):
        assert f"[{k}]=TypedTLA.Val.int {k}" in rule["site"]
        ns = [rows["bound_rules"]["states"][i]["state"][0] for i in rule["enabled"]]
        assert ns == [(k - 1) % 3] * 2


def check_walk(row: dict, data: dict) -> None:
    """Compare every reachable counter node and outgoing pair with Engine::Probe."""
    def decode(fields: list) -> list:
        n, bit = fields
        return [n["Int"], bit["Bool"]]

    nodes = [s["state"] for s in row["states"]]
    rules = row["engine"]["fairness"]
    seen = set()
    for walk in data["walks"]:
        probe = walk["probe"]
        assert [h["strong"] for h in probe["helpers"]] == [r["strong"] for r in rules]
        if row["model"] == "bound_rules":
            assert [h["binders"] for h in probe["helpers"]] == [
                [], [{"Int": 0}], [{"Int": 1}], [{"Int": 2}], []]
        for state, at in zip(walk["states"], probe["at"], strict=True):
            i = nodes.index(decode(state["fields"]))
            seen.add(i)
            targets = [nodes.index(decode(fields)) for _, fields in at["succs"]]
            assert sorted(targets) == sorted(row["states"][i]["edges"]), (row["model"], i)
            for rule, helper in zip(rules, at["helpers"], strict=True):
                label = row["model"], rule["site"], i
                assert helper["enabled"] is (i in rule["enabled"]), label
                assert helper["taken"] == [[i, j] in rule["taken"] for j in targets], label
                assert helper["view"] == ({"Int": nodes[i][0]} if rule["projected"] else None), label
    assert seen == set(range(len(nodes))), (row["model"], seen)


def check_mixed_conjuncts(row: dict) -> None:
    # The same pair in both orders catches short-circuiting on either side.
    for mode in ("constrained", "engine"):
        props = row[mode]["properties"]
        assert len(props) == 4, (mode, props)
        for i in range(2):
            left, right = props[2 * i:2 * i + 2]
            root, side = left["site"].rsplit("/", 1)
            assert root.startswith(f"properties[{i}]@") and side == "left"
            assert right["site"] == root + "/right"
            valid, failed = (left, right) if i == 0 else (right, left)
            assert valid["search"] == "fair counterexample" and valid["prefix"] == [0, 1]
            trigger, owed = valid["triggers"]
            assert trigger["site"] == valid["site"] and owed["site"] == valid["site"] + "/owed"
            for hit in (trigger, owed):
                assert hit["activation"] == "witnessed" and hit["prefix"] == [0, 1]
            assert failed["search"] == "inconclusive"
            assert failed["reason"] == "undefined state predicate"


def check_obligations(rows: dict, rust: dict) -> None:
    assert {k for k, v in rows.items() if v["closure"] == "inconclusive"} == INCONCLUSIVE
    for name, row in rows.items():
        if "states" not in row:
            assert name in {"fault_view", "fault_action", "excluded", "unsupported"}
            continue
        assert row["safety"], name
        for i, state in enumerate(row["states"]):
            path = state["prefix"]
            assert path[0] in row["initial"] and path[-1] == i
            assert all(t in row["states"][s]["edges"] for s, t in zip(path, path[1:]))
        for mode in ("constrained", "engine"):
            result = row[mode]
            assert (result["unextendedPrefix"] is None) == (result["closure"] == "established")
            if result["closure"] != "established":
                assert all(p["search"] != "no counterexample" for p in result["properties"])
    for name in ("pruned", "prune_step"):
        row = rows[name]
        assert row["constrained"]["good"] == [0] and not row["engine"]["good"]
        assert row["constrained"]["fairness"][0]["enabled"] == []
        assert row["engine"]["fairness"][0]["enabled"] == [0]
    assert "initial" in rows["excluded"]["reason"]
    for name in ("fault_view", "fault_action"):
        assert "fairness evaluation failed" in rows[name]["reason"]
    assert "fairness[1]" in rows["unsupported"]["reason"]
    assert rows["empty"]["emptyFairness"] and rows["named_empty"]["emptyFairness"]
    assert len(rows["named_empty"]["engine"]["fairness"]) == 1
    assert not rows["transient"]["engine"]["fairness"][0]["subAction"]
    trapped = rows["trapped"]["engine"]
    assert trapped["good"] == [0, 1] and trapped["unextendedPrefix"] == [0, 2]
    first, second = trapped["properties"]
    assert first["triggers"][0]["activation"] == "trapped"
    assert first["triggers"][0]["prefix"] == [0, 2]
    assert second["search"] == "fair counterexample" and second["prefix"] == [0, 1]
    assert rust["trapped"]["outcome"]["name"] == "Phase::visit_trap"
    assert rust["no_fair_run"]["outcome"]["cause"] == "fairness"
    assert rust["mixed_conjuncts"]["outcome"]["cause"] == "undefined"
    check_mixed_conjuncts(rows["mixed_conjuncts"])

    def props(name: str) -> list:
        return rows[name]["engine"]["properties"]

    assert props("empty")[0]["reason"] == "empty domain"
    assert props("no_fair_run")[0]["triggers"][0]["activation"] == "no fair run"
    assert props("escaped")[0]["triggers"][0]["activation"] == "witnessed"
    assert props("escaped")[0]["search"] == "no counterexample"
    assert [p["triggers"][0]["activation"] for p in props("idle")] == [
        "witnessed", "unreachable", "unreachable"]
    assert props("idle")[0]["triggers"][1]["activation"] == "unreachable"
    inline = props("inline_trigger")
    assert len(inline) == 2 and inline[0]["site"] != inline[1]["site"]
    assert all(p["search"] == "fair counterexample" for p in inline)
    toggle = props("toggle")
    assert len({p["site"] for p in toggle}) == len(toggle) == 8
    assert [p["triggers"][0]["activation"] for p in toggle[:5]] == [
        "witnessed", "witnessed", "unreachable", "absent at init", "witnessed"]
    assert toggle[1]["triggers"][1]["prefix"] == [0, 1]
    assert toggle[1]["search"] == "no counterexample"
    assert props("unfair")[1]["search"] == "fair counterexample"
    assert rust["unfair"]["outcome"]["name"] == "Phase::returns"

def check_replay(graph: Path, saved: dict) -> None:
    current = evidence(graph, "toggle")
    assert matches(saved, current)
    swapped = deepcopy(saved)
    props = swapped["report"]["engine"]["properties"]
    props[1], props[2] = props[2], props[1]
    assert not matches(swapped, current)
    dropped = deepcopy(saved)
    dropped["report"]["constrained"]["properties"].pop()
    assert not matches(dropped, current)
    # Even an edit outside the selected model invalidates the graph binding.
    mutant = graph.with_suffix(".spock")
    mutant.write_text(SPEC.read_text())
    new = graph.with_name("changed.json")
    new.write_bytes(subprocess.check_output([EXPORT, mutant]))
    before = evidence(new, "toggle")
    mutant.write_text(mutant.read_text().replace("constraints = [Phase::zero]", "constraints = [Phase::good]"))
    new.write_bytes(subprocess.check_output([EXPORT, mutant]))
    after = evidence(new, "toggle")
    assert before["report"] == after["report"] and not matches(before, after)
    assert "initial" in evidence(new, "pruned")["report"]["reason"]


def check_refusals(graph: Path) -> None:
    for name, field, reason in (
        ("closing", "rejected", "translator: the model's fairness is not modelled "
         "(translator: fairness: not a list of fairness conditions)"),
        ("pruned", "why", "constraints not supported"),
    ):
        result = subprocess.run([PIPELINE, "props", graph, name], stdout=subprocess.PIPE)
        assert result.returncode == 1 and json.loads(result.stdout)[field] == reason, result
    for side in ("model", "spec"):
        cmd = [PIPELINE, "refine", graph, f"projected_{side}", "0"]
        result = subprocess.run(cmd, stdout=subprocess.PIPE, text=True)
        assert result.returncode == 1 and f"{side}'s fairness is not modelled" in result.stdout, result


def main() -> None:
    if not __debug__:
        raise SystemExit("run with Python assertions enabled")
    with tempfile.TemporaryDirectory() as tmp:
        graph = Path(tmp) / "models.json"
        graph.write_bytes(subprocess.check_output([EXPORT, SPEC]))
        # Intentional violations, excluded initialization and an undefined antecedent.
        run = subprocess.run([BIN / "spock", "check", "--workers", "1", "--json", SPEC],
                             stdout=subprocess.PIPE)
        assert run.returncode == 150, run  # Outcome::Error
        results = [json.loads(line) for line in run.stdout.splitlines()]
        rust = {r["model"]: r for r in results}
        assert list(rust) == json.loads(graph.read_bytes())["models"] and len(rust) == len(results)
        assert {k for k, r in rust.items() if r["outcome"]["kind"] == "error"} == {
            "excluded", "no_fair_run", "mixed_conjuncts"}
        saved = {name: evidence(graph, name) for name in rust}
        rows = {name: entry["report"] for name, entry in saved.items()}
        check_counters(rows, rust)
        check_obligations(rows, rust)
        check_replay(graph, saved["toggle"])
        check_refusals(graph)
        subprocess.run([BIN / "examples/walk_dump", tmp, "20", "40", SPEC], check=True)
        names = set(FLIPS) | OTHER_COUNTERS
        for name in sorted(names):
            path, = Path(tmp).glob(f"*__{name}.json")
            check_walk(rows[name], json.loads(path.read_bytes()))
        print(f"{len(rows)} temporal models, {len(names)} complete engine label comparisons, "
              "3 stale reports and 4 legacy refusals checked")


if __name__ == "__main__":
    main()
