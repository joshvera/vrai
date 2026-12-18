"""Exercise the typed property route independently of the obligations report."""

import json
import sys
import subprocess
import tempfile
from pathlib import Path

from obligations import PIPELINE
from obligations_test import BIN, EXPORT, SPEC


def props(graph: Path, name: str) -> dict:
    run = subprocess.run([PIPELINE, "props", "--experimental-fairness-views", graph, name],
                         stdout=subprocess.PIPE, timeout=120)
    row = json.loads(run.stdout)
    assert row["model"] == name, row
    assert "ok" in row or row.get("rejected"), row
    assert run.returncode == (0 if row.get("ok") is True else 1), row
    return row


def compare(spec: Path, graph: Path, name: str, holds: bool) -> None:
    run = subprocess.run([BIN / "spock", "check", "--workers", "1", "--model", name,
                          "--json", "--ignore-expect", "--no-cache", spec], stdout=subprocess.PIPE, timeout=60)
    rust = json.loads(run.stdout)
    assert run.returncode == (0 if holds else 13), (run.returncode, rust)
    assert rust["outcome"]["kind"] == ("ok" if holds else "property"), rust
    row = props(graph, name)
    assert row.get("ok") is holds and "why" not in row, row
    prop, = row["properties"]
    assert prop["verdict"] == ("holds" if holds else "not shown"), row


def export(graph: Path, spec: Path) -> None:
    graph.write_bytes(subprocess.check_output([EXPORT, spec]))
    assert "error" not in json.loads(graph.read_bytes()), spec


def has_changes(node: object) -> bool:
    """Find named arguments, excluding the unrelated within(k) AST field."""
    if isinstance(node, list):
        return any(map(has_changes, node))
    if isinstance(node, dict):
        name = node.get("name")
        if "value" in node and isinstance(name, dict) and name.get("text") == "changes":
            return True
        return any(map(has_changes, node.values()))
    return False


def check_predicates(graph: Path) -> None:
    # Both states have n = 0. An undefined trigger used to erase every seed.
    reason = "temporal predicate evaluation failed"
    row = props(graph, "bad_trigger")
    assert row["states"] == 2 and not row["ok"], row
    assert row["properties"] == [
        {"property": "missing_trigger", "verdict": "not shown", "why": reason}
    ], row
    row = props(graph, "defined_trigger")
    assert not row["ok"] and row["properties"] == [
        {"property": "triggered", "verdict": "not shown"}
    ], row
    row = props(graph, "defined_success")
    assert row["ok"] and row["properties"] == [
        {"property": "satisfied", "verdict": "holds"}
    ], row

    # The ordinary command shares the guard. A false trigger cannot mask
    # a failing consequent, and a separate defined property can still hold.
    run = subprocess.run([PIPELINE, "props", graph, "partial_predicates"],
                         stdout=subprocess.PIPE, timeout=60)
    row = json.loads(run.stdout)
    assert run.returncode == 1 and not row["ok"], row
    assert row["properties"] == [{"property": "satisfied", "verdict": "holds"}] + [
        {"property": name, "verdict": "not shown", "why": reason}
        for name in ("missing_trigger", "missing_target", "bad_edges")
    ], row
    print("checked undefined trigger, consequent and step, defined trigger and satisfied sibling")


def controls(graph: Path) -> None:
    export(graph, SPEC)
    assert has_changes(json.loads(graph.read_bytes())["files"])
    for strength in ("", "_sf"):
        for name in ("identity", "projected", "disabled"):
            compare(SPEC, graph, name + strength, name == "projected")
    for name in ("weak", "strong"):
        # The implication is outside Temp.shape. Its cycle is checked by obligations_test.
        row = props(graph, name)
        assert row["properties"][0]["verdict"] == "not a checked shape", row
    for name in ("bound_rules", "closing", "projected_model"):
        assert props(graph, name).get("ok"), name
    for name, reason in (("unsupported", "fairness[1]"), ("pruned", "constraints"),
                         ("fault_view", "fairness evaluation failed")):
        row = props(graph, name)
        assert reason in row.get("rejected", ""), row

    extra = Path("ci/fairness_views.spock")
    export(graph, extra)
    check_predicates(graph)
    compare(extra, graph, "sometimes_weak", False)
    compare(extra, graph, "sometimes_strong", True)
    assert props(graph, "constant")["ok"]
    row = props(graph, "outside_next")
    assert not row["ok"] and row["why"] == "machine closure not shown", row
    for name in ("bad_source", "bad_branch"):
        row = props(graph, name)
        assert "fairness evaluation failed" in row.get("rejected", ""), row
    print("8 projected / identity property comparisons with Spock, binder and evaluation controls")

    for file, names in (("formal/Pipeline/scripts/temporal.spock", ["ignored", "fairness_only"]),
                        ("formal/Pipeline/scripts/ledger-partial.spock", ["safety_only"]),
                        ("ci/walk_specs/views.spock", ["round", "skips"])):
        export(graph, Path(file))
        for name in names:
            row = props(graph, name)
            assert row.get("ok"), row
            if name == "ignored":
                assert row["properties"][0]["verdict"] == "holds", row
            else:
                assert not row["properties"], row


def corpus(graph: Path) -> None:
    # Inspect the complete parser graph, including imported specs and named
    # conditions. Over-select every model in a matching graph to cover inheritance.
    root = Path("spock")
    entries = sorted(str(p.relative_to(root)) for d in ("specs", "examples")
                     for p in (root / d).rglob("*.spock"))
    lines = (Path(sys.argv[1]).read_bytes() if len(sys.argv) == 2 else
             subprocess.check_output([EXPORT.resolve(), *entries], cwd=root)).splitlines()
    assert entries and len(lines) == len(entries)
    models = checked = 0
    by_entry = {json.loads(line)["entry"]: line for line in lines}
    assert sorted(by_entry) == entries
    for entry, line in by_entry.items():
        data = json.loads(line)
        assert "error" not in data, data
        models += len(data["models"])
        if not has_changes(data["files"]):
            continue
        graph.write_bytes(line)
        for name in data["models"]:
            row = props(graph, name)
            print(entry, name, row)
            assert "rejected" not in row, row
            checked += 1
    print(f"changes census: {len(entries)} graphs, {models} models, {checked} selected and checked")


def main() -> None:
    if not __debug__:
        raise SystemExit("run with Python assertions enabled")
    with tempfile.TemporaryDirectory() as tmp:
        graph = Path(tmp) / "graph.json"
        controls(graph)
        corpus(graph)


if __name__ == "__main__":
    main()
