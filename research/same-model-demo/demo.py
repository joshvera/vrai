"""One experimental begin/rollback slice through the typed pipeline and F0022."""
import argparse
import hashlib
import json
import subprocess
from pathlib import Path

HERE = Path(__file__).resolve().parent
ENTRY = "tests/drive/kvs.spock"  # Relative to each run, as in drive_kvs.rs.
IR = "tests_drive_kvs__small.json"
PROPERTY = "State::one_tx_only"
SOURCE = "5f884e5ab7bcba90929dc9da5098cb4203f5f7c2a21385fb9904ed36fc05ba18"


def require(ok: bool, message: str) -> None:
    if not ok:
        raise ValueError(message)


def digest(path: Path) -> str:
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def run(folder: Path, label: str, tool: Path, *args: str, status: int = 0) -> str:
    command = [str(tool), *args]
    (folder / f"{label}.argv").write_text(json.dumps(command))
    output = folder / label
    with output.open("wb") as out, (folder / f"{label}.err").open("wb") as err:
        result = subprocess.run(command, cwd=folder, stdout=out, stderr=err, timeout=20)
    (folder / f"{label}.exit").write_text(f"{result.returncode}\n")
    require(result.returncode == status, f"{output}: exit {result.returncode}, expected {status}")
    return output.read_text()


def check(folder: Path, source: bytes, tools: argparse.Namespace, expected: str) -> None:
    spec = folder / ENTRY
    spec.parent.mkdir(parents=True)
    spec.write_bytes(source)
    graph = json.loads(run(folder, "graph.json", tools.ast_dump, "--inventory", ENTRY))
    request = dict(model="small", invariant=[], step_property=[PROPERTY],
                   temporal=[], refinement=[], fairness=0)
    require(graph["entry"] == ENTRY and [f["path"] for f in graph["files"]] == [ENTRY]
            and graph["models"] == ["small"] and graph["inventory"] == [request]
            and graph["lowered"] == {"small": None}, "unexpected source or requests")

    run(folder, "export", tools.ir_dump, ".", ENTRY)
    ir = json.loads((folder / IR).read_bytes())
    model = ir["model"]
    require(model["name"] == "small" and model["deadlock"] is True
            and [ir["fns"][i]["name"] for i in model["step_properties"]] == [PROPERTY]
            and [ir["actions"][model[k]]["name"] for k in ("init", "next")]
            == ["State::init", "State::next"], "wrong IR request")

    def pipeline(cmd: str, *args: str) -> dict:
        return json.loads(run(folder, cmd, tools.pipeline, cmd, "graph.json", *args))

    inventory, translation, totals = map(json.loads, run(
        folder, "trcensus", tools.pipeline, "trcensus", "graph.json"
    ).splitlines())
    [selected] = inventory["requests"]
    [claim] = selected["claims"]
    require(inventory["entry"] == claim["file"] == translation["spec"] == ENTRY
            and selected["model"] == translation["model"] == "small"
            and claim["kind"] == "step_property" and claim["name"] == PROPERTY
            and translation["ok"] is True and translation["unsupported"] == []
            and translation["ignored"] == [] and totals["accepted"] == totals["models"] == 1,
            "wrong translated request")
    census = pipeline("census")
    require(census["model"] == "small" and census["ok"] is True
            and census["typed"]["ok"] is True and census["ignored"] == [], "translation")
    lower = pipeline("lowercheck", ENTRY, "small", IR)
    require(lower["ok"] is True and lower["proved"]["checked"] is True, "lowering")
    diff = pipeline("diff", "small", IR, "16", "0", "0")
    require(diff["states"] == 8 and diff["truncated"] is False
            and diff["predicates"] == ["one_tx_only"] and diff["skipped"] == []
            and diff["inconclusive"] == diff["mismatched"] == 0 and diff["agree"] > 0,
            "typed/IR comparison")
    verdict = pipeline("verdict", "small")
    require(verdict["model"] == "small" and verdict["ignored"] == []
            and verdict["verdict"] == expected, f"unexpected verdict {verdict}")
    if expected == "safe":
        require((verdict["distinct"], verdict["generated"], verdict["depth"]) == (8, 25, 4),
                "incomplete search")
    require(spec.read_bytes() == source, "changed input")
    print(folder.name, digest(spec), PROPERTY, verdict, flush=True)


def drive(folder: Path, binary: Path) -> None:
    def test(label: str, name: str) -> str:
        log = run(folder, label, binary, "--exact", "bounded::" + name,
                  "--nocapture", "--test-threads=1")
        require("test result: ok. 1 passed; 0 failed; 0 ignored" in log, "missing test")
        return (folder / f"{label}.err").read_text()

    require(digest(folder / ENTRY) == SOURCE, "wrong drive input")
    healthy = test("healthy", "all_open_sets_and_inputs_from_reset")
    require("Healthy: 48 distinct pairs, 24 took, 24 refused" in healthy, "missing coverage")
    fault = "Store(RollbackKeepsOpen) [OpenTx { t: T1 }, RollbackTx { t: T1 }]: (2, WrongState)"

    def replay(label: str) -> str:
        lines = test(label, "rejects_faults_at_the_first_bad_call").splitlines()
        require(lines.count(fault) == 1, "missing rollback divergence")
        mismatch = lines[lines.index(fault) - 1]
        expected, sep, observed = mismatch.partition(", observed ")
        require(expected.startswith('State::rollback_tx["t1"]: expected ') and bool(sep)
                and "tx: {}" in expected and "tx: {T1}" in observed, "unexpected rollback state")
        return mismatch

    require(replay("fault") == replay("replay"), "different reset replay")
    require(digest(folder / ENTRY) == SOURCE, "changed drive input")
    print("48 pairs (24 took, 24 refused), caught and replayed", fault)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--experimental", action="store_true", required=True)
    for name in ("out", "ast_dump", "ir_dump", "pipeline", "drive_kvs"):
        parser.add_argument(name, type=lambda s: Path(s).resolve())
    args = parser.parse_args()
    args.out.mkdir()
    pins = {name: [str(path), digest(path)] for name, path in vars(args).items()
            if name not in ("out", "experimental")}
    (args.out / "tools.json").write_text(json.dumps(pins, indent=2))
    spec = HERE / "kvs.spock"
    source = spec.read_bytes()
    rollback = b"tx: self.tx - {t},"
    require(hashlib.sha256(source).hexdigest() == SOURCE and source.count(rollback) == 1,
            "wrong demo source")
    check(args.out / "kvs", source, args, "safe")
    drive(args.out / "kvs", args.drive_kvs)
    check(args.out / "clear-all", source.replace(rollback, b"tx: {},"), args, "unsafe")
    # Step properties exempt equal states. The named transition still matters to the adapter.
    stutter = args.out / "stutter"
    check(stutter, source.replace(rollback, b"tx: self.tx,"), args, "safe")
    run(stutter, "healthy", args.drive_kvs, "--exact", "bounded::all_open_sets_and_inputs_from_reset",
        "--nocapture", "--test-threads=1", status=101)
    require("outcome: Diverges { at: 2," in (stutter / "healthy.err").read_text(),
            "healthy Store must disagree with the stuttering model on rollback")
    print("Healthy Store rejected against stuttering rollback at event 2")


if __name__ == "__main__":
    main()
