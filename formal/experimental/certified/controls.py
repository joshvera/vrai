"""Exercise the opt-in CLI and isolate semantic failures with matching test receipts."""

from __future__ import annotations

from copy import deepcopy
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
SPOCK = HERE.parents[2] / "spock"
sys.path.insert(0, str(SPOCK / "crates/spock/src"))
import certified_run as run


def cli(directory: Path, file: Path, model: str, status: int) -> dict:
    result = subprocess.run([directory / "spock", "check", "--experimental-certified-run",
                             file, "--model", model], capture_output=True, timeout=660)
    sys.stderr.buffer.write(result.stderr)
    output = run.parse(result.stdout)
    run.require(result.returncode == status and output["certification"] == "certified"
                and output["exit"] == status and output["tools"] == run.tools(directory)
                and output["tier"] == "compiled Lean", f"{file} {model}: {output}")
    report = output["report"]
    run.require(report["model"] == model and report["outcome"]["kind"]
                == ("ok" if status == 0 else "invariant"), "wrong public verdict")
    print(f"certified {file.name} {model} exit {status} {report['outcome']} "
          f"distinct {report['distinct']} receipt {output['evidence']}")
    return report


def capture(directory: Path, source: Path, name: str, model: str = "demo") -> run.Evidence:
    with TemporaryDirectory() as tmp:
        snapshot = Path(tmp).resolve()
        q = run.freeze(directory, source, snapshot, name, model)
        child = subprocess.run([directory / "spock", *q.argv], cwd=snapshot, env=q.env,
                               capture_output=True, timeout=30)
        return run.observe(q, child, run.parse(child.stdout))


def stale(directory: Path, source: Path) -> None:
    with TemporaryDirectory() as tmp:
        snapshot = Path(tmp).resolve()
        q = run.freeze(directory, source, snapshot, "capture.spock", "demo")
        argv = [a for a in q.argv if a != "--no-cache"] + ["--cache-dir", "cache"]
        for hit in (False, True):
            child = subprocess.run([directory / "spock", *argv], cwd=snapshot, env=q.env,
                                   check=True, capture_output=True, timeout=30)
            result, = run.records(child.stderr)["result"]
            run.require(result["cached"] is hit and result["report"]["outcome"] == "Ok",
                        "expected a miss followed by a real cache hit")
        try:
            run.observe(q, child, run.parse(child.stdout))
        except ValueError as exc:
            run.require(str(exc) == "stale cache", str(exc))
            print("rejected real stale cache")
            return
        raise ValueError("accepted a cached answer")


def row(n: int) -> dict:
    return {"Struct": [1, [{"Int": n}]]}


def controls(directory: Path, root: Path) -> None:
    def expect(label: str, evidence: run.Evidence, reason: str = "") -> None:
        result = run.check(directory, evidence)
        wanted = f"uncertified: {reason}" if reason else "certified"
        run.require(result == wanted, f"{label}: expected {wanted}, got {result}")
        print(f"{label}: {result}")

    def test(label: str, packet: dict, why: str = "") -> None:
        expect(label, run.Evidence(packet, run.digest(packet)), why)

    passing = capture(directory, root, "capture.spock")
    failing = capture(directory, root, "fail.spock")
    expect("original cover", passing)
    expect("original replay", failing)
    p, f = passing.packet, failing.packet
    run.require(p["cover"] == [row(0), row(1)] and f["rows"] == [row(0), row(2)],
                "unexpected scalar states")
    expect("substituted packet", run.Evidence(f, passing.receipt),
           "invocation, receipt or report mismatch")
    test("missing successor", dict(p, cover=[row(0)], distinct=1), "cover not closed")
    test("unreachable bad row", dict(p, cover=p["cover"] + [row(2)], distinct=3),
         'cover row {"Struct":[1,[{"Int":2}]]} violates S::safe')
    test("unchecked search", dict(p, unchecked=["S::safe"]), "unchecked obligation")
    test("wrong exit", dict(f, exit=0), "invocation, receipt or report mismatch")
    test("missing origin", dict(f, origin=None), "missing witness origin")
    test("other run", dict(f, origin=p["observed"]), "witness origin mismatch")
    dropped = deepcopy(p)
    dropped["program"]["model"]["invariants"] = []
    test("dropped property", dropped, "request mismatch invariants: [S::safe] vs []")

    guarded = capture(directory, root, "guard.spock")
    expect("original guard", guarded)
    altered = deepcopy(guarded.packet)
    body = altered["program"]["actions"][1]["body"]["If"]
    bound = body["cond"]["kind"]["Binary"][2]["kind"]
    run.require(bound == {"Int": 2}, "guard moved")
    bound["Int"] = 0
    test("altered reachable guard", altered, "lowering mismatch")

    def attach(target: dict, foreign: dict) -> dict:
        return dict(target, origin=foreign["origin"], name=foreign["name"],
                    rows=foreign["rows"], publicRows=foreign["publicRows"])

    other = capture(directory, root, "other.spock", "other")
    expect("other path", other)
    run.require(other.packet["rows"] == [row(0), row(3)], "expected different path")
    test("wrong model", attach(f, other.packet), "witness model mismatch")
    illegal = [row(0), row(3)]
    test("relabelled illegal edge", dict(f, rows=illegal, publicRows=illegal), "illegal trace")

    a = capture(directory, root, "twins.spock", "demo").packet
    b = capture(directory, root, "twins.spock", "twin").packet
    run.require(a["rows"] == b["rows"] == f["rows"] and a["name"] == b["name"] == "S::safe"
                and a["origin"]["graph"] == b["origin"]["graph"], "paths or graphs differ")
    for target, foreign in [(a, b), (b, a)]:
        model = target["requested"]["model"]
        test(f"{model} original", target)
        crossed = attach(target, foreign)
        # Replay the exact same rows using the target origin, then keep the foreign origin.
        test(f"{model} legal shared path", dict(crossed, origin=target["origin"]))
        test(f"{model} foreign shared path", crossed, "witness model mismatch")
    test("different requested predicate", dict(a, name="S::allowed", publicName="S::allowed"),
         "reported invariant did not fail or trace evaluation failed")
    ignored = capture(directory, root, "ignored.spock")
    expect("ignored setting", ignored, "ignored request [expect]")
    stale(directory, root)


def fixtures(root: Path) -> None:
    scalar = (HERE / "../scalar/capture.spock").read_text()
    fail = scalar.replace("let x = 1;", "let x = 2;")
    twin = fail.replace("[S::safe]", "[S::safe, S::allowed]")
    (root / "capture.spock").write_text(scalar)
    (root / "fail.spock").write_text(fail)
    (root / "twins.spock").write_text(twin + "\nmodel twin" + twin.split("model demo")[1])
    (root / "other.spock").write_text(fail.replace("demo", "other").replace("let x = 2;", "let x = 3;"))
    (root / "guard.spock").write_text(scalar.replace("let x   =", "require self.n < 2; let x   ="))
    (root / "ignored.spock").write_text(scalar.replace("deadlock =", "expect = ok; deadlock ="))


def main(directory: Path) -> None:
    with TemporaryDirectory() as tmp:
        root = Path(tmp).resolve()
        fixtures(root)
        ok = cli(directory, root / "capture.spock", "demo", 0)
        bad = cli(directory, root / "fail.spock", "demo", 12)
        run.require(ok["distinct"] == 2 and bad["outcome"]["name"] == "S::safe"
                    and [x["state"] for x in bad["trace"]] == [{"n": 0}, {"n": 2}], "scalar path")
        controls(directory, root)
    for file, model, status in [("asynch_interface", "three_data", 0), ("channel", "three_data", 0),
                                ("lost_update", "one_proc", 0), ("die_hard", "die_hard", 12)]:
        cli(directory, SPOCK / "specs" / f"{file}.spock", model, status)


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
