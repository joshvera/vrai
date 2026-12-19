"""End-to-end proof_only tests for a trusted experimental installation."""

import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

from finite_cases import SPECS, variants


def check(cli: Path, source: Path, model: str, exit_code: int, *options: str,
          strategy: str = "auto") -> dict:
    flag = "--experimental-certify" + ("" if strategy == "auto" else "=" + strategy)
    proc = subprocess.run([cli, "check", source, "--model", model, flag, *options],
                          capture_output=True)
    result = json.loads(proc.stdout)
    if proc.returncode != exit_code or result["exit"] != exit_code:
        raise RuntimeError(f"{source}/{model}: {proc.returncode}: {result.get('error')}")
    assert result["policy"] == "proof_only"
    if exit_code == 150:
        assert result["verdict"] == "evidence_failure" and result.get("evidence") is None
    else:
        report = result["evidence"]
        assert report["engine"] == "not_run" and report["policy"] == "proof_only"
        if exit_code in (0, 1):
            assert report["verifier"] == "stock_lean_kernel"
            assert report["receipt"] and result["verification"]
    print(source.name, model, result["strategy"], result["verdict"], result["wall_ms"], flush=True)
    return result


def finite_cases(cli: Path, out: Path) -> None:
    source = SPECS / "lost_update.spock"
    safe = check(cli, source, "one_proc", 0)
    assert safe["evidence"]["method"] == "finite_closure"
    assert len(safe["artifact"]["evidence"]["closure"]["states"]) == 3
    fail = check(cli, source, "two_procs", 1)
    assert fail["evidence"]["claims"][0]["status"] == "refuted"
    trace = fail["artifact"]["evidence"]["failure"]["trace"]
    assert len(trace) == 5
    witness = out / "trace.json"
    witness.write_text(json.dumps(fail["artifact"]))
    replay = check(cli, source, "two_procs", 1, "--witness", str(witness))
    assert replay["strategy"] == "replay"
    assert replay["evidence"]["conclusion"] == fail["evidence"]["conclusion"]
    assert replay["invocation"] != fail["invocation"]
    check(cli, source, "one_proc", 150, "--witness", str(witness))
    del trace[1]
    witness.write_text(json.dumps(fail["artifact"]))
    check(cli, source, "two_procs", 150, "--witness", str(witness))
    witness.write_text(json.dumps(safe["artifact"]))
    check(cli, source, "one_proc", 150, "--witness", str(witness))
    limited = check(cli, source, "one_proc", 15, "--max-distinct", "1")
    assert limited["evidence"]["conclusion"]["status"] == "inconclusive"
    refusal = check(cli, SPECS / "fifo.spock", "three_messages", 15)
    assert refusal["evidence"]["conclusion"]["status"] == "unsupported"
    variants(out)
    for name, model, why in [
        ("bounds", "three_data", "generated"),
        ("blocked", "one_proc", "deadlock"),
        ("overflow", "one_proc", "stepFault"),
        ("mixed", "one_proc", {"predicateFault": {"slot": 1}}),
    ]:
        result = check(cli, out / f"{name}.spock", model, 1)
        report = result["evidence"]
        assert report["conclusion"]["failure"] == why
        assert not any(row["status"] == "refuted" for row in report["claims"])


if __name__ == "__main__":
    with TemporaryDirectory(dir="/private/tmp") as root:
        finite_cases(Path(sys.argv[1]).resolve(), Path(root))
