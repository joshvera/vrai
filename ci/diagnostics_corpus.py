"""Compare experimental diagnostics against the ordinary CLI on the F0023 inventory."""
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

from d3_gap import BOUNDED
from determinism import normal

ROOT = Path(__file__).resolve().parents[1] / "spock"
SCHEMA = "vrai.diagnostics-publication/1"
# The first hosted comparison (50486840297) timed out on both DST models and
# ewd998 four/five/six. The channel trace and graph_7 exhausted memory.
# Use only their existing D3 thresholds. Verify the stop, never count it as OK.
LIMITS = {(f"specs/{stem}.spock", model): bound for stem, model, bound in BOUNDED
          if stem in {"dst/spock_cache_dst", "dst/spock_check_dst", "ewd998",
                      "ewd998_chan", "mc_reachability"}}


def require(ok: bool, message: str) -> None:
    if not ok:
        raise ValueError(message)


def inventory() -> list[tuple[str, str]]:
    lines = Path(__file__).with_name("props_expected.txt").read_text().splitlines()
    models = [line.split(" | ", 1)[0].split() for line in lines if " | model | " in line]
    rows = [(spec, model) for spec, model in models]
    require(len(rows) == len(set(rows)) == 294, "expected 294 unique model identities")
    require(len(LIMITS) == 7 and LIMITS.keys() <= set(rows), "unexpected bounded cohort")
    return rows


def check(binary: Path, spec: str, model: str, *extra: str) -> subprocess.CompletedProcess:
    cmd = [binary, "check", "--workers", "1", "--no-cache", "--json", "--model", model, spec, *extra]
    if (spec, model) in LIMITS:
        cmd.extend(["--max-distinct", str(LIMITS[spec, model])])
    run = subprocess.run(cmd, cwd=ROOT, capture_output=True, timeout=300)
    require(run.returncode >= 0, f"terminated by signal {-run.returncode}")
    report = json.loads(run.stdout)
    require((report["version"], report["spec"], report["model"]) == (1, spec, model),
            "wrong report identity")
    return run


def consume(run: subprocess.CompletedProcess, path: Path, raw_exit: int) -> tuple[str, str, int]:
    # Read only this child's final receipt. Never use an existing file as a fallback.
    require(run.stderr.endswith(b"\n"), "no complete receipt")
    receipt = json.loads(run.stderr.splitlines()[-1])
    require(receipt["schema"] == SCHEMA and receipt["outcome"] == "published"
            and receipt["path"] == str(path) and receipt["suite_exit"] == run.returncode,
            "publication failed or crossed")
    data = path.read_bytes()
    require(receipt["sha256"] == sha256(data).hexdigest() and (not data or data.endswith(b"\n")),
            "stale or truncated file")
    records = [json.loads(line) for line in data.splitlines()]
    require(receipt["findings"] == len(records), "wrong finding count")
    [item] = receipt["reports"]
    report = json.loads(run.stdout)
    digest = sha256(run.stdout.removesuffix(b"\n")).hexdigest()
    require(item["sha256"] == digest and item["raw_exit"] == raw_exit
            and (item["spec"], item["model"]) == (report["spec"], report["model"]),
            "receipt disagrees with report")
    require(item["status"] in {"success", "execution_failed", "unsupported", "incomplete", "findings"}
            and (item["status"] == "findings") == bool(records), "wrong report status")
    if item["status"] == "success":
        require(raw_exit == 0, "false success")
    if "graph" in item:
        root = (ROOT / item["spec"]).parent
        files = {name: (root / name).read_bytes() for name in item["files"]}
        require(files and all(sha256(body).hexdigest() == item["files"][name]
                              for name, body in files.items()), "source digest mismatch")
        texts = {name: body.decode() for name, body in files.items()}
        encoded = json.dumps(texts, sort_keys=True, separators=(",", ":")).encode()
        require(sha256(encoded).hexdigest() == item["graph"], "graph digest mismatch")
    else:
        require(item["status"] == "execution_failed", "missing source graph")
    invocation = receipt["invocation"]
    require(isinstance(invocation, str) and len(invocation) == 64, "missing invocation")
    for d in records:
        require(d["version"] == 1 and d["invocation"] == invocation and d["report_index"] == 0
                and d["model"]["name"] == item["model"] and d["source"]["graph"] == item["graph"]
                and d["source"]["files"] == item["files"] and d["evidence"][0]["sha256"] == digest,
                "unbound finding")
        claim = d["claim"]
        span = d["span"] or claim["declaration"]
        body = files[span["file"]]
        require(span["file"] == claim["module"] and 0 <= span["lo"] < span["hi"] <= len(body)
                and body[span["lo"]:span["hi"]].decode() == claim["member"] == span["selected"],
                "finding does not select its declaration")
        if d["code"] == "check.invariant_false":
            final = len(report["trace"]) - 1
            require(final >= 0 and report["outcome"]["kind"] == "invariant"
                    and d["detail"]["state"] == final and d["evidence"][0]["pointer"] == f"/trace/{final}",
                    "finding does not name the recorded final state")
        elif d["code"] == "prove.overflow_bound":
            index = int(d["evidence"][0]["pointer"].removeprefix("/failures/"))
            failure = report["failures"][index]
            require(failure["target"] == "integer overflow" and failure.get("action") == d["detail"]["action"],
                    "finding does not name the recorded obligation")
        else:
            raise ValueError(f"unknown diagnostic {d['code']}")
    return invocation, item["status"], len(records)


def compare(ordinary: Path, enabled: Path, spec: str, model: str, path: Path) -> tuple[str, str, int]:
    reference = check(ordinary, spec, model)
    raw = check(ordinary, spec, model, "--ignore-expect")
    published = check(enabled, spec, model, "--diagnostics-json", str(path))
    require(reference.returncode == published.returncode and normal(reference.stdout) == normal(published.stdout),
            "grade, verdict or report changed")
    invocation, status, count = consume(published, path, raw.returncode)
    report = json.loads(reference.stdout)
    outcome = report["outcome"]
    if (spec, model) in LIMITS:
        limit = LIMITS[spec, model]
        n = report["distinct"]
        require(raw.returncode == 20 and reference.returncode == 150 and status == "execution_failed"
                and n > limit and outcome["kind"] == "error" and outcome["cause"] == "budget"
                and outcome["message"] == f"stopped after {n} distinct states (limit {limit})"
                and json.loads(raw.stdout)["outcome"] == outcome, "unexpected bounded outcome")
        status = "budget_stop"
    elif raw.returncode == 150:
        reasons = {"examples/escrow_ghost.spock": "unsupported ghost fields",
                   "examples/generic_pipeline.spock": "unsupported generic functions",
                   "examples/order_pipeline.spock": "unsupported struct patterns in let bindings"}
        require(status == "execution_failed" and outcome["kind"] == "error"
                and spec in reasons and outcome["message"] == reasons[spec],
                f"unexpected failure {outcome}")
    else:
        require(raw.returncode in {0, 10, 11, 12, 13, 15}, f"unexpected raw exit {raw.returncode}")
    if outcome["kind"] == "invariant":
        require(count == 1, "missing invariant finding")
    if (spec, model) == ("specs/ddmin.spock", "ddmin_unbounded"):
        require(count == 5 and raw.returncode == 12, "missing overflow findings")
    if (spec, model) == ("specs/lost_update.spock", "two_procs"):
        require(count == 1 and raw.returncode == 12, "missing lost-update counterexample")
        # Even a valid JSON record is stale if the file is truncated after publication.
        original = path.read_bytes()
        for damaged in (original[:-1], original + original):
            path.write_bytes(damaged)
            try:
                consume(published, path, raw.returncode)
            except ValueError as error:
                require(str(error) == "stale or truncated file", str(error))
            else:
                raise ValueError("accepted changed diagnostics")
    print(spec, model, reference.returncode, raw.returncode, outcome["kind"], status,
          count, outcome.get("message", ""), flush=True)
    return invocation, status, count


def main(ordinary: Path, enabled: Path) -> None:
    seen = set()
    statuses = Counter()
    findings = 0
    errors = []
    with TemporaryDirectory() as directory:
        for index, (spec, model) in enumerate(inventory()):
            try:
                result = compare(ordinary, enabled, spec, model, Path(directory) / f"{index}.jsonl")
                invocation, status, count = result
                require(invocation not in seen, "reused invocation")
                seen.add(invocation)
                statuses[status] += 1
                findings += count
            except (ValueError, OSError, KeyError, IndexError, subprocess.TimeoutExpired) as error:
                errors.append(f"{spec} {model}: {error}")
    print(f"{len(seen)}/294 compared, {findings} findings, {dict(statuses)}")
    if errors:
        raise SystemExit("\n".join(errors))
    require(statuses["execution_failed"] == 6, "expected six unsupported language examples")
    require(findings and statuses["success"], "no active finding or successful control")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve())
