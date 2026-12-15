"""Experimental source-only parent replay. No candidate, upload or verification receipt."""
import json
import os
from pathlib import Path
import secrets
import stat
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
import gate
from gate import checked, digest, require
import hosted
import inventory
import observer_status
from limits import check_replay_limits, replay_dispatch
import runner

TEMPLATE = gate.AUDITOR.with_name("Inventory.lean.in")
SHAPES = {
    "exact": "Build log has the exact 63 required roots.",
    "pair": "Parent inventory refused. Expected 63, observed 65 in the build log "
            "(all required roots plus the predicted equation pair).",
    "other": "Parent inventory refused. Build log has a different set of missing or extra roots.",
}

# Persist the boundary before crossing it. Even a killed observer cannot erase
# the parser's independent decision. Never expose paths, stderr or exceptions.
STEPS = {
    "module": "parent module validation",
    "compiler": "Lake compiler check",
    "prepare": "observer preparation",
    "invoke": "observer invocation",
    "exit": "observer command failure",
    "output": "observer output policy",
    "snapshot": "snapshot storage check",
    "integrity": "input integrity recheck",
    "subject": "parent checkout recheck",
    "compare": "snapshot validation and inventory comparison",
    "finding": "private finding storage",
    "limits": "service limits recheck",
    "result": "final result recording",
}


def progress(work, step):
    require(step in STEPS, "unknown replay step")
    pending = work/"progress.next"
    hosted.save(pending, step)
    pending.replace(work/"progress.json")


def shape(raw):
    try:
        gate.reports(raw, 0, "parent")
    except gate.ParentInventoryError as error:
        return "pair" if not error.missing and error.extra == inventory.PAIR else "other"
    return "exact"


def snapshot(directory, original):
    path = directory/"observer.jsonl"
    require(directory.resolve(strict=True) == directory and
            os.path.samestat(original, directory.lstat()) and list(directory.iterdir()) == [path],
            "observer storage changed")
    with os.fdopen(os.open(path, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK), "rb") as f:
        info = os.fstat(f.fileno())
        require(stat.S_ISREG(info.st_mode) and stat.S_IMODE(info.st_mode) == 0o600
                and info.st_uid == os.getuid() and info.st_nlink == 1, "observer ownership")
        data = f.read(inventory.SNAPSHOT_BYTES + 1)
        require(len(data) == info.st_size <= inventory.SNAPSHOT_BYTES and os.path.samestat(info, path.lstat()),
                "observer changed")
    return data


def replay(work, selected):
    parent = work/"parent"
    project = parent/hosted.PROJECT
    mode = selected["VEIL_MODE"]
    commands = hosted.lake_commands(mode)
    hosted.verify(parent, gate.PARENT, fresh=True)
    gate.check_audit()
    checked(hosted.MATRIX, hosted.MATRIX_SHA)
    version = subprocess.check_output(["lean", "--version"], cwd=project)
    require(gate.compiler(version.decode()) == inventory.REVISION, "compiler")
    tool = work/"tool"/"bin"
    binaries = {n: runner.sha(tool/n) for n in ("lean", "lake")}
    private = work/"diagnostic"
    private.mkdir(mode=0o700)
    log = private/"build.log"
    with log.open("xb") as out:
        build = subprocess.run(commands["parent"], cwd=project, stdout=out,
                               stderr=subprocess.STDOUT, check=True)
    argv = list(build.args)
    if argv != ["lake", "--no-cache", "build"]:
        return "argv"
    raw = log.read_bytes()
    build_sha = digest(raw)
    checked(hosted.MATRIX, hosted.MATRIX_SHA)
    matrix = subprocess.check_output(["bash", "-eo", "pipefail", str(hosted.MATRIX)], cwd=private)
    checked(log, build_sha)
    checked(hosted.MATRIX, hosted.MATRIX_SHA)
    # Preserve the original parser observation even if the independent import fails.
    hosted.save(work/"shape.json", shape(raw))
    del raw
    progress(work, "module")
    module = project/".lake/build/lib/lean/InteropVeil.olean"
    require(module.resolve(strict=True) == module and module.stat().st_size > 0, "module")
    module_sha = runner.sha(module)
    progress(work, "compiler")
    active = subprocess.check_output(commands["parent-lake-lean"], cwd=project)
    require(active == version, "Lake compiler drift")
    progress(work, "prepare")
    template = TEMPLATE.read_text()
    require(template.count("[ROOTS]") == 1, "observer template")
    source = private/"Inventory.lean"
    with source.open("x") as out:
        out.write(template.replace("[ROOTS]", "[" + ", ".join("`"+n for n in gate.OLD) + "]"))
    # One Lean worker inside the smaller 5 GiB replay service. Allow import
    # headroom above the previous 1536 MiB allocation limit.
    observe = [*commands["parent-lake-lean"][:-1], "-j1", "-M3072", "-DElab.async=false", str(source)]
    inputs = dict(case="parent", run=selected, nonce=secrets.token_hex(32), mode=mode, argv=argv,
                  tree=gate.PARENT, source=gate.SOURCE[gate.PARENT], lock=gate.LOCK,
                  release=runner.RELEASE, binaries=binaries, version=digest(version),
                  lakeVersion=digest(active), compiler=inventory.REVISION,
                  seals=runner.sha(gate.HERE/"inputs.sha256"), build=build_sha,
                  matrix=hosted.MATRIX_SHA, matrixInput=build_sha, matrixOutput=digest(matrix),
                  module=module_sha, observer=runner.sha(source), observerArgv=observe)
    input_sha = hosted.save(private/"inputs.json", inputs)
    directory = Path(tempfile.mkdtemp(dir=private))
    original = directory.lstat()
    require(directory.resolve(strict=True) == directory and original.st_uid == os.getuid()
            and stat.S_IMODE(original.st_mode) == 0o700, "observer directory")
    env = dict(os.environ, VEIL_PRIVATE_DIR=str(directory),
               VEIL_INPUT_SHA256=gate.inventory_digest(inputs))
    progress(work, "invoke")
    # Avoid retaining an unbounded diagnostic pipe alongside the imported environment.
    with tempfile.TemporaryFile(dir=private) as capture:
        observer = subprocess.run(observe, cwd=project, env=env, stdout=capture,
                                  stderr=subprocess.STDOUT)
        capture.seek(0)
        output = capture.read(observer_status.OUTPUT_BYTES + 1)
    if observer.returncode:
        progress(work, "exit")
    observer_status.record(work, observer.returncode, output)
    observer.check_returncode()
    progress(work, "output")
    require(len(output) <= observer_status.OUTPUT_BYTES, "oversize observer output")
    if output:
        gate.clean_output(output, observer.returncode)
    del output
    progress(work, "snapshot")
    evidence = snapshot(directory, original)
    progress(work, "integrity")
    checked(private/"inputs.json", input_sha)
    checked(gate.HERE/"inputs.sha256", inputs["seals"])
    raw = checked(log, build_sha)
    checked(source, inputs["observer"])
    require(runner.sha(module) == module_sha and binaries == {n: runner.sha(tool/n) for n in binaries},
            "observer input drift")
    progress(work, "subject")
    hosted.verify(parent, gate.PARENT)
    progress(work, "compare")
    code = inventory.compare(raw, evidence, inputs)
    progress(work, "finding")
    hosted.save(private/"finding.json", dict(inputs=gate.inventory_digest(inputs),
                snapshot=digest(evidence), observation=code))
    return code


def main():
    os.umask(0o077)
    selected = check_replay_limits()
    work = Path.cwd()
    revision = runner.provision(work, selected, (("parent", gate.PARENT),))
    require(revision == inventory.REVISION, "release mismatch")
    # Use the same plain build output policy as hosted.execute.
    os.environ.update(NO_COLOR="1", TERM="dumb")
    code = replay(work, selected)
    progress(work, "limits")
    check_replay_limits()
    return conclude(work, code)


def conclude(work, code):
    progress(work, "result")
    hosted.save(work/"observation.json", code)
    return 0 if code == "exact" else 1


def read_code(path, allowed):
    try:
        require(path.resolve(strict=True) == path and path.is_file(), "not a regular result")
        with path.open("rb") as f:
            raw = f.read(65)
        require(len(raw) <= 64, "oversize result")
        value = json.loads(raw)
        if type(value) is str and value in allowed:
            return value
    except (OSError, ValueError, RuntimeError):
        pass
    return "invalid"


def explain(observer_only=False):
    selected = replay_dispatch(os.environ)
    work = Path(os.environ["RUNNER_TEMP"])/("veil-v2-" + selected["GITHUB_RUN_ID"]
                                           + "-" + selected["GITHUB_RUN_ATTEMPT"])
    result = read_code(work/"shape.json", SHAPES)
    code = read_code(work/"observation.json", inventory.MESSAGES)
    stage = read_code(work/"progress.json", STEPS)
    outcome = os.environ["REPLAY_OUTCOME"]
    success = result == code == "exact" and outcome == "success" and stage == "result"
    consistent = {
        "exact": {"disagreement"}, "pair": {"pair", "disagreement"},
        "other": {"absent", "non-theorem", "mixed", "extra", "substitution", "disagreement"},
        "invalid": {"argv"},
    }
    refusal = code in consistent[result] and outcome == "failure" and stage == "result"
    if observer_only:
        decision = code if success or refusal else "invalid"
        return observer_status.report(work, stage, decision, outcome, read_code)
    if result in SHAPES:
        print(("" if result == "exact" else "::error::") + SHAPES[result])
    if success:
        print(inventory.MESSAGES["exact"])
        return 0
    if refusal:
        print("::error::" + inventory.MESSAGES[code])
    elif result in SHAPES:
        detail = ("Last recorded step was " + STEPS[stage] + "." if stage in STEPS
                  else "No valid progress marker was recorded.")
        print("::error::Follow-up has no valid independent result. " + detail)
    else:
        print("::error::No valid parent build inventory result was recorded.")
    return 1


if __name__ == "__main__":
    if sys.argv[1:] == ["--observer-status"]:
        try:
            sys.exit(explain(observer_only=True))
        except Exception:
            print("exit=unavailable class=invalid")
            sys.exit(1)
    if sys.argv[1:] == ["--explain"]:
        sys.exit(explain())
    require(len(sys.argv) == 1, "unexpected replay arguments")
    sys.exit(main())
