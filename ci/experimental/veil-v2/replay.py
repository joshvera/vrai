"""Experimental source-only diagnostics. No raw log upload or verification receipt."""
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
# the parser's independent decision. Keep all diagnostic labels fixed.
STEPS = {
    "provision": "pinned checkout and toolchain preparation",
    "parent": "parent observation",
    "candidate": "candidate observation",
    "audit": "candidate four-theorem audit",
    "audit-rows": "candidate audit rows",
    "compared": "comparison recorded",
    "preflight": "subject preflight",
    "build": "subject build",
    "matrix": "subject axiom matrix",
    "parse": "strict build log parsing",
    "module": "subject module validation",
    "compiler": "Lake compiler check",
    "prepare": "observer preparation",
    "invoke": "observer invocation",
    "exit": "observer command failure",
    "output": "observer output policy",
    "snapshot": "snapshot storage check",
    "integrity": "input integrity recheck",
    "subject": "subject checkout recheck",
    "compare": "snapshot validation and inventory comparison",
    "footer": "snapshot completion footer validation",
    "finding": "private finding storage",
    "limits": "service limits recheck",
    "observed": "independent confirmation of the predicted equation pair",
    "result": "final result recording",
}


def progress(work, step):
    require(step in STEPS, "unknown replay step")
    pending = work/"progress.next"
    hosted.save(pending, step)
    pending.replace(work/"progress.json")
    print(f"Veil stage={step}", file=sys.stderr, flush=True)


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


def replay(root, selected, case="parent", previous=None):
    comparing = selected["GITHUB_JOB"] == "compare"
    require(case == "parent" or (comparing and case == "candidate"), "wrong subject")
    tree = gate.PARENT if case == "parent" else gate.HEAD
    subject = root/case
    project = subject/hosted.PROJECT
    work = root
    if comparing:
        progress(root, case)
        work = root/(case + "-check")
        work.mkdir(mode=0o700)
    progress(work, "preflight")
    mode = selected["VEIL_MODE"]
    commands = hosted.lake_commands(mode)
    hosted.verify(subject, tree, fresh=True)
    gate.check_audit()
    checked(hosted.MATRIX, hosted.MATRIX_SHA)
    version = subprocess.check_output(["lean", "--version"], cwd=project)
    require(gate.compiler(version.decode()) == inventory.REVISION, "compiler")
    tool = root/"tool"/"bin"
    binaries = {n: runner.sha(tool/n) for n in ("lean", "lake")}
    private = work/"diagnostic"
    private.mkdir(mode=0o700)
    log = private/"build.log"
    progress(work, "build")
    with log.open("xb") as out:
        build = subprocess.run(commands[case], cwd=project, stdout=out,
                               stderr=subprocess.STDOUT, check=True)
    argv = list(build.args)
    if argv != ["lake", "--no-cache", "build"]:
        require(not comparing, "wrong build argv")
        return "argv"
    raw = log.read_bytes()
    build_sha = digest(raw)
    progress(work, "matrix")
    checked(hosted.MATRIX, hosted.MATRIX_SHA)
    matrix = subprocess.check_output(["bash", "-eo", "pipefail", str(hosted.MATRIX)], cwd=private)
    checked(log, build_sha)
    checked(hosted.MATRIX, hosted.MATRIX_SHA)
    # Preserve the original parser observation even if the independent import fails.
    progress(work, "parse")
    if comparing:
        rows = gate.source_only_rows(raw, build.returncode, case, previous, mode=mode, argv=argv)
        fingerprint = gate.inventory_digest(rows)
    else:
        hosted.save(work/"shape.json", shape(raw))
    del raw
    progress(work, "module")
    module = project/".lake/build/lib/lean/InteropVeil.olean"
    require(module.resolve(strict=True) == module and module.stat().st_size > 0, "module")
    module_sha = runner.sha(module)
    progress(work, "compiler")
    active = subprocess.check_output(commands[case + "-lake-lean"], cwd=project)
    require(active == version, "Lake compiler drift")
    progress(work, "prepare")
    template = TEMPLATE.read_text()
    require(template.count("[ROOTS]") == template.count("[CASE]") == 1, "observer template")
    template = template.replace("[CASE]", case)
    roots = gate.OLD
    if comparing:
        roots = gate.source_only_roots(case)
        template += TEMPLATE.with_name("Equations.lean.in").read_text()
    source = private/"Inventory.lean"
    with source.open("x") as out:
        out.write(template.replace("[ROOTS]", "[" + ", ".join("`"+n for n in roots) + "]"))
    # One Lean worker inside the smaller 5 GiB replay service. Allow import
    # headroom above the previous 1536 MiB allocation limit.
    observe = [*commands[case + "-lake-lean"][:-1], "-j1", "-M3072", "-DElab.async=false", str(source)]
    inputs = dict(case=case, run=selected, nonce=secrets.token_hex(32), mode=mode, argv=argv,
                  tree=tree, source=gate.SOURCE[tree], lock=gate.LOCK,
                  release=runner.RELEASE, binaries=binaries, version=digest(version),
                  lakeVersion=digest(active), compiler=inventory.REVISION,
                  seals=runner.sha(gate.HERE/"inputs.sha256"), build=build_sha,
                  matrix=hosted.MATRIX_SHA, matrixInput=build_sha, matrixOutput=digest(matrix),
                  module=module_sha, observer=runner.sha(source), observerArgv=observe)
    if comparing:
        # Use the same bounded import settings for both Lean checks. The
        # protected verifier retains its separate command and budget.
        audit_argv = [*observe[:-1], str(gate.AUDITOR)] if case == "candidate" else None
        inputs.update(baseline=gate.inventory_digest(previous), audit=gate.AUDIT,
                      auditArgv=audit_argv, fingerprint=fingerprint)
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
    if comparing:
        require(output.splitlines().count(b"VEIL-STRICT-EQUATIONS-CHECKED") == 1, "equation check")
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
    hosted.verify(subject, tree)
    progress(work, "compare")
    try:
        if comparing:
            code = inventory.comparison_rows(raw, evidence, inputs, previous)
        else:
            code = inventory.compare(raw, evidence, inputs)
    except inventory.FooterError:
        progress(work, "footer")
        raise
    if comparing and case == "candidate":
        progress(work, "audit")
        gate.check_audit()
        # The exact audit has a closed 67-root interface. Only project after
        # the two additional rows have passed type and dependency checks.
        with tempfile.TemporaryFile(dir=private) as capture:
            result = subprocess.run(audit_argv, cwd=project, stdout=capture,
                                    stderr=subprocess.STDOUT, check=True)
            capture.seek(0)
            audit = capture.read(observer_status.OUTPUT_BYTES + 1)
        progress(work, "audit-rows")
        require(result.args == audit_argv and len(audit) <= observer_status.OUTPUT_BYTES,
                "invalid audit command or output size")
        gate.reports(audit, result.returncode, "audit", {n: code[n] for n in gate.OLD + gate.NEW})
        gate.check_audit()
        require(runner.sha(module) == module_sha and binaries == {n: runner.sha(tool/n) for n in binaries},
                "audit input drift")
        hosted.verify(subject, tree)
        hosted.save(private/"audit.json", dict(argv=audit_argv, output=digest(audit),
                                                inputs=gate.inventory_digest(inputs)))
    progress(work, "finding")
    hosted.save(private/"finding.json", dict(inputs=gate.inventory_digest(inputs),
                snapshot=digest(evidence), observation=code))
    return code


def main():
    os.umask(0o077)
    selected = check_replay_limits()
    work = Path.cwd()
    progress(work, "provision")
    comparing = selected["GITHUB_JOB"] == "compare"
    subjects = (("parent", gate.PARENT),)
    if comparing:
        subjects += (("candidate", gate.HEAD),)
    revision = runner.provision(work, selected, subjects)
    require(revision == inventory.REVISION, "release mismatch")
    # Use the same plain build output policy as hosted.execute.
    os.environ.update(NO_COLOR="1", TERM="dumb")
    code = replay(work, selected)
    if comparing:
        replay(work, selected, "candidate", code)
        hosted.verify(work/"parent", gate.PARENT)
    progress(work, "limits")
    require(check_replay_limits() == selected, "dispatch changed")
    if comparing:
        progress(work, "compared")
        return 0
    return conclude(work, code, selected["GITHUB_JOB"])


def conclude(work, code, job):
    # Only the observer job measures agreement. "pair" comes from a complete
    # import matching all 65 names and dependencies, never the count alone.
    observed = job == "observer" and code == "pair"
    progress(work, "observed" if observed else "result")
    hosted.save(work/"observation.json", code)
    if code == "exact" or observed:
        return 0
    print("Veil refusal. " + refusal_reason(code), file=sys.stderr, flush=True)
    return 1


def refusal_reason(code):
    if code == "pair":
        return SHAPES["pair"] + " " + inventory.MESSAGES["pair"]
    return inventory.MESSAGES[code]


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


def private_tail(path, limit):
    try:
        require(path.resolve(strict=True) == path and path.is_file(), "private log path")
        with os.fdopen(os.open(path, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK), "rb") as f:
            info = os.fstat(f.fileno())
            require(stat.S_ISREG(info.st_mode) and info.st_uid == os.getuid() and info.st_nlink == 1,
                    "private log ownership")
            start = max(0, info.st_size - limit)
            f.seek(start)
            return f.read(limit).split(b"\n")[int(start > 0):]
    except (OSError, RuntimeError, ValueError):
        return None


def build_errors(marker):
    lines = private_tail(marker/"diagnostic"/"build.log", observer_status.OUTPUT_BYTES)
    if lines is None:
        return ["unavailable"]
    return observer_status.build_diagnostics(lines)


def stderr_tail(work):
    # Subprocesses share this stream. Reconstruct only whole, recognized lines
    # from constants. Never interpolate an exception, path or compiler message.
    allowed = {f"Veil stage={step}" for step in STEPS}
    allowed.update("Veil refusal. " + refusal_reason(code)
                   for code in inventory.MESSAGES if code != "exact")
    lines = private_tail(work/"service.stderr", 4096)
    if lines is None:
        return ["[unavailable]"]
    safe = {line.encode(): line for line in allowed}
    if lines and lines[-1] == b"":
        lines.pop()
    tail = []
    for line in lines:
        if line in safe:
            tail.append(safe[line])
        elif not tail or tail[-1] != "[redacted]":
            tail.append("[redacted]")
    return tail[-6:] or ["[empty]"]


def export_diagnostic(work, selected, category, **fields):
    # The service can write only inside work. Export one exclusive sibling file.
    record = dict(head=selected["GITHUB_SHA"], run=selected["GITHUB_RUN_ID"],
                  attempt=selected["GITHUB_RUN_ATTEMPT"], mode=selected["VEIL_MODE"],
                  job=selected["GITHUB_JOB"], **fields)
    record["class"] = category
    path = work.parent / f"veil-inventory-{record['run']}-{record['attempt']}.json"
    hosted.save(path, record)


def failure_report(work, selected, service_exit, stage, shape_code, status, category):
    require(1 <= service_exit <= 255, "invalid service exit")
    footer = "unconfirmed"
    if category in inventory.MESSAGES and category not in ("exact", "argv"):
        stage = "inventory"
        reason = refusal_reason(category)
        footer = "validated"
    elif category == "not-run" and stage == "result":
        stage, reason = "argv", inventory.MESSAGES["argv"]
    elif stage == "footer":
        reason = "Missing or invalid snapshot completion footer."
        footer = "rejected"
    elif stage in STEPS:
        reason = "Last recorded step was " + STEPS[stage] + "."
    else:
        stage, reason = "launch", "No valid service progress marker was recorded."
    tail = stderr_tail(work)
    print(f"Veil inventory failed stage={stage} service_exit={service_exit} "
          f"observer_exit={status} class={category}. {reason}", file=sys.stderr)
    print("Veil stderr tail (filtered)", *tail, sep="\n", file=sys.stderr)
    export_diagnostic(work, selected, category, stage=stage, reason=reason, service_exit=service_exit,
                      observer_exit=status, build_shape=shape_code, footer=footer,
                      stderr_tail=tail)
    return 0


def comparison_status(work, selected):
    stage = read_code(work/"progress.json", STEPS)
    success = (stage == "compared" and os.environ["REPLAY_OUTCOME"] == "success"
               and all(read_code(path/"progress.json", STEPS) == "finding"
                       and read_code(path/"observer-exit.json", observer_status.EXITS) == "0"
                       and not os.path.lexists(path/"observer-error.json")
                       for path in (work/"parent-check", work/"candidate-check")))
    subject = stage if stage in ("parent", "candidate") else "service"
    status, category = "unavailable", "invalid"
    if subject != "service":
        marker = work/(subject + "-check")
        stage = read_code(marker/"progress.json", STEPS)
        status, category = observer_status.result(marker, stage, "invalid", "failure", read_code)
    extra = {}
    if subject == "candidate" and stage == "build":
        extra["build_errors"] = build_errors(marker)
        for error in extra["build_errors"]:
            print(f"Candidate build diagnostic: {error}")
    if success:
        print("Strict source-only inventory accepted 65 parent and 69 candidate theorems. Both equation types, "
              "shared dependencies and four audited additions matched. Experimental only, no receipt.")
    else:
        print(f"Comparison incomplete subject={subject} stage={stage} exit={status} class={category}")
    export_diagnostic(work, selected, "compared" if success else "incomplete", stage=stage,
                      subject=subject, parent=gate.PARENT, candidate=gate.HEAD, audit=gate.AUDIT,
                      observer_exit=status if subject != "service" else None,
                      observer_class=category if subject != "service" else None,
                      strict_inventory="accepted" if success else "unconfirmed", **extra)
    return 0 if success else 1


def explain(observer_only=False, service_exit=None, comparison=False):
    selected = replay_dispatch(os.environ)
    work = Path(os.environ["RUNNER_TEMP"])/("veil-v2-" + selected["GITHUB_RUN_ID"]
                                           + "-" + selected["GITHUB_RUN_ATTEMPT"])
    require(comparison == (selected["GITHUB_JOB"] == "compare"), "wrong reporter")
    if comparison:
        return comparison_status(work, selected)
    result = read_code(work/"shape.json", SHAPES)
    code = read_code(work/"observation.json", inventory.MESSAGES)
    stage = read_code(work/"progress.json", STEPS)
    outcome = "failure" if service_exit is not None else os.environ["REPLAY_OUTCOME"]
    success = result == code == "exact" and outcome == "success" and stage == "result"
    observed = (selected["GITHUB_JOB"] == "observer" and result == code == "pair"
                and outcome == "success" and stage == "observed")
    consistent = {
        "exact": {"disagreement"}, "pair": {"pair", "disagreement"},
        "other": {"absent", "non-theorem", "mixed", "extra", "substitution", "disagreement"},
        "invalid": {"argv"},
    }
    refusal = code in consistent[result] and outcome == "failure" and stage == "result"
    if observer_only or service_exit is not None:
        decision = code if success or observed or refusal else "invalid"
        status, category = observer_status.result(work, stage, decision, outcome, read_code)
        if service_exit is not None:
            return failure_report(work, selected, service_exit, stage, result, status, category)
        passed = status == "0" and category == code and (success or observed)
        if passed and selected["GITHUB_JOB"] == "observer":
            reason = inventory.MESSAGES[code]
            if observed:
                reason += " Strict inventory refused 65 rows, no adapter verification."
            export_diagnostic(work, selected, category, stage=stage, reason=reason, service_exit=0,
                              observer_exit=status, build_shape=result, footer="validated",
                              strict_inventory="refused" if observed else "exact")
        print(f"exit={status} class={category}")
        return 0 if passed else 1
    if result in SHAPES:
        print(("" if result == "exact" else "::error::") + SHAPES[result])
    if success:
        print(inventory.MESSAGES["exact"])
        return 0
    if refusal or observed:
        print("::error::" + inventory.MESSAGES[code])
    elif result in SHAPES:
        detail = ("Last recorded step was " + STEPS[stage] + "." if stage in STEPS
                  else "No valid progress marker was recorded.")
        print("::error::Follow-up has no valid independent result. " + detail)
    else:
        print("::error::No valid parent build inventory result was recorded.")
    return 1


if __name__ == "__main__":
    if len(sys.argv) == 3 and sys.argv[1] == "--failure":
        os.umask(0o077)
        try:
            sys.exit(explain(service_exit=int(sys.argv[2])))
        except Exception:
            print("Veil inventory failure summary unavailable.", file=sys.stderr)
            sys.exit(1)
    if sys.argv[1:] == ["--comparison-status"]:
        os.umask(0o077)
        try:
            status = explain(comparison=True)
            # An incomplete comparison still has a usable summary. Signal
            # readiness only after the exclusive export has closed successfully.
            with open(os.environ["GITHUB_OUTPUT"], "a", encoding="utf-8") as output:
                output.write("diagnostics=ready\n")
            sys.exit(status)
        except Exception:
            print("Comparison summary unavailable.")
            sys.exit(1)
    if sys.argv[1:] == ["--observer-status"]:
        os.umask(0o077)
        try:
            sys.exit(explain(observer_only=True))
        except Exception:
            print("exit=unavailable class=invalid")
            sys.exit(1)
    if sys.argv[1:] == ["--explain"]:
        sys.exit(explain())
    require(len(sys.argv) == 1, "unexpected replay arguments")
    sys.exit(main())
