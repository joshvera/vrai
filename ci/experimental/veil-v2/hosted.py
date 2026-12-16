"""Run both builds with the same Lake cache policy, then check the four conditional transfer theorems."""
import json
import os
import re
import subprocess
from pathlib import Path

from limits import check_limits
from gate import (ANCHOR, AUDIT, AUDITOR, DIAGNOSTIC, HEAD, HERE, LOCK, PARENT, PINS,
                  ParentInventoryError, SOURCE, build, check_audit, checked, compiler, digest,
                  pins, reports, require)

PROJECT = Path("formal/Interop/Veil")
MATRIX = HERE / "matrix.sh"
MATRIX_SHA = "71a20e149ff0d57eb5ea9b732bfa1140695b1711b0724fc3e38d8ef58343cdf8"
WORKFLOW = "cee068677a8187aa1f2b982af09af2f8e66cb0e228872b7690a0bf5bf402703e"
V1 = "138a02ff416089023ce52a2319987c7119ef6ca23eed83107397bdc6437b4b1d"


# Only fixed categories may leave the service. A new parser error falls back
# to "parse". Never put a rejected row, path or exception into the marker.
PARSE_STOPS = {
    "empty, truncated or nonplain log": "nonplain",
    "error or admission in log": "diagnostic",
    "missing Lake success footer": "footer",
    "duplicate Lake footer": "footer",
    "malformed build origin ": "origin",
    "truncated axiom list": "row",
    "malformed audit row ": "row",
    "duplicate row ": "duplicate",
    "unexpected axioms ": "axioms",
    "matrix axiom spacing": "spacing",
    "wrong parent roots ": "inventory",
    "no dependencies reported anywhere": "inventory",
}
PARENT_STOPS = frozenset(PARSE_STOPS.values()) | {
    "digest", "parse", "module", "save", "postflight", "compiler-record",
    "diagnostic-embedded", "diagnostic-admission", "diagnostic-fail",
    "diagnostic-other", "diagnostic-mixed",
    "diagnostic-fail-status", "diagnostic-fail-warning",
    "diagnostic-fail-other", "diagnostic-fail-context-mixed",
}


def diagnostic_matches(text):
    for hit in re.finditer(DIAGNOSTIC, text):
        yield hit
        # Only error(...): consumes an arbitrary label. Look inside it too,
        # excluding the terminator so the outer error cannot match again.
        if hit[0].endswith("):"):
            yield from re.finditer(DIAGNOSTIC, hit[0][:-2])


def fail_context(text, previous_end, start, previous):
    # Search disjoint gaps. A second token on this physical line cannot
    # start a status line, but a warning prefix applies to the whole line.
    line = text.rfind("\n", previous_end, start) + 1
    if previous_end and not line:
        return previous if previous == "diagnostic-fail-warning" else "diagnostic-fail-other"
    while line < start and text[line] in " \t":
        line += 1
    if line == start:
        return "diagnostic-fail-status"
    if text.startswith(("warning: ", "warning:\t"), line, start):
        return "diagnostic-fail-warning"
    return "diagnostic-fail-other"


def diagnostic_stop(raw):
    # Called only on an already rejected UTF-8 log. Categories describe
    # lexical matches, never whether a diagnostic was harmless.
    kinds = set()
    contexts = set()
    previous_end, previous = 0, None
    word = re.compile(r"\bsorry\b", re.I)
    for hit in diagnostic_matches(raw.decode("utf8")):
        token = hit[0].lstrip()
        if re.fullmatch("sorry", token, re.I) and not word.match(hit.string, hit.start()):
            kinds.add("diagnostic-embedded")
        elif re.fullmatch("sorry|admitted proof", token, re.I):
            kinds.add("diagnostic-admission")
        elif re.fullmatch("FAIL(?:ED)?", token, re.I):
            kinds.add("diagnostic-fail")
        else:
            kinds.add("diagnostic-other")
        if len(kinds) > 1:
            return "diagnostic-mixed"
        if "diagnostic-fail" in kinds:
            # The regex can consume a delimiter, including the LF itself.
            start = hit.end() - len(token)
            previous = fail_context(hit.string, previous_end, start, previous)
            previous_end = hit.end()
            contexts.add(previous)
    # A later non-FAIL diagnostic must still win over mixed contexts.
    if len(contexts) > 1:
        return "diagnostic-fail-context-mixed"
    if contexts:
        return previous
    return next(iter(kinds), "diagnostic")


def git(root, *args):
    return subprocess.check_output(["git", "--no-optional-locks", "-C", str(root), *args],
                                   text=True).strip()


def checkout(root):
    require(Path(git(root, "rev-parse", "--show-toplevel")).resolve() == root, f"wrong Git root {root}")
    require(not git(root, "status", "--porcelain", "--untracked-files=all"), f"dirty {root}")
    return git(root, "rev-parse", "HEAD")


def source_tree(root, subject):
    require(subject in (PARENT, HEAD), "unknown tree")
    require(git(root, "rev-parse", "--show-toplevel") == str(root), "foreign checkout")
    require(git(root, "rev-parse", "HEAD") == ANCHOR, "wrong anchor")
    require(git(root, "write-tree") == subject, "wrong staged tree")
    git(root, "diff-files", "--quiet")
    require(not git(root, "ls-files", "--others", "--exclude-standard"), "untracked input")


def verify(root, subject, fresh=False):
    source_tree(root, subject)
    checked(root / ".github/workflows/lean.yml", WORKFLOW)
    project = root / PROJECT
    checked(project / "InteropVeil.lean", SOURCE[subject])
    checked(project / "lakefile.toml", "a811b5154364dba927f7d91915edce3613e639aed53c67c9e92e6fa388cf5c33")
    checked(project / "lean-toolchain", "ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c")
    checked(root / "formal/Composed/Composed/VeilSafety.lean", V1)
    for pkg, location in PINS["path"].items():
        target = root / "formal" / pkg
        require((project / location).resolve(strict=True) == target, f"path package {pkg}")
        require(git(target, "rev-parse", "--show-toplevel") == str(root), f"foreign tree {pkg}")
    for pkg in (project, root/"formal/Composed", root/"formal/TypedTLA"):
        require((pkg/".lake").resolve() == pkg/".lake", "shared Lake path")
        if fresh:
            require(not (pkg/".lake/build").exists(), f"expected fresh project outputs {pkg}")
    packages = project / ".lake/packages"
    revisions = {}
    for name in PINS["git"]:
        dep = packages / name
        require(dep.resolve(strict=True) == dep, f"shared checkout {name}")
        revisions[name] = checkout(dep)
    pins((project/"lake-manifest.json").read_bytes(), revisions)
    return revisions


def save(path, obj):
    # Bind the original serialization, even if the file changes after the write.
    data = (json.dumps(obj, indent=2, sort_keys=True) + "\n").encode()
    with path.open("xb") as out:
        out.write(data)
    return digest(data)


MODES = ("stock", "source-only")


def checked_mode(mode):
    require(mode in MODES, "unknown Lake mode")
    return mode


def lake_commands(mode):
    # Only Lake package build caches. Dependency-specific tools and native
    # archives (e.g. Auto and cvc5) have their own download targets.
    lake = ("lake", "--no-cache") if checked_mode(mode) == "source-only" else ("lake",)
    return {
        "parent": (*lake, "build"),
        "parent-lake-lean": (*lake, "env", "lean", "--version"),
        "prerequisites": (*lake, "build", "+Composed.System", "+Composed.VeilSafety"),
        "candidate": (*lake, "build"),
        "candidate-lake-lean": (*lake, "env", "lean", "--version"),
        "exact": (*lake, "env", "lean", "-j1", "-M", "1536", "-DElab.async=false", str(AUDITOR)),
    }


def execute(parent, candidate, dest, mode):
    check_limits()
    lake = lake_commands(mode)
    for var in ("ELAN_TOOLCHAIN", "LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT",
                "LAKE_PACKAGES_DIR", "LAKE_HOME", "GIT_DIR", "GIT_WORK_TREE", "GIT_INDEX_FILE"):
        require(not os.environ.get(var), f"unexpected {var}")
    os.environ.update(GIT_NO_REPLACE_OBJECTS="1", GIT_NO_LAZY_FETCH="1",
                      GIT_TERMINAL_PROMPT="0", NO_COLOR="1", TERM="dumb")
    locations = {parent, candidate, dest}
    require(len(locations) == 3 and not any(x in y.parents for x in locations for y in locations),
            "overlapping roots")
    dest.mkdir()
    check_audit()
    checked(MATRIX, MATRIX_SHA)
    stages = {}

    def run(tag, cwd, *args):
        # Preserve the exact build.log name consumed by the pinned interop matrix.
        if tag in ("parent", "candidate"):
            (dest / tag).mkdir()
            log = dest / tag / "build.log"
        else:
            log = dest / (tag + ".log")
        with log.open("xb") as out:
            proc = subprocess.run(args, cwd=cwd, stdout=out, stderr=subprocess.STDOUT)
        data = log.read_bytes()
        stages[tag] = dict(cwd=str(cwd), command=args, exit=proc.returncode,
                           log=str(log.relative_to(dest)), sha256=digest(data))
        save(dest / (tag + ".json"), stages[tag])
        require(proc.returncode == 0, f"{tag} exited {proc.returncode}")
        return data, proc.returncode

    def artifact(tag, pkg, name):
        p = pkg / ".lake/build/lib/lean" / (name + ".olean")
        require(p.resolve(strict=True) == p and p.stat().st_size > 0, f"missing or shared {name}")
        stages[tag] = digest(p.read_bytes())

    original = None
    for tag, root, subject in (("parent", parent, PARENT), ("candidate", candidate, HEAD)):
        cwd = root / PROJECT
        stages[tag + "-pins"] = verify(root, subject, fresh=True)
        raw, _ = run(tag + "-lean", cwd, "lean", "--version")
        rev = compiler(raw.decode())
        if tag == "parent":
            stages["compiler"] = rev
        preflight = dest / (tag + "-preflight.json")
        save(preflight, dict(stage=tag, mode=mode, subject=subject, root=str(root),
                             git=stages[tag + "-pins"], manifest=LOCK,
                             paths={k: str((cwd / v).resolve(strict=True))
                                    for k, v in PINS["path"].items()},
                             source=SOURCE[subject], veilSafety=V1, audit=AUDIT,
                             workflow=WORKFLOW, matrix=MATRIX_SHA, compiler=rev,
                             version=raw.decode().strip(), compiler_record=stages[tag + "-lean"]))
        stages[tag + "-preflight"] = digest(preflight.read_bytes())
        require(rev == stages["compiler"], "compiler drift")
        raw, code = run(tag, cwd, *lake[tag])
        # Run the unchanged workflow lines 68–71 against the raw, unparsed log.
        checked(MATRIX, MATRIX_SHA)
        run(tag + "-matrix", dest / tag, "bash", "-eo", "pipefail", str(MATRIX))
        step = "digest"
        try:
            checked(dest / tag / "build.log", stages[tag]["sha256"])
            step = "parse"
            rows = reports(raw, code, tag, original)
            step = "module"
            artifact(tag + "-module", cwd, "InteropVeil")
            step = "save"
            stages[tag + "-rows"] = save(dest / (tag + "-rows.json"), rows)
            step = "postflight"
            verify(root, subject)
            step = "compiler-record"
            active, _ = run(tag + "-lake-lean", cwd, *lake[tag + "-lake-lean"])
        except (OSError, ValueError, subprocess.CalledProcessError) as exc:
            if tag == "parent" and not (dest / "parent-lake-lean.json").exists():
                if step == "parse" and type(exc) in (ValueError, ParentInventoryError):
                    step = next((v for k, v in PARSE_STOPS.items() if str(exc).startswith(k)), step)
                    if step == "diagnostic":
                        step = diagnostic_stop(raw)
                save(dest / "parent-stop.json", dict(check=step, build=stages[tag]["sha256"]))
            raise
        require(compiler(active.decode()) == rev, "Lake compiler drift")
        if tag == "parent":
            original = rows
            build(*run("prerequisites", cwd, *lake["prerequisites"]))
        for name in ("System", "VeilSafety"):
            artifact(tag + "-" + name, root / "formal/Composed", "Composed/" + name)
        if tag == "candidate":
            check_audit()
            raw, code = run("exact", cwd, *lake["exact"])
            exact = reports(raw, code, "audit", rows)
            stages["exact-rows"] = save(dest / "exact-rows.json", exact)
            check_audit()
        verify(root, subject)
    for tag, record in stages.items():
        if isinstance(record, dict) and "command" in record:
            checked(dest / record["log"], record["sha256"])
        if tag.endswith(("-preflight", "-rows")):
            checked(dest / (tag + ".json"), record)
    checked(MATRIX, MATRIX_SHA)
    return save(dest / "verified.json", dict(parent=PARENT, candidate=HEAD, audit=AUDIT,
                                             mode=mode, stages=stages))
