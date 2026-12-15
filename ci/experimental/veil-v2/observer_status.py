"""Finite diagnostics for one private Lake observer process. No text crosses the boundary."""
import os
import re

import hosted

# Subprocess return codes on the Linux runner. A negative value denotes a signal
# delivered to the launched process. Do not infer a signal from a Lake exit of 137.
EXITS = frozenset(str(n) for n in range(-64, 256))
OUTPUT_BYTES = 1 << 20

# The sealed template expands its roots on one line. Only disclose a fixed source
# region and the first error family, never a path, location, token or diagnostic.
REGIONS = ((1, "import"), (8, "setup"), (12, "name"), (21, "kind"),
           (26, "describe"), (28, "lookup"), (31, "binding"), (39, "write"),
           (42, "encode"), (52, "fold"), (54, "write"))
FAMILIES = {
    "syntax": rb"unexpected (?:token|identifier|end of input)|expected token|invalid syntax",
    "resolution": rb"unknown (?:identifier|constant|namespace)|invalid field|unknownidentifier",
    "type": rb"type mismatch|typemismatch|failed to synthesize|application type|invalid dotted",
}
SPECIAL = {
    "equation-type": rb"wrong equation type|wrong structural definition",
    "equation-missing": rb"missing translation|missing equation|missing structural body",
    "memory": rb"out of memory|memory (?:limit|exhausted)|excessive memory|bad_alloc",
    "heartbeat": rb"heartbeats|deterministic timeout",
    "stack": rb"stack overflow|recursion depth",
    "module-root": rb"must be contained in root directory",
    "import": rb"unknown module|object file [^\n]{0,1024} does not exist|failed to load module|invalid \.olean",
    "environment": rb"missing private directory|missing input binding|absolute directory required",
    "storage": rb"permission denied|read-only file system|no space left|file exists",
    "arguments": rb"unrecognized option|unknown option|invalid option",
}
ERRORS = set(SPECIAL) | {"signal", "empty", "unclassified", "oversized"} | {
    family + "-" + region for family in (*FAMILIES, "lean")
    for region in (*[name for _, name in REGIONS], "other")
}


def classify(status, data):
    if status < 0:
        return "signal"
    if not data:
        return "empty"
    if len(data) > OUTPUT_BYTES:
        return "oversized"
    text = re.sub(rb"\x1b\[[0-9;]*m", b"", data).lower()
    error = re.search(rb"(?m)^(?:[^\n]*[/\\])?inventory\.lean:([0-9]{1,6}):[0-9]+: error\b", text)
    # Subsequent cascading errors must not change the first diagnostic.
    if error:
        text = text[error.end():error.end()+2048]
        text = re.split(rb"\n[^\n]*inventory\.lean:[0-9]+:[0-9]+:", text, maxsplit=1)[0]
    for name, pattern in SPECIAL.items():
        if re.search(pattern, text):
            return name
    if not error:
        return "unclassified"
    line = int(error[1])
    region = next((name for end, name in REGIONS if 0 < line <= end), "other")
    family = next((name for name, pattern in FAMILIES.items() if re.search(pattern, text)), "lean")
    return family + "-" + region


def record(work, status, output):
    hosted.save(work/"observer-exit.json", str(status))
    if status:
        hosted.save(work/"observer-error.json", classify(status, output))


def result(work, stage, decision, outcome, read_code):
    status = read_code(work/"observer-exit.json", EXITS)
    category = "invalid"
    if status == "invalid":
        status = "unavailable"
        if stage in ("module", "compiler", "prepare") or decision == "argv":
            category = "not-run"
    elif status == "0":
        if not os.path.lexists(work/"observer-error.json"):
            category = decision if decision not in ("invalid", "argv") else "postcheck-failed"
    elif stage == "exit" and outcome == "failure" and decision == "invalid":
        category = read_code(work/"observer-error.json", ERRORS)
        if status.startswith("-") != (category == "signal"):
            category = "invalid"
    return status, category


# Lake and direct Lean put the error prefix on opposite sides of the location.
# Only reconstruct bounded locations in known sources and fixed error families.
BUILD_LOCATION = re.compile(
    rb"^(?:(error(?:\([^)]{1,96}\))?): )?(?:[^\n]{0,1024}[/\\])?"
    rb"(InteropVeil|VeilSafety|System|Veil|AuditV2)\.lean:([1-9]\d{0,3}):(\d{1,3}): "
    rb"(?(1)|error(?:\([^)]{1,96}\))?: )", re.I)
BUILD_FAMILIES = {
    **SPECIAL,
    "inference": rb"failed to infer|cannot infer|don't know how to synthesize|implicit argument",
    "tactic": rb"tactic|unsolved goals|rewrite failed|no goals to be solved",
    "ambiguous": rb"ambiguous",
    "axioms": rb"axioms other than|sorryax|declaration uses .sorry.",
    "field": rb"invalid field|invalid projection",
    **FAMILIES,
}


def build_diagnostics(lines):
    errors = []
    fallback = "unclassified"
    for raw in lines:
        line = re.sub(rb"\x1b\[[0-9;]*m", b"", raw[:4096])
        hit = BUILD_LOCATION.match(line)
        if not hit:
            if line.startswith(b"error:") and fallback == "unclassified":
                fallback = next((k for k, pattern in SPECIAL.items()
                                 if re.search(pattern, line.lower())), "unclassified")
            continue
        message = line[hit.end():].lower()
        category = next((k for k, pattern in BUILD_FAMILIES.items()
                         if re.search(pattern, message)), "lean")
        errors.append(f"{hit[2].decode('ascii')}.lean:{int(hit[3])}:{int(hit[4])} {category}")
        if len(errors) == 6:
            break
    return errors or [fallback]
