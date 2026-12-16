"""Exercise real small recipes in disposable copies. Each seed must reach its own check."""

import json
import os
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory

from completion import completed

SEEDS = [
    # name, unique source anchor, replacement, expected rejection
    ("ring", 'run(name, path, "bag")', 'run(name, path, "lossy")', "bag"),
    ("cycle", "!((0, Msg::Token)", "!((2, Msg::Token)", "cycle"),
    ("drop", 'spec("drop", drop)', 'spec("drop", source)', "drop"),
    ("keep", 'spec("keep", keep)', 'spec("keep", source)', "keep"),
    ("pairs", "range(64)", "range(1, 64)", "pairwise"),
    ("three", '"const H = 3;"', '"const H = 2;"', "h3"),
    (
        "trace",
        'ROOT / "specs/lost_update.spock"',
        'spec("altered", (ROOT / "specs/lost_update.spock").read_text().replace("a, b", "b, a"))',
        "trace",
    ),
    (
        "prefix",
        'fixture.replace(first, "any { " + first + ", self }"',
        'fixture.replace(first, "any { self, " + first + " }"',
        "generated",
    ),
    ("loops", '"any { self, self }"', '"any { self }"', "loops"),
    ("commit", '"n -> n == 1"', '"n -> n == 0"', "mixed"),
    (
        "gap",
        '("gap", "gap", path)',
        '("gap", "gap", spec("gap", path.read_text().replace("self.deliver_gap()", "self.deliver()")))',
        "gap",
    ),
    (
        "once",
        '("once", "once", path)',
        '("once", "once", spec("once", path.read_text().replace("self.deliver_once()", "self.deliver()")))',
        "once",
    ),
    ("dual", 'f"STAGES = {n};"', 'f"STAGES = {n+1};"', "dual-8-1"),
    ("phase", "range(n))", "range(n+1))", "phase-3-1"),
    ("empty", "panel = cases()", "panel = []", "missing points"),
    (
        "early",
        '("once", "once", path)',
        '("once", "once", spec("early", path.read_text().replace("if self.got[to]", "if !self.got[to]")))',
        "once",
    ),
    ("substitute", "else [8, 20]", "else [8, 21]", "unregistered point"),
]


# Expected raw results at the first changed check. An unrelated failure,
# even one at the same label, is not evidence for a seed.
RAW = {
    # artifact, exit, outcome, distinct, generated
    "ring": ("bag", 0, "ok", 6, 10),
    "cycle": ("probe", 12, "invariant", 4, 4),
    "drop": ("drop", 0, "ok", 6, 7),
    "keep": ("keep", 0, "ok", 6, 7),
    "three": ("h3", 0, "ok", 21, 37),
    "trace": ("lost", 12, "invariant", 12, 13),
    "prefix": ("prefix", 150, "error", 2, 3),
    "loops": ("loops", 0, "ok", 1, 2),
    "commit": ("mixed", 150, "error", 1, 1),
    "gap": ("gap", 0, "ok", 90, 319),
    "once": ("once", 0, "ok", 90, 319),
    "dual": ("dual-8-1-0", 0, "ok", 1200, 2601),
    "phase": ("phase-3-1-0", 0, "ok", 1568, 8258),
    "early": ("once", 150, "error", 6, 6),
}


def verify_seed(name: str, out: Path, failure: list) -> None:
    if name in RAW:
        label, *expected = RAW[name]
        raw = json.loads((out / f"{label}.json").read_text())
        if not completed(raw, expected[0]):
            raise ValueError((name, raw))
        report = json.loads(raw["out"])
        actual = [raw["code"], report["outcome"]["kind"], report["distinct"], report["generated"]]
        if actual != expected or report["unchecked"] != []:
            raise ValueError((name, actual, expected))
    if name == "trace" and failure[1][1]["args"] != ["b"]:
        raise ValueError(failure)
    if name == "early" and failure[1][:3] != [6, 6, 3]:
        raise ValueError(failure)
    if name == "commit" and failure[1][:3] != [1, 1, 1]:
        raise ValueError(failure)
    if name not in RAW:
        expected_detail = {
            "pairs": [1, 2, 4, 8, 16, 32],
            "empty": [["dual", 8, "1"], ["dual", 20, "1"], ["phase", 3, "1"], ["phase", 4, "1"]],
            "substitute": ["dual", 21, "1"],
        }[name]
        if failure[1] != expected_detail:
            raise ValueError(failure)


def check() -> None:
    source = Path("baseline.py").read_text()
    target = Path(os.environ["STEP0_TARGET"]).resolve()
    logs = target / "evidence/seeds"
    logs.mkdir(parents=True, exist_ok=True)
    if len({seed[0] for seed in SEEDS}) != 17:
        raise ValueError("incomplete seed list")
    for name, old, new, expected in SEEDS + [("ambient", "", "", None)]:
        if old and source.count(old) != 1:
            raise ValueError(("seed anchor changed", name))
        with TemporaryDirectory(dir=Path.cwd().parent) as folder:
            tmp = Path(folder)
            shutil.copy("justfile", tmp)
            shutil.copy("completion.py", tmp)
            (tmp / "baseline.py").write_text(source.replace(old, new))
            (tmp / "release").symlink_to(target / "release", target_is_directory=True)
            if name == "ambient":
                (tmp / "spock.toml").write_text("[check]\nmax_distinct = 1\n")
            panel = name in ("dual", "phase", "empty", "substitute")
            mode = "panel" if panel else "sanity"
            recipe = "factored-step0" if panel else "factored-sanity"
            result = subprocess.run(
                ["just", "--no-deps", recipe],
                cwd=tmp,
                text=True,
                env=dict(os.environ, STEP0_TARGET=folder, STEP0_PANEL="small"),
                stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT,
            )
            (logs / f"{name}.log").write_text(result.stdout)
            out = tmp / "evidence" / mode
            if expected is None:
                result.check_returncode()
                cmd = json.loads((out / "bag.json").read_text())["cmd"]
                if not {"--no-config", "--no-gpu"}.issubset(cmd):
                    raise ValueError(cmd)
            else:
                failure = json.loads((out / "rejection.json").read_text())
                if result.returncode != 1 or failure[0] != expected:
                    raise ValueError((name, result.returncode, failure))
                verify_seed(name, out, failure)
            print(name, "exit", result.returncode, expected or "isolated")


if __name__ == "__main__":
    check()
