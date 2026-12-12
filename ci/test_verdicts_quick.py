"""Run the workflow's verdict step with fixture Lean and spock executables."""

import json
import os
from pathlib import Path
import shutil
import subprocess
import textwrap

import pytest


def executable(path: Path, body: str) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text("#!/bin/bash\n" + body)
    path.chmod(0o755)


@pytest.fixture
def run_step(tmp_path):
    workflow = Path(".github/workflows/verdicts.yml").read_text()
    step, = [block.split("      - uses:")[0] for block in workflow.split("        run: |\n")
             if "python3 ci/elabdiff.py verdicts " in block]
    ci = tmp_path / "ci"
    ci.mkdir()
    for pattern in ("*.py", "verdicts*.txt", "elab_refused.txt"):
        for path in Path("ci").glob(pattern):
            shutil.copy(path, ci)
    (tmp_path / "src").mkdir()
    (tmp_path / "src/specs_demo.json").touch()
    (tmp_path / "spock/specs").mkdir(parents=True)
    (tmp_path / "spock/specs/demo.spock").touch()
    census = [dict(spec="src/specs_demo.json", model=f"m{i}", ok=i != 18, error="unsupported") for i in range(19)]
    (tmp_path / "census").write_text("".join(json.dumps(row) + "\n" for row in census))
    (ci / "elab_refused.txt").write_text("specs_demo__m18\n")
    executable(tmp_path / "formal/Pipeline/.lake/build/bin/pipeline", """
if [[ $1 == census ]]; then cat census
elif [[ $3 == "$UNKNOWN" ]]; then echo '{"verdict":"unknown"}'
else echo '{"verdict":"safe","distinct":1,"generated":0,"depth":0}'
fi
""")
    executable(tmp_path / "spock/target/release/spock", """
printf '{"model":"%s","outcome":{"kind":"ok"},"distinct":1,"generated":0,"depth":0}\\n' "$6"
""")

    def run(quick="specs/demo.spock m0\nspecs/demo.spock m1\n", unknown=""):
        (ci / "verdicts_quick.txt").write_text(quick)
        (ci / "verdicts_quick_floor.txt").write_text("2\n")
        return subprocess.run(["bash", "-e", "-c", textwrap.dedent(step)], cwd=tmp_path,
                              env=dict(os.environ, FULL="false", GITHUB_SHA="a" * 40, UNKNOWN=unknown),
                              capture_output=True, text=True)
    return run


def test_checked_in_floor_matches_distinct_quick_models():
    from verdicts_quick import quick_models

    floor = int(Path("ci/verdicts_quick_floor.txt").read_text())
    assert len(quick_models()) == floor > 0


def test_rotation_covers_remaining_corpus():
    from verdicts_quick import rotate

    quick = {"fixed"}
    remaining = {f"specs/example.spock m{i}" for i in range(176)}
    corpus = remaining | quick
    picks = [rotate(f"{i:040x}", corpus, quick) for i in range(256)]
    assert picks[0] == rotate("0" * 40, corpus, quick)
    assert picks[0] != picks[1]
    assert all(len(set(batch)) == 8 for batch in picks)
    assert set().union(*picks) == remaining


def test_workflow_adds_eight_accepted_models(run_step, tmp_path):
    result = run_step()
    assert result.returncode == 0, result.stdout + result.stderr
    report = json.loads((tmp_path / "work-verdicts/verdicts.json").read_text())
    models = {row["model"] for row in report["models"]}
    assert {"m0", "m1"} <= models
    assert len(models) == 10 and "m18" not in models


@pytest.mark.parametrize("quick, diagnostic", [
    ("specs/demo.spock m0\n", "floor"),
    ("", "empty"),
    ("# comment\n", "empty"),
])
def test_workflow_rejects_lost_coverage(run_step, quick, diagnostic):
    result = run_step(quick)
    assert result.returncode != 0 and diagnostic in result.stderr


def test_rotation_cannot_replace_a_quick_agreement(run_step):
    result = run_step(unknown="m0")
    assert result.returncode != 0 and "quick models without agreement" in result.stderr
