"""Check the archived L0 safety pairs with today's plain prover on GitHub runners."""
import csv
import json
from pathlib import Path
import re
import subprocess

OUT = Path("l0-refresh")
SPOCK = Path("spock/target/release/spock").resolve()
H = ["bare", "drain_safe", "twophase_safe", "counters_safe", "queue_safe"]
E = [("history_ghost_map", "clean"), ("two_phase", "three_rms")]


def require(ok, message):
    if not ok:
        raise ValueError(message)


def pair(archive, group, name, model):
    base = archive / "models" if group == "H" else Path("spock/specs")
    original = (base / f"{name}.spock").read_text()
    prefix = "U_hand" if group == "H" else "E"
    cert = (archive / f"sf_baseline/certs/{prefix}.{name}.{model}.cert.spock").read_text()
    # These seven frozen certificates add a single method and one model setting.
    stripped, methods = re.subn(r"^    fn inferred_inv\(self\) -> Bool .*\n(?:        && .*\n)*",
                                "", cert, flags=re.M)
    stripped, settings = re.subn(r" inductive = \[(?:State::each_ok, )?State::inferred_inv\];",
                                 "", stripped)
    require(methods == settings == 1 and stripped == original, f"{name}: review certificate delta")
    return original, cert


def check(row, code, model, file, cert):
    require((row["version"], row["spec"], row["model"]) == (1, file, model), "wrong proof")
    counts = [row[k] for k in ("obligations", "proved", "failed", "unknown")]
    total, proved, failed, unknown = counts
    require(all(type(n) is int and n >= 0 for n in counts) and total == proved + failed > 0
            and not unknown and not row.get("unknowns")
            and len(row.get("failures", [])) == failed, f"incomplete obligations: {counts}")
    require(row.get("nonvacuity_checked", True) is True and row["passed"] is cert
            and row["unchecked"] == (["deadlock"] if model == "three_rms" else []),
            "unexpected grading, nonvacuity or unchecked goals")
    if cert:
        require(code == 0 and row["outcome"]["kind"] == "proved" and proved == total,
                "certificate did not prove")
    else:
        expected = "step_property" if model == "clean" else "step_inductive"
        require(code == (13 if model == "clean" else 12) and row["outcome"]["kind"] == "failed"
                and any(f["kind"] == expected for f in row["failures"]), "missing control failure")


def measure(group, name, model, text, cert):
    work = OUT / group / name / ("certificate" if cert else "original")
    work.mkdir(parents=True)
    file = name + ".spock"
    (work / file).write_text(text)
    args = ["prove", file, "--model", model, "--solver", "z3", "--workers", "1",
            "--no-cache", "--ignore-expect", "--timeout", "5", "--json"]
    run = subprocess.run([SPOCK, *args], cwd=work, capture_output=True, timeout=180)
    (work / "report.json").write_bytes(run.stdout)
    (work / "stderr.txt").write_bytes(run.stderr)
    (work / "command.txt").write_text(f"spock {' '.join(args)}\nexit {run.returncode}\n")
    require((work / "solver.log").is_file(), f"no Z3 query, exit {run.returncode}: {run.stderr[:300]}")
    row = json.loads(run.stdout)
    print(work, model, row["outcome"], row["proved"], "/", row["obligations"], flush=True)
    check(row, run.returncode, model, file, cert)


def main():
    archive = OUT / "archive"
    require(len(set(E)) == len(E) == 2, "expected two distinct E controls")
    errors = []
    for group, cases in [("H", [(n, "live") for n in H]), ("E", E)]:
        with (archive / f"post_nv0_fix/{group}.tsv").open() as f:
            keys = [(Path(r["file"]).stem, r["model"]) for r in csv.DictReader(f, delimiter="\t")]
        require(keys == cases if group == "H" else all(keys.count(k) == 1 for k in cases),
                f"{group} identities changed")
        for name, model in cases:
            original, certificate = pair(archive, group, name, model)
            for cert, text in [(False, original), (True, certificate)]:
                try:
                    measure(group, name, model, text, cert)
                except (KeyError, OSError, ValueError, subprocess.TimeoutExpired) as error:
                    errors.append(f"{group} {name}.{model} {cert=}: {error}")
    require(not errors, "\n".join(errors))


if __name__ == "__main__":
    main()
