"""Experimental F0019 guard proxy. Run from this directory through just."""
import argparse
import hashlib
import json
import os
import platform
import signal
import subprocess
import sys
import tempfile
from dataclasses import dataclass, replace
from pathlib import Path

BASE = "33147af261c6b7a68e03afc0343b63aaf90293b6"
SPOCK = Path("../../spock")
ARMS = ("plain", "guarded")


@dataclass(frozen=True)
class Model:
    name: str
    path: Path
    entry: str
    source: bytes

    def identity(self) -> dict[str, str]:
        return dict(name=self.name, entry=self.entry, source_sha256=hashlib.sha256(self.source).hexdigest())

    def scale(self, constant: str, old: int, new: int) -> "Model":
        marker = f"model {self.entry} {{".encode()
        head, sep, tail = self.source.partition(marker)
        before = f"const {constant} = {old};".encode()
        after = f"const {constant} = {new};".encode()
        if not sep or tail.split(b"}\n", 1)[0].count(before) != 1:
            raise ValueError(f"missing scale constant in {self.name}")
        return Model(f"{self.name}-{constant}={new}", self.path, self.entry,
                     head + sep + tail.replace(before, after, 1))


def corpus(smoke: bool = False) -> list[Model]:
    subprocess.run(["git", "diff", "--no-ext-diff", "--exit-code", BASE, "--", str(SPOCK)], check=True)
    models = []
    for line in (SPOCK / "bench/perf/models.txt").read_text().splitlines():
        if fields := line.partition("#")[0].split():
            name, spec, entry = fields
            path = SPOCK / spec
            models.append(Model(name, path, entry, path.read_bytes()))
    if len(models) != 14 or len({m.name for m in models}) != 14:
        raise ValueError("expected all fourteen perf models")
    if smoke:
        models = [m for m in models if m.name in ("tcommit", "lamport_mutex")]
    path = Path("control.spock")
    return [*models, Model("control", path, "control", path.read_bytes())]


def timeout(_signum, _frame):
    raise TimeoutError("calibration exceeded wall budget")


def invoke(binary: Path, model: Model, workers: int, mode: str, limit: int = 0) -> dict:
    # Each timed child runs one arm. wait4 gives the whole process's peak,
    # while the Rust clock covers only spock_engine::check, including JIT.
    command = [binary, "--experimental", mode, str(workers), model.path, model.entry]
    with tempfile.TemporaryFile() as source, tempfile.TemporaryFile() as output:
        source.write(model.source)
        source.seek(0)
        with subprocess.Popen(command, stdin=source, stdout=output) as proc:
            try:
                signal.alarm(limit)
                _, status, usage = os.wait4(proc.pid, 0)
                proc.returncode = os.waitstatus_to_exitcode(status)
            except TimeoutError:
                proc.kill()
                raise
            finally:
                signal.alarm(0)
            if proc.returncode:
                raise RuntimeError(f"{model.name} {workers}w {mode} exited {proc.returncode}")
        output.seek(0)
        sample = json.load(output)
        if mode in ARMS:
            sample[mode]["rss_mib"] = usage.ru_maxrss / (1048576 if sys.platform == "darwin" else 1024)
        return sample


def pair(binary: Path, model: Model, workers: int) -> dict:
    warm = invoke(binary, model, workers, "diff")
    answer = warm["plain"]["answer"]
    sites = warm["sites"]
    if warm["guarded"]["answer"] != answer or (sum(sites.values()) == 0) != (model.name == "control"):
        raise ValueError(f"exactness or census failure: {model.name} {warm}")
    print(f"{model.name} {workers}w {sites} {answer} "
          f"plain={warm['plain']['seconds']:.4f}s guarded={warm['guarded']['seconds']:.4f}s", flush=True)
    return dict(**model.identity(),
                workers=workers, sites=sites, answer=answer, warmup=warm, runs=[])


def measure(binary: Path, model: Model, row: dict) -> None:
    for repeat in range(7):
        for arm in (ARMS if repeat % 2 == 0 else reversed(ARMS)):
            sample = invoke(binary, model, row["workers"], arm)
            run = sample[arm]
            if run["answer"] != row["answer"] or sample["sites"] != row["sites"]:
                raise ValueError(f"mismatch {model.name} {arm} {repeat}: {sample} vs {row['answer']}")
            row["runs"].append(dict(arm=arm, **run))
        print(model.name, row["workers"], repeat + 1,
              [(r["arm"], round(r["seconds"], 4)) for r in row["runs"][-2:]], flush=True)


def candidates(model: Model) -> list[Model]:
    if model.name == "boulanger":
        return [model.scale("MAX_NAT", 3, n) for n in range(4, 9)]
    if model.name == "multi_paxos":
        # mc is the spec's second configuration (two writes). MAX_BALLOT is
        # independent of that choice. Try both axes if one jumps past 120 s.
        mc = replace(model, name="multi_paxos-mc", entry="mc")
        return [mc, model.scale("MAX_BALLOT", 2, 3), mc.scale("MAX_BALLOT", 2, 3),
                model.scale("MAX_BALLOT", 2, 4)]
    raise ValueError(f"unplanned scaling target: {model.name}")


def calibrate(binary: Path, model: Model, data: dict) -> Model | None:
    for candidate in candidates(model):
        record = candidate.identity()
        data["calibration"].append(record)
        try:
            probe = invoke(binary, candidate, 1, "guarded", limit=122)
        except TimeoutError:
            print(candidate.name, "exceeded calibration budget", flush=True)
            record["timeout"] = True
            if model.name == "boulanger":
                break
            continue
        record["probe"] = probe
        seconds = probe["guarded"]["seconds"]
        print("calibration", candidate.name, seconds, flush=True)
        if 30 <= seconds <= 120:
            return candidate
        if seconds > 120 and model.name == "boulanger":
            break
    data["unscaled"].append(model.name)
    return None


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--experimental", action="store_true", required=True)
    parser.add_argument("mode", choices=["diff", "time"])
    parser.add_argument("out", type=Path)
    args = parser.parse_args()
    signal.signal(signal.SIGALRM, timeout)
    binary = args.out / "target/release/settle40"
    smoke = os.getenv("SETTLE40_SMOKE") == "1"
    models = corpus(smoke)
    data = dict(base=BASE, binary_sha256=hashlib.sha256(binary.read_bytes()).hexdigest(),
                head=subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip(),
                machine=platform.platform(), runner=os.getenv("RUNNER_LABEL", "local"),
                smoke=smoke, calibration=[], unscaled=[], points=[],
                cpu=next((line.split(":", 1)[1].strip() for line in Path("/proc/cpuinfo").read_text().splitlines()
                          if line.startswith("model name")), platform.machine()) if sys.platform == "linux" else platform.machine())
    print({k: v for k, v in data.items() if k != "points"}, flush=True)
    prefix = "smoke-" if smoke else ""
    output = args.out / (prefix + "diff.json")
    def save() -> None:
        output.write_text(json.dumps(data, indent=2) + "\n")

    def check(model: Model) -> None:
        rows = [pair(binary, model, w) for w in (1, 4)]
        for field in ("sites", "answer"):
            if rows[0][field] != rows[1][field]:
                raise ValueError(f"{model.name} worker disagreement: {field}")
        data["points"].extend(rows)
        save()

    for model in models:
        check(model)
    if args.mode == "diff":
        return
    # Keep the exactness artifact. Its searches are the single warm-up per arm.
    output = args.out / (prefix + "time.json")
    if not smoke:
        heavy = sorted(data["points"][::2], key=lambda r: sum(r["sites"].values()), reverse=True)[:2]
        by_name = {m.name: m for m in models}
        for row in heavy:
            scaled = calibrate(binary, by_name[row["name"]], data)
            save()
            if scaled:
                check(scaled)
                models.append(scaled)
    by_name = {m.name: m for m in models}
    for row in data["points"]:
        measure(binary, by_name[row["name"]], row)
        save()
    from report import render
    render(data, output)
    if data["unscaled"]:
        raise RuntimeError(f"no 30–120s scaled size for {data['unscaled']}")


if __name__ == "__main__":
    main()
