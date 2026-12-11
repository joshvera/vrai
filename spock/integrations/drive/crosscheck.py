#!/usr/bin/env python3
"""Same seed, same run: drives the write-behind cache from Rust, Python, TypeScript and Ruby
with SPOCK_DRIVE_DUMP set, and checks that every seed's trace is the same in all four (the
same inputs, refusals and observations). Run from anywhere, with SPOCK_BIN set to a spock
build that answers the session's `inputs` request, and CARGO to how to run cargo.

    SPOCK_BIN=target/release/spock python3 integrations/drive/crosscheck.py
"""

import json
import os
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
# How to run cargo, as `cargo +1.97`.
CARGO = os.environ.get("CARGO", "cargo").split()

# One conforming drive per model and language, picked by test name.
TESTS = {
    "background": {
        "rust": [*CARGO, "test", "-q", "-p", "spock_trace", "--test", "drive_cache",
                 "write_backs_on_its_own_match_hidden_steps"],
        "python": ["python3", "-m", "pytest", "-q", "-p", "no:cacheprovider",
                   "-k", "write_backs_on_its_own"],
        "typescript": ["node", "--test", "--test-name-pattern", "on its own", "cache.test.ts"],
        "ruby": ["ruby", "test_cache.rb", "-n", "test_write_backs_on_its_own_match_hidden_steps"],
    },
    "hook": {
        "rust": [*CARGO, "test", "-q", "-p", "spock_trace", "--test", "drive_cache",
                 "write_backs_on_flush_match_the_hook"],
        "python": ["python3", "-m", "pytest", "-q", "-p", "no:cacheprovider", "-k", "on_flush"],
        "typescript": ["node", "--test", "--test-name-pattern", "on flush", "cache.test.ts"],
        "ruby": ["ruby", "test_cache.rb", "-n", "test_write_backs_on_flush_match_the_hook"],
    },
}
CWD = {"rust": ROOT, "python": HERE / "python", "typescript": HERE / "typescript",
       "ruby": HERE / "ruby"}


def plain(value):
    """Rust's generated types write a map as [[k, v], ..] and Some(v) as {"Some": v}; the
    other adapters write objects and bare values. Both read the same to spock trace."""
    if isinstance(value, list) and all(isinstance(p, list) and len(p) == 2 for p in value):
        return {json.dumps(plain(k)): plain(v) for k, v in value}
    if isinstance(value, dict):
        if set(value) == {"Some"}:
            return plain(value["Some"])
        return {json.dumps(k): plain(v) for k, v in value.items()}
    if value == "None":
        return None
    return value


def main():
    spock = os.environ.get("SPOCK_BIN")
    if not spock:
        sys.exit("set SPOCK_BIN")
    env = dict(os.environ, SPOCK_BIN=str(Path(spock).resolve()))
    bad = 0
    for model, commands in TESTS.items():
        with tempfile.TemporaryDirectory() as tmp:
            for lang, command in commands.items():
                run_env = dict(env, SPOCK_DRIVE_DUMP=str(Path(tmp) / lang))
                done = subprocess.run(command, cwd=CWD[lang], env=run_env,
                                      capture_output=True, text=True)
                if done.returncode != 0:
                    print(done.stdout[-2000:], done.stderr[-2000:])
                    sys.exit(f"{model}: {lang} failed")
            seeds = sorted(p.name for p in (Path(tmp) / "rust").iterdir())
            for seed in seeds:
                traces = {}
                for lang in commands:
                    text = (Path(tmp) / lang / seed).read_text()
                    traces[lang] = [plain(json.loads(line)) for line in text.splitlines()]
                if any(t != traces["rust"] for t in traces.values()):
                    bad += 1
                    print(f"{model} seed {seed}: traces differ")
            print(f"{model}: {len(seeds)} seeds, {len(commands)} languages, "
                  f"{sum(len(l) for l in traces.values()) // len(commands)} lines in the last")
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
