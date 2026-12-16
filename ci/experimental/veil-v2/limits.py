"""Enforce the workload boundary inside the transient service, before provisioning."""
import os
from pathlib import Path
import re
import sys

MAX_BYTES = 12 * 1024**3
REPLAY_BYTES = 5 * 1024**3


EXPECTED = {
    "GITHUB_ACTIONS": "true", "RUNNER_ENVIRONMENT": "github-hosted",
    "GITHUB_REPOSITORY": "vrai-lang/vrai", "GITHUB_EVENT_NAME": "workflow_dispatch",
    "GITHUB_REF": "refs/heads/main", "GITHUB_REF_PROTECTED": "true",
}


def dispatch(env):
    if any(env.get(key) != value for key, value in EXPECTED.items()):
        raise RuntimeError("expected a protected main manual run")
    return run_identity(env, EXPECTED)


def replay_dispatch(env):
    """Separate admission for the receipt-free experiment only."""
    job = env.get("GITHUB_JOB")
    branch = ("refs/heads/codex/veil-strict-eqdef" if job == "compare"
              else "refs/heads/codex/veil-recovery")
    expected = {key: value for key, value in EXPECTED.items() if key != "GITHUB_REF_PROTECTED"}
    expected.update(GITHUB_REF=branch, VEIL_MODE="source-only")
    head = env.get("GITHUB_SHA", "")
    if (job not in ("inventory", "observer", "compare") or any(env.get(k) != v for k, v in expected.items())
            or not re.fullmatch("[0-9a-f]{40}", head) or env.get("RECOVERY_HEAD") != head):
        raise RuntimeError("expected pinned recovery dispatch")
    return run_identity(env, dict(expected, GITHUB_SHA=head, RECOVERY_HEAD=head, GITHUB_JOB=job))


def run_identity(env, expected):
    selected = dict(expected)
    for key in ("GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT"):
        if not re.fullmatch("[0-9]+", env.get(key, "")):
            raise RuntimeError("missing run identity")
        selected[key] = env[key]
    return selected


def check_limits():
    return check_service(dispatch(os.environ))


def check_replay_limits():
    return check_service(replay_dispatch(os.environ), REPLAY_BYTES)


def check_service(selected, memory_max=MAX_BYTES):
    if (sys.platform != "linux" or os.uname().machine != "x86_64"
            or os.geteuid() == 0 or os.getuid() != os.geteuid()
            or os.getegid() == 0):
        raise RuntimeError("expected an unprivileged hosted Linux x64 process")
    unit = f"veil-v2-{selected['GITHUB_RUN_ID']}-{selected['GITHUB_RUN_ATTEMPT']}.service"
    inspect_group(Path("/proc/self"), Path("/sys/fs/cgroup"), os.getpid(), unit, memory_max)
    return selected


def inspect_group(proc, hierarchy, pid, unit, memory_max=MAX_BYTES):
    status = dict(line.split(":", 1) for line in (proc/"status").read_text().splitlines()
                  if ":" in line)
    if status["NoNewPrivs"].strip() != "1" or any(
            int(status[key], 16) for key in ("CapEff", "CapPrm", "CapAmb", "CapBnd")):
        raise RuntimeError("unexpected process privileges")
    current = (proc/"cgroup").read_text()
    if current != f"0::/system.slice/{unit}\n" or not (hierarchy/"cgroup.controllers").is_file():
        raise RuntimeError("expected unified service cgroup")
    group = hierarchy/"system.slice"/unit
    if (group.resolve(strict=True) != group or (group/"cgroup.type").read_text() != "domain\n"
            or str(pid) not in (group/"cgroup.procs").read_text().splitlines()
            or (group/"memory.max").read_text() != f"{memory_max}\n"
            or (group/"memory.swap.max").read_text() != "0\n"):
        raise RuntimeError("wrong cgroup membership or memory limits")
