"""Enforce the workload boundary inside the transient service, before provisioning."""
import os
from pathlib import Path
import re
import sys

MAX_BYTES = 12 * 1024**3


EXPECTED = {
    "GITHUB_ACTIONS": "true", "RUNNER_ENVIRONMENT": "github-hosted",
    "GITHUB_REPOSITORY": "joshvera/vrai", "GITHUB_EVENT_NAME": "workflow_dispatch",
    "GITHUB_REF": "refs/heads/main", "GITHUB_REF_PROTECTED": "true",
}


def dispatch(env):
    if any(env.get(key) != value for key, value in EXPECTED.items()):
        raise RuntimeError("expected a protected main manual run")
    selected = {key: env[key] for key in EXPECTED}
    for key in ("GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT"):
        if not re.fullmatch("[0-9]+", env.get(key, "")):
            raise RuntimeError("missing run identity")
        selected[key] = env[key]
    return selected


def check_limits():
    if (sys.platform != "linux" or os.uname().machine != "x86_64"
            or os.geteuid() == 0 or os.getuid() != os.geteuid()
            or os.getegid() == 0):
        raise RuntimeError("expected an unprivileged hosted Linux x64 process")
    selected = dispatch(os.environ)
    unit = f"veil-v2-{selected['GITHUB_RUN_ID']}-{selected['GITHUB_RUN_ATTEMPT']}.service"
    inspect_group(Path("/proc/self"), Path("/sys/fs/cgroup"), os.getpid(), unit)
    return selected


def inspect_group(proc, hierarchy, pid, unit):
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
            or (group/"memory.max").read_text() != f"{MAX_BYTES}\n"
            or (group/"memory.swap.max").read_text() != "0\n"):
        raise RuntimeError("wrong cgroup membership or memory limits")
