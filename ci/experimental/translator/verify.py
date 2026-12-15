"""Experimental scalar translator check. Only fixed, validated summaries leave the VM."""

from __future__ import annotations

from collections.abc import Callable
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
CGROUP = "/system.slice/translator-probe.service"
MEMORY = 12 * 1024**3
ASSET = "https://api.github.com/repos/leanprover/lean4/releases/assets/755416458"
LINUX = "2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb"
INPUTS = "e6f6dad178fc99ebc97c82515806b6f6286efffc19913cb5479464538156b4a3"
WITNESS = "d51ea61dcdc46f460bfaad7dafb46462c3cdb02e324e28a08fd980d94c714c23"
CONTROL = (
    "CONTROL PASS graph round-trip, inventory, AST, baseline, request, key, predicate, "
    "index, model, acceptance and identity errors, projected model\n"
)
RUNTIME = (
    "OBSERVED decoded demo S::safe recorded 0:450..457 declaration 0:279..283 index 0 full model equal\n"
    "OBSERVED literal same checks and controls\n"
    "OBSERVED REJECT S::allowed request and unrecorded S::safe despite textual fallback\n"
)
# Text hints only. Never publish command output, status numbers or paths on failure.
KERNEL_HINTS = {
    "kernel_timeout_text": (b"(deterministic) timeout", b"(kernel) deterministic timeout"),
    "kernel_depth_text": (b"maximum recursion depth has been reached", b"(kernel) deep recursion detected"),
    "kernel_memory_text": (b"(kernel) excessive memory consumption detected",),
    "kernel_rfl_text": (b"Tactic `rfl` failed",),
}
OUTER_CONTROLS = "'Probe273.outerControls' does not depend on any axioms\n"
OUTER_HINTS = {
    "kernel_rfl_outer_ok": "DIAGNOSTIC outer ok by reflexivity\n",
    "kernel_rfl_outer_rfl_text": "DIAGNOSTIC outer rfl error text\n",
}
AFTER_CURL = "compiler_after_curl"
PHASES = (
    "limits",
    "inputs",
    "compiler",
    "imports",
    "controls",
    "runtime",
    "runtime_limits",
    "kernel",
    *KERNEL_HINTS,
    "kernel_signal",
    "kernel_exit",
    "kernel_io",
    "kernel_decode",
    "kernel_report",
    "kernel_record",
    "final_limits",
    "complete",
)


def require(ok: bool) -> None:
    if not ok:
        raise ValueError("verification failed")


def check_limits(uid: int, status: str, membership: str, mounts: str, group: Path) -> None:
    fields = dict(line.split(":", 1) for line in status.splitlines())
    require(uid > 0 and fields["NoNewPrivs"].strip() == "1" and int(fields["CapEff"], 16) == 0)
    require(membership.splitlines() == [f"0::{CGROUP}"])
    require(
        any(line.split()[4] == "/sys/fs/cgroup" and " - cgroup2 " in line for line in mounts.splitlines())
    )
    for filename, expected in [("memory.max", MEMORY), ("memory.swap.max", 0), ("memory.swap.current", 0)]:
        require((group / filename).read_text().strip() == str(expected))
    events = dict(line.split() for line in (group / "memory.events").read_text().splitlines())
    require(events["oom"] == events["oom_kill"] == "0")


def verify_service() -> None:
    proc = Path("/proc/self")
    group = Path("/sys/fs/cgroup" + CGROUP)
    check_limits(
        os.geteuid(),
        (proc / "status").read_text(),
        (proc / "cgroup").read_text(),
        (proc / "mountinfo").read_text(),
        group,
    )
    require(str(os.getpid()) in (group / "cgroup.procs").read_text().splitlines())
    require(not os.access(group / "cgroup.procs", os.W_OK))


def pinned(data: bytes, expected: str) -> bytes:
    require(hashlib.sha256(data).hexdigest() == expected)
    return data


def source(path: str) -> bytes:
    return subprocess.check_output(["git", "-C", ROOT, "cat-file", "blob", "HEAD:formal/" + path])


def prepare(work: Path) -> list[str]:
    manifest = pinned((HERE / "inputs.sha256").read_bytes(), INPUTS)
    for line in manifest.decode().splitlines():
        digest, name = line.split("  ")
        path = ROOT / name
        require(path.resolve() == path and path.is_file())
        with (work / path.name).open("xb") as target:
            target.write(pinned(path.read_bytes(), digest))
    require(source("Pipeline/lean-toolchain").strip() == b"leanprover/lean4:v4.36.0")
    witness = pinned(source("Pipeline/Pipeline/Witness.lean"), WITNESS)
    require((work / "Subject.lean").read_bytes().splitlines()[3:45] == witness.splitlines()[1:43])
    stems = []
    for row in (work / "modules.tsv").read_text().splitlines():
        name, digest = row.split("\t")
        package, stem = name.split(".")[0], name.replace(".", "/")
        data = pinned(source(f"{package}/{stem}.lean"), digest)
        path = work / (stem + ".lean")
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data)
        stems.append(stem)
    require(len(set(stems)) == len(stems) == 139)
    return stems


def provision(work: Path) -> Path:
    archive = work / "lean.tar.zst"
    subprocess.run(
        [
            "curl",
            "-q",
            "-fsSL",
            "--proto",
            "=https",
            "--proto-redir",
            "=https",
            "--max-time",
            "300",
            "--retry",
            "2",
            "-H",
            "Accept: application/octet-stream",
            ASSET,
            "-o",
            archive,
        ],
        check=True,
    )
    begin(work, AFTER_CURL)
    with archive.open("rb") as stream:
        require(hashlib.file_digest(stream, "sha256").hexdigest() == LINUX)
    subprocess.run(
        ["tar", "--zstd", "--no-same-owner", "--no-same-permissions", "-xf", archive], cwd=work, check=True
    )
    lean = work / "lean-4.36.0-linux/bin/lean"
    require(
        subprocess.check_output([lean, "--githash"]).strip() == b"611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"
    )
    require(subprocess.check_output([lean, "--version"]).startswith(b"Lean (version 4.36.0,"))
    return lean


def check_axioms(text: str, names: tuple[str, ...]) -> None:
    lines = text.splitlines()
    require(len(lines) == len(names) and text == "\n".join(lines) + "\n")
    for line, name in zip(lines, names, strict=True):
        if line == f"'{name}' does not depend on any axioms":
            continue
        match = re.fullmatch(rf"'{re.escape(name)}' depends on axioms: \[([a-zA-Z., ]+)\]", line)
        require(
            match is not None and set(match[1].split(", ")) <= {"propext", "Classical.choice", "Quot.sound"}
        )


def begin(work: Path, phase: str) -> None:
    (work / "next").write_text(phase)
    (work / "next").replace(work / "phase")


def kernel_failure(error: subprocess.CalledProcessError | OSError | UnicodeDecodeError) -> str:
    if isinstance(error, OSError):
        return "kernel_io"
    if isinstance(error, UnicodeDecodeError):
        return "kernel_decode"
    if error.returncode < 0:
        return "kernel_signal"
    prefix = (error.output or b"")[:8192]
    match = re.search(rb"(?m)^Kernel\.lean:[0-9]+:[0-9]+: error(?:\([^\r\n)]*\))?: ([^\r\n]*)", prefix)
    if match:
        for phase, hints in KERNEL_HINTS.items():
            if match[1].startswith(hints):
                return phase
    return "kernel_exit"


def check_results(work: Path, invoke: Callable[..., str]) -> None:
    def checked(phase: str, checkpoint: str, *args: str) -> str:
        begin(work, phase)
        try:
            return invoke(*args)
        except (subprocess.CalledProcessError, OSError, UnicodeDecodeError) as error:
            if phase == "kernel":
                phase = kernel_failure(error)
            raise
        finally:
            # A failed command may itself have exhausted the service budget.
            begin(work, checkpoint)
            verify_service()
            begin(work, phase)

    def diagnose_outer() -> None:
        # Both checks run in the same bounded service. Keep the original failure on interruption.
        try:
            report = checked("kernel_rfl_text", "final_limits", "Outer.lean")
        except subprocess.CalledProcessError as error:
            # Look one byte beyond the header limit so a truncated word cannot look complete.
            limit = 8192
            match = re.match(
                re.escape(OUTER_CONTROLS.encode())
                + rb"Outer\.lean:[0-9]+:[0-9]+: error(?:\([^\r\n)]*\))?: Tactic `rfl` failed(?=[:\s]|$)",
                (error.output or b"")[: limit + 1],
            )
            if error.returncode > 0 and match and match.end() <= limit:
                begin(work, "kernel_rfl_outer_rfl_text")
        else:
            if report == OUTER_CONTROLS + "'Probe273.outerOk' does not depend on any axioms\n":
                begin(work, "kernel_rfl_outer_ok")

    runtime = checked("runtime", "runtime_limits", "--run", "Runtime.lean")
    require(runtime == RUNTIME)
    (work / "runtime.out").write_text(runtime)
    try:
        kernel = checked("kernel", "final_limits", "Kernel.lean")
    except subprocess.CalledProcessError as error:
        if kernel_failure(error) == "kernel_rfl_text":
            try:
                diagnose_outer()
            except (OSError, ValueError, KeyError, IndexError, subprocess.SubprocessError):
                # A failed service recheck leaves final_limits as the last checkpoint.
                pass
        raise
    begin(work, "kernel_report")
    check_axioms(kernel, ("Probe273.concrete", "Probe273.certified"))
    begin(work, "kernel_record")
    (work / "kernel.out").write_text(kernel)
    begin(work, "complete")


def run(work: Path) -> None:
    verify_service()
    begin(work, "inputs")
    modules = prepare(work)
    begin(work, "compiler")
    lean = provision(work)
    begin(work, "imports")
    lib = work / "lib"
    lib.mkdir()

    def invoke(*args: str) -> str:
        output = subprocess.check_output(
            [lean, "-j1", "-M", "1536", *args],
            cwd=work,
            env=dict(os.environ, LEAN_PATH=str(lib)),
            stderr=subprocess.STDOUT,
        )
        return output.decode()

    for stem in modules + ["Subject", "Graph", "Agreement", "Probe"]:
        obj = lib / (stem + ".olean")
        obj.parent.mkdir(parents=True, exist_ok=True)
        text = invoke("-o", str(obj), stem + ".lean")
        require(obj.is_file() and "sorry" not in text and "error:" not in text)
        if stem == "Subject":
            check_axioms(
                text, ("ReplayE.prefix_ok", "ReplayE.excluded_sound", "ReplayE.sound", "ReplayE.fixed")
            )
        elif stem == "Agreement":
            check_axioms(
                text, ("Probe273.agreement", "Probe273.replay_of_validate", "Probe273.of_projection")
            )

    begin(work, "controls")
    require(invoke("--run", "Controls.lean") == CONTROL)
    check_results(work, invoke)


def summaries(phase: str, success: bool, runtime: str = "", kernel: str = "") -> dict[str, str]:
    diagnostic = OUTER_HINTS.get(phase, "")
    if diagnostic:
        phase = "kernel_rfl_text"
    # A successful curl return still leaves compiler verification incomplete.
    current = "compiler" if phase == AFTER_CURL else phase
    require(current in PHASES and (not success or phase == "complete"))
    passed = PHASES[: PHASES.index(current)]
    setup = "".join(
        f"PASS {name}\n" for name in passed if name in ("inputs", "compiler", "imports", "controls")
    )
    runtime_confirmed = "runtime_limits" in passed
    if runtime_confirmed:
        require(runtime == RUNTIME)
    if success:
        check_axioms(kernel, ("Probe273.concrete", "Probe273.certified"))
        setup += "PASS limits\nVerified cgroup v2 memory.max=12884901888 memory.swap.max=0\n"
    else:
        setup += "INCOMPLETE service exit\n" if phase == "complete" else f"INCOMPLETE {phase}\n"
    return {
        "setup.log": setup,
        "runtime.log": runtime if runtime_confirmed else "Runtime observation unconfirmed\n",
        "kernel.log": (
            "PASS concrete and certified on the literal graph\n" + kernel
            if success
            else "Kernel proof unconfirmed\n" + diagnostic
        ),
    }


def evidence(temp: Path, outcome: str) -> None:
    require(outcome in {"success", "failure", "cancelled", "skipped"})
    work = temp / "translator-work"
    require(not work.is_symlink())

    def read(name: str) -> str:
        path = work / name
        require(not path.is_symlink())
        if not path.exists():
            return ""
        require(path.is_file() and path.stat().st_size <= 1024)
        return path.read_bytes().decode("ascii")

    logs = summaries(
        read("phase") or "limits", outcome == "success", read("runtime.out"), read("kernel.out")
    )
    public = temp / "translator-public"
    public.mkdir()
    for name, text in logs.items():
        (public / name).write_text(text)
        print(text, end="")


if __name__ == "__main__":
    try:
        if sys.argv[1] == "run":
            run(Path(sys.argv[2]))
        elif sys.argv[1] == "evidence":
            evidence(Path(sys.argv[2]), sys.argv[3])
        else:
            sys.exit(1)
    except (OSError, ValueError, KeyError, IndexError, subprocess.SubprocessError):
        sys.exit("Translator verification incomplete")
