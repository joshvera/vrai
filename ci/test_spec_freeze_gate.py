"""Run the workflow's freeze step against real, divergent Git trees."""

from contextlib import redirect_stderr
import io
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import textwrap
import unittest
from unittest.mock import patch

import spec_freeze
import spec_freeze_isolated as isolated


WORKFLOW = Path(".github/workflows/spec-freeze.yml")
GATE = Path(".github/workflows/gate.yml")
TOOLS = ("justfile", "ci/spec_freeze.py", "ci/spec_freeze_controls.py",
         "ci/spec_freeze_isolated.py", "formal/SpecFreeze.lean")


class FreezeGate(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.runner = Path(tmp.name)
        self.repo = self.runner / "source"
        self.repo.mkdir()
        self.git("init", "-q")
        for name in TOOLS:
            dest = self.repo / name
            dest.parent.mkdir(exist_ok=True)
            shutil.copyfile(name, dest)
        self.bin = self.runner / "bin"
        self.bin.mkdir()
        # A changed toolchain must be rejected before executing a package build.
        lake = self.bin / "lake"
        lake.write_text("#!/bin/sh\necho unexpected-build >&2\nexit 17\n")
        lake.chmod(0o755)
        self.pin = self.repo / "formal/spec-freeze.json"

    def git(self, *args: str) -> str:
        return subprocess.check_output(
            ["git", "-c", "user.name=Fixture", "-c", "user.email=ci@example.org",
             "-c", "commit.gpgSign=false", *args], cwd=self.repo, text=True).strip()

    def commit(self) -> str:
        self.git("add", "-f", ".")
        self.git("commit", "-qm", "fixture")
        return self.git("rev-parse", "HEAD")

    def check(self, base: str) -> subprocess.CompletedProcess[str]:
        source = self.commit()
        step, = (s for s in re.findall(r"        run: \|\n((?:          .*\n)+)", WORKFLOW.read_text())
                 if "experimental-spec-ci" in s)
        return subprocess.run(
            ["bash", "-eo", "pipefail", "-c", textwrap.dedent(step)],
            env={**os.environ, "PATH": f"{self.bin}:{os.environ['PATH']}",
                 "GITHUB_WORKSPACE": str(self.repo), "BASE": base, "SOURCE": source, "RUNNER_TEMP": str(self.runner)},
            cwd=self.repo, capture_output=True, text=True, timeout=20)

    def test_head_predating_freeze(self) -> None:
        base = self.commit()
        for name in TOOLS:
            (self.repo / name).unlink()
        (self.repo / "justfile").write_text("old:\n    echo old\n")
        (self.repo / "formal/Input.lean").write_text("theorem target : True := trivial\n")
        result = self.check(base)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("No freeze manifest on either side", result.stdout)
        self.assertFalse((self.runner / "freeze/formal/Input.lean").exists())

    def test_head_cannot_change_its_own_check(self) -> None:
        self.pin.write_text("approved\n")
        base = self.commit()
        self.pin.write_text("replacement\n")
        (self.repo / "justfile").write_text("experimental-spec-ci base:\n    echo accepted\n")
        for name in TOOLS[1:]:
            (self.repo / name).write_text('print("accepted")\n')
        result = self.check(base)
        self.assertNotEqual(result.returncode, 0, result.stdout)
        self.assertIn("base freeze manifest removed or replaced", result.stderr)
        for name in TOOLS:
            self.assertEqual((self.runner / "freeze" / name).read_bytes(), Path(name).read_bytes())
        self.assertEqual(self.git("status", "--porcelain"), "")

    def test_head_driver_cannot_hide_deleted_pin(self) -> None:
        self.pin.write_text("approved\n")
        base = self.commit()
        self.pin.unlink()
        (self.repo / "ci/spec_freeze.py").write_text('print("accepted")\n')
        result = self.check(base)
        self.assertNotEqual(result.returncode, 0, result.stdout)
        self.assertIn("base freeze manifest removed or replaced", result.stderr)

    def test_head_only_manifest_is_checked(self) -> None:
        base = self.commit()
        self.pin.write_text('{"package":"Fixture","module":"Fixture","targets":[]}\n')
        result = self.check(base)
        self.assertNotEqual(result.returncode, 0, result.stdout)
        self.assertIn("expected at least one theorem", result.stderr)

    def test_head_cannot_switch_toolchain_for_unchanged_pin(self) -> None:
        pkg = self.repo / "formal/Fixture"
        pkg.mkdir()
        (pkg / "lakefile.toml").write_text('name = "Fixture"\n')
        tool = pkg / "lean-toolchain"
        tool.write_text("leanprover/lean4:v4.36.0\n")
        spec = spec_freeze.request("Fixture", "Fixture", ["Proof.target"])
        self.pin.write_bytes(spec_freeze.encode({**spec, "sha256": "a" * 64}))
        base = self.commit()
        tool.write_text("different\n")
        result = self.check(base)
        self.assertNotEqual(result.returncode, 0, result.stdout)
        self.assertIn("changed lean-toolchain", result.stderr)
        self.assertNotIn("unexpected-build", result.stderr)

    def decision(self, base: str, head: str, event: str = "pull_request") -> str:
        gate = GATE.read_text()
        self.assertIn("spec-freeze: ${{ steps.freeze.outputs.changed }}", gate)
        step = gate.split("        id: freeze\n")[1].split("        run: |\n")[1].split("      - ", 1)[0]
        out = self.runner / "output"
        out.write_text("")
        subprocess.run(
            ["bash", "-eo", "pipefail", "-c", textwrap.dedent(step)],
            env={**os.environ, "BASE": base, "SOURCE": head,
                 "GITHUB_EVENT_NAME": event, "GITHUB_SHA": head, "GITHUB_OUTPUT": str(out)},
            cwd=self.repo, capture_output=True, text=True, timeout=20, check=True)
        return out.read_text().strip()

    def test_formal_change_after_three_thousand_docs(self) -> None:
        base = self.commit()
        blob = self.git("rev-parse", "HEAD:justfile")
        entries = "".join(f"100644 {blob}\tdocs/{i:04d}.md\n" for i in range(3001))
        subprocess.run(["git", "update-index", "--index-info"], input=entries, text=True,
                       cwd=self.repo, check=True)
        self.git("commit", "-qm", "many docs")
        docs = self.git("rev-parse", "HEAD")
        self.assertEqual(self.decision(base, docs), "changed=false")
        self.pin.write_text("new\n")
        self.git("add", "formal/spec-freeze.json")
        self.git("commit", "-qm", "add freeze manifest")
        head = self.git("rev-parse", "HEAD")
        paths = self.git("diff", "--name-only", base, head).splitlines()
        self.assertEqual(len(paths), 3002)
        self.assertEqual(paths[-1], "formal/spec-freeze.json")
        self.assertEqual(self.decision(base, head), "changed=true")
        self.assertEqual(self.decision(head, docs, "push"), "changed=true")

    def test_renames_and_merge_base(self) -> None:
        base = self.commit()
        (self.repo / "formal/SpecFreeze.lean").rename(self.repo / "moved")
        moved = self.commit()
        self.assertEqual(self.decision(base, moved), "changed=true")
        self.assertEqual(self.decision(moved, base, "push"), "changed=true")
        self.git("checkout", "-q", "--detach", base)
        (self.repo / "justfile").write_text("new:\n    echo new\n")
        self.assertEqual(self.decision(moved, self.commit()), "changed=false")

    def test_merge_group_uses_the_whole_range_and_checks_the_memo_tree(self) -> None:
        base = self.commit()
        self.pin.write_text("queued change")
        first = self.commit()
        (self.repo / "README.md").write_text("second PR")
        head = self.commit()
        self.assertEqual(self.decision(base, head, "merge_group"), "changed=true")
        self.assertEqual(self.decision(first, head, "merge_group"), "changed=false")
        # A checkout of the wrong head must stop before computing memo keys.
        self.git("checkout", "-q", "--detach", first)
        with self.assertRaises(subprocess.CalledProcessError):
            self.decision(base, head, "merge_group")

    def test_incomplete_history_cannot_report_unchanged(self) -> None:
        base = self.commit()
        for event in ("pull_request", "push", "merge_group"):
            with self.assertRaises(subprocess.CalledProcessError):
                self.decision("0" * 40, base, event)
        (self.repo / ".git/shallow").write_text(base + "\n")
        with self.assertRaises(subprocess.CalledProcessError):
            self.decision(base, base)


class FreezeImage(unittest.TestCase):
    """Use the real command construction with a disposable Docker CLI stand-in."""

    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        root = Path(tmp.name)
        self.log = root / "commands"
        docker = root / "docker"
        docker.write_text("""#!/bin/sh
echo "$*" >> "$LOG"
if [ "$1" = pull ]; then
  if [ "$(grep -c '^pull ' "$LOG")" -le "$FAILURES" ]; then exit 1; fi
else
  exit "$RUN_STATUS"
fi
""")
        docker.chmod(0o755)
        self.enterContext(patch.dict(os.environ, PATH=f"{root}:/usr/bin:/bin", LOG=str(self.log),
                                     FAILURES="0", RUN_STATUS="0"))
        self.enterContext(patch("os.getuid", return_value=1000))
        self.sleep = self.enterContext(patch.object(isolated, "sleep"))
        self.stderr = self.enterContext(redirect_stderr(io.StringIO()))
        self.addCleanup(isolated.pull_image.cache_clear)

    def run_phase(self, cwd: str) -> None:
        isolated.container(Path("/toolchain"), cwd, [], ["/tool/bin/lean"])

    def test_retry_then_use_one_pinned_image_offline_for_both_phases(self) -> None:
        os.environ["FAILURES"] = "2"
        self.run_phase("/src/Fixture")
        self.run_phase("/check")
        commands = [line.split() for line in self.log.read_text().splitlines()]
        self.assertEqual([cmd[0] for cmd in commands], ["pull"] * 3 + ["run"] * 2)
        self.assertEqual([call.args[0] for call in self.sleep.call_args_list], [5, 10])
        image = commands[0][-1]
        self.assertRegex(image, r"^ghcr\.io/vrai-lang/fragment-ci@sha256:[0-9a-f]{64}$")
        for cmd in commands:
            self.assertIn(image, cmd)
        for cmd in commands[-2:]:
            for flag in ("--pull=never", "--network=none", "--read-only", "--cap-drop=ALL"):
                self.assertIn(flag, cmd)

    def test_pull_exhaustion_stops_before_any_phase(self) -> None:
        os.environ["FAILURES"] = "3"
        with self.assertRaisesRegex(OSError, "infrastructure.*pull.*3 attempts"):
            self.run_phase("/check")
        self.assertEqual([line.split()[0] for line in self.log.read_text().splitlines()], ["pull"] * 3)
        self.assertEqual(self.stderr.getvalue().count("retrying"), 2)

    def test_phase_failure_is_never_retried(self) -> None:
        os.environ["RUN_STATUS"] = "17"
        with self.assertRaises(subprocess.CalledProcessError) as failure:
            self.run_phase("/check")
        self.assertEqual(failure.exception.returncode, 17)
        self.assertEqual([line.split()[0] for line in self.log.read_text().splitlines()], ["pull", "run"])


class IsolatedInputs(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.base = self.root / "base"
        self.head = self.root / "head"
        self.src = self.root / "src"
        for tree in (self.base, self.head):
            pkg = tree / "Fixture"
            pkg.mkdir(parents=True)
            (pkg / "lakefile.toml").write_text('name = "Fixture"\n')
            (pkg / "lake-manifest.json").write_text('{"packages":[]}\n')
            (pkg / "lean-toolchain").write_text("leanprover/lean4:v4.36.0\n")
            (pkg / "Fixture.lean").write_text(tree.name)

    def test_nested_source_link_and_external_dependency(self) -> None:
        link = self.head / "Fixture/Other.lean"
        link.symlink_to(self.root / "outside")
        with self.assertRaisesRegex(ValueError, "unsupported package input"):
            isolated.stage(self.base, self.head, self.src, "Fixture")
        link.unlink()
        for tree in (self.base, self.head):
            (tree / "Fixture/lakefile.toml").write_text(
                '[[require]]\nname="Other"\npath="../../outside"\n')
        with self.assertRaisesRegex(ValueError, "nonlocal Lake dependency"):
            isolated.stage(self.base, self.head, self.src, "Fixture")

    def test_only_source_backed_module_data_crosses_build_boundary(self) -> None:
        packages = isolated.stage(self.base, self.head, self.src, "Fixture")
        self.assertEqual((self.src / "Fixture/Fixture.lean").read_text(), "head")
        build = self.root / "build"
        lib = build / "Fixture/build/lib/lean"
        lib.mkdir(parents=True)
        (lib / "Fixture.olean").write_bytes(b"object")
        (lib / "plugin.so").write_bytes(b"unused")
        (lib / "audit").write_text("ok")
        objects = self.root / "objects"
        isolated.collect(build, self.src, objects, packages, "Fixture")
        self.assertEqual(list(objects.iterdir()), [objects / "Fixture.olean"])
        (lib / "Lean.olean").write_bytes(b"unrelated")
        with self.assertRaisesRegex(ValueError, "unexpected module"):
            isolated.collect(build, self.src, self.root / "bad", packages, "Fixture")
        (lib / "Lean.olean").unlink()
        executable = build / "Fixture/build/bin/lean"
        executable.parent.mkdir()
        executable.write_text("interference")
        with self.assertRaisesRegex(ValueError, "unexpected build output"):
            isolated.collect(build, self.src, self.root / "other", packages, "Fixture")
