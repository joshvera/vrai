"""Exercise the experimental job boundaries without compiling Rust."""

import argparse
from pathlib import Path
import subprocess
import tarfile
import unittest

import binding as b
import hosted


@unittest.skipUnless(__name__ == "__main__", "use the test-hosted recipe with two clean checkouts")
class HostedTests(unittest.TestCase):
    def test_git_version_and_separate_roots(self) -> None:
        head = hosted.git(pilot, "rev-parse", "HEAD")
        info = hosted.context(base, pilot, head)
        self.assertEqual(info["short"], b.BASE[:12])
        with self.assertRaisesRegex(ValueError, "checkout revision"):
            hosted.context(base, pilot, b.BASE)
        with self.assertRaisesRegex(ValueError, "separate checkouts"):
            hosted.context(base, base, b.BASE)
        with self.assertRaisesRegex(ValueError, "checkout root"):
            hosted.context(base / "spock", pilot, head)

    def test_missing_pins_stop_before_capture(self) -> None:
        root = scratch / "incomplete run"
        (root / "evidence").mkdir(parents=True)
        (root / "reference").mkdir()
        result = subprocess.run(["just", "reproduce", root], capture_output=True)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("missing or indirect build.json", (root / "evidence/tests.log").read_text())
        self.assertFalse((root / "evidence/capture").exists())
        self.assertFalse((root / "reference/receipt.json").exists())

    def test_separate_archives_even_on_partial_failure(self) -> None:
        root = scratch / "partial"
        for path in ("reference/context.json", "evidence/build.log", "cargo/ignored", "target/ignored"):
            file = root / path
            file.parent.mkdir(parents=True)
            file.write_text(path)
        hosted.pack(root)
        for name, filename in (("reference", "context.json"), ("evidence", "build.log")):
            with tarfile.open(root / f"{name}.tar") as archive:
                self.assertEqual(archive.getnames(), [f"{name}/{filename}"])
        with self.assertRaises(FileExistsError):
            hosted.pack(root)

    def test_indirect_artifacts_refused(self) -> None:
        root = scratch / "indirect"
        (root / "reference").mkdir(parents=True)
        (root / "evidence").mkdir()
        (root / "evidence/link").symlink_to(root / "reference", target_is_directory=True)
        with self.assertRaisesRegex(ValueError, "indirect artifact"):
            hosted.pack(root)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(allow_abbrev=False)
    parser.add_argument("--experimental", action="store_true", required=True)
    for name in ("base", "pilot", "scratch"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    base, pilot, scratch = args.base, args.pilot, args.scratch
    scratch.mkdir(mode=0o700)
    unittest.main(argv=["test_hosted"], verbosity=2)
