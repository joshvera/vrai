"""Exercise the real offline inventory with independently displaced release tags."""
import os
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

from inventory import MIRROR, TARGET, git


class ReleaseBoundaries(unittest.TestCase):
    def test_displaced_tag_fails_before_any_report(self) -> None:
        # Each substitute is an ancestor of TARGET with the expected package version.
        substitutes = {
            "v0.16.0": "a4aed4497ba580ec5332b5125dbb369feae70e96",
            "v0.17.0": "5ef8e53d5a62a98577a42c950f82ab8c3dc313d9",
        }
        for tag, wrong in substitutes.items():
            with self.subTest(tag=tag), tempfile.TemporaryDirectory() as tmp:
                mirror = Path(tmp) / MIRROR.relative_to(Path.home())
                mirror.mkdir(parents=True)
                git(mirror, "init", "--bare", "--initial-branch=main")
                shutil.copytree(MIRROR / "objects", mirror / "objects", dirs_exist_ok=True)
                git(mirror, "branch", "main", TARGET)
                for name in substitutes:
                    commit = wrong if name == tag else git(
                        MIRROR, "rev-parse", f"refs/tags/{name}^{{commit}}"
                    )
                    git(mirror, "-c", "user.name=Fixture", "-c", "user.email=test@example.invalid",
                        "tag", "-a", name, "-m", name, commit)

                for mode in ("summary", "detail"):
                    with self.subTest(mode=mode):
                        result = subprocess.run(
                            [sys.executable, str(Path(__file__).with_name("inventory.py")), mode],
                            env={**os.environ, "HOME": tmp}, capture_output=True, text=True,
                        )
                        self.assertNotEqual(result.returncode, 0, f"accepted {tag} at {wrong}")
                        self.assertEqual(result.stdout, "")
                        self.assertIn(tag, result.stderr)
                        self.assertIn(wrong, result.stderr)


if __name__ == "__main__":
    unittest.main()
