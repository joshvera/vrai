"""Exercise the actual runner setup scripts without downloading packages."""

from pathlib import Path
import re
import subprocess
import textwrap
import unittest


# Only upstream parity runs rustup before apt.
STUBS = """
sudo() { "$@"; }
rustup() { :; }
sleep() { echo "sleep$1"; }
apt-get() {
  echo "$1"
  if [[ $1 == "$fail" && $remaining -gt 0 ]]; then
    remaining=$((remaining - 1))
    return 100
  fi
}
"""


class AptRetry(unittest.TestCase):
    def test_setup_refreshes_lists_and_stops_after_three_attempts(self):
        dockerfile = Path("ci/fragment-image/Dockerfile").read_text()
        # Only run the apt loop, never the image cleanup or toolchain installers.
        setups = {"fragment": dockerfile.split("RUN <<'SETUP'\n", 1)[1].split("\nrm -rf", 1)[0]}
        for name, end in (("spock", "rustup "), ("upstream-parity-018", "rustc ")):
            workflow = Path(f".github/workflows/{name}.yml").read_text()
            script, = [textwrap.dedent(block) for block in
                       re.findall(r"        run: \|\n((?:          .*\n)+)", workflow)
                       if "apt-get install" in block]
            setups[name] = script[:script.index("\n" + end)]
        for name, setup in setups.items():
            for fail, count, expected in (
                ("none", 0, "update install"),
                ("update", 1, "update sleep5 update install"),
                ("install", 2, "update install sleep5 update install sleep10 update install"),
                ("update", 3, "update sleep5 update sleep10 update"),
                ("install", 3, "update install sleep5 update install sleep10 update install"),
            ):
                with self.subTest(workflow=name, fail=fail, count=count):
                    result = subprocess.run(
                        ["/bin/bash", "-eo", "pipefail", "-c", STUBS + setup],
                        env={"PATH": "/nonexistent", "fail": fail, "remaining": str(count)},
                        text=True, capture_output=True, timeout=5)
                    self.assertEqual(result.stdout.splitlines(), expected.split(), result.stderr)
                    self.assertEqual(result.returncode == 0, count < 3, result.stderr)
