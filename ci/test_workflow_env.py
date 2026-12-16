"""Keep credentials out of workflow and composite-action logs."""

import json
from pathlib import Path
import re
import subprocess
import unittest


# Check the parsed scripts, including quoted, folded and anchored steps. Ruby's
# standard library ships with the Ubuntu runner and needs no package install.
def workflows():
    paths = sorted(Path(".github/workflows").glob("*.y*ml"))
    paths += sorted(Path(".github/actions").rglob("action.y*ml"))
    return json.loads(subprocess.check_output([
        "ruby", "-ryaml", "-rjson", "-e",
        "puts JSON.generate(ARGV.to_h { |p| [p, YAML.safe_load(File.read(p), aliases: true)] })",
        *paths,
    ]))


# Flag common dumps and tracing, without banning env as a command launcher
# or individual variable lookups. Never include the offending script in errors.
DUMP = re.compile(r"""
    (?:^|[;&|(`])\s*(?:/usr/bin/)?(?:
        printenv\b | (?:set|(?:env|export|declare|typeset)(?:[ \t]+-\w+)*)[ \t]*(?:$|[;|&>\x60)]|\#)
        | set\s+(?:-\w*x\w*|-o\s+xtrace)\b
    )
    | \btoJSON\(\s*env\s*\)
    | \bos\.environ\b(?!\s*(?:\[|\.get\b))
    | \bprocess\.env\b(?!\s*[.\[])
    | \b(?:bash|sh)\s+-\w*x\w*\b
""", re.MULTILINE | re.IGNORECASE | re.VERBOSE)


class WorkflowEnvironment(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.files = workflows()

    def test_dump_examples(self):
        for script in ("env", "env | sort", "true && printenv", "export -p", "set",
                       "set -euxo pipefail", "echo \"$(env)\"", "print(os.environ)",
                       "console.log(process.env)", "${{ toJSON(env) }}"):
            self.assertRegex(script, DUMP)
        for script in ("lake env lean", "env LC_ALL=C sort", "set -euo pipefail\ntrue", "set -C",
                       "os.environ['NAME']", "os.environ.get('NAME')", "process.env.NAME"):
            self.assertNotRegex(script, DUMP)

    def test_no_environment_dumps(self):
        for path, doc in self.files.items():
            jobs = doc.get("jobs", {"composite": doc.get("runs", {})})
            for job, body in jobs.items():
                for index, step in enumerate(body.get("steps", []), 1):
                    for field in ("run", "shell"):
                        if DUMP.search(step.get(field, "")):
                            self.fail(f"{path}: {job} step {index} dumps the environment or traces commands")
                    if re.search(r"\btoJSON\(\s*env\s*\)", json.dumps(step), re.I):
                        self.fail(f"{path}: {job} step {index} serializes the environment")

    def test_jog_setup_requires_explicit_opt_in(self):
        # A mask in a workflow step cannot redact an earlier runner hook.
        for path, doc in self.files.items():
            for job, body in doc.get("jobs", {}).items():
                runner = str(body.get("runs-on", ""))
                if "jog" in runner.lower() or "CI_RUNNER" in runner:
                    self.assertTrue(runner.startswith("${{ vars.JOG_CACHE_SAFE == 'true' && (")
                                    and runner.endswith(") || 'ubuntu-latest' }}"), f"{path}: {job}")

    def test_mask_first(self):
        scripts = set()
        for path, doc in self.files.items():
            for job, body in doc.get("jobs", {}).items():
                if "runs-on" not in body:
                    continue  # Reusable workflow call. Check the actual jobs in the callee.
                first = body["steps"][0]
                if "if" in first or "::add-mask::" not in first.get("run", ""):
                    self.fail(f"{path}: {job} must mask runner credentials before other steps")
                self.assertEqual(first["shell"], "bash")
                if "working-directory" in body.get("defaults", {}).get("run", {}):
                    self.assertEqual(first.get("working-directory"), ".")
                scripts.add(first["run"])
        self.assertEqual(len(scripts), 1, "use the same mask script across workflows")
        script, = scripts
        values = {"NX_SELF_HOSTED_REMOTE_CACHE_ACCESS_TOKEN": "fake-nx",
                  "TURBO_TOKEN": "fake-turbo", "SCCACHE_WEBDAV_TOKEN": "fake-sccache",
                  "CCACHE_REMOTE_STORAGE": "https://example.invalid/|bearer-token=fake-ccache"}
        for env, expected in (({}, set()), (values, {*values.values(), "fake-ccache"}),
                              ({"TURBO_TOKEN": "a%0A\r\nb"}, {"a%250A%0D%0Ab"})):
            result = subprocess.run(["bash", "-eo", "pipefail", "-c", script], env=env,
                                    text=True, capture_output=True, check=True)
            self.assertEqual(result.stderr, "")
            self.assertCountEqual(result.stdout.splitlines(), ["::add-mask::" + v for v in expected])
