"""Check workflow concurrency and keep credentials out of Actions logs."""

import base64
import json
from pathlib import Path
import re
import subprocess
import unittest
from urllib.parse import quote

from scan_cache_logs import findings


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


CACHE_VAR = re.compile(r"\b(?:JOG_TOKEN|NX_SELF_HOSTED_REMOTE_CACHE_ACCESS_TOKEN|"
                       r"SCCACHE_WEBDAV_TOKEN|CCACHE_REMOTE_STORAGE|TURBO_TOKEN)\b", re.I)


class WorkflowEnvironment(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.files = workflows()

    def test_supersede_only_lane_pushes_and_pull_requests(self):
        # A PR's ref is refs/pull/N/merge. Only its head identifies the lane.
        # An old rerun must never replace the current head, even while pending.
        lane = ("github.run_attempt == '1' && "
                "(github.event_name == 'push' && github.ref_type == 'branch' || "
                "github.event_name == 'pull_request') && "
                "(startsWith(github.head_ref || github.ref_name, 'codex/') || "
                "startsWith(github.head_ref || github.ref_name, 'claude/'))")
        for path, doc in self.files.items():
            events = doc.get("on", doc.get("true", {}))
            if isinstance(events, str):
                events = [events]
            if not {"push", "pull_request"}.intersection(events) and "concurrency" not in doc:
                continue
            with self.subTest(path=path):
                self.assertIn("concurrency", doc, "missing workflow concurrency group")
                # Reusable workflows inherit the caller's github.workflow. Include
                # the file stem so Gate and its callees cannot cancel each other.
                # Even with cancellation off, GitHub replaces pending runs in a
                # shared group. Give each protected run its own group.
                group = (Path(path).stem + "-${{ github.workflow }}-${{ github.ref }}-${{ "
                         + lane + " && 'first' || format('{0}-{1}', github.run_id, github.run_attempt) }}")
                self.assertEqual(doc["concurrency"], {
                    "group": group,
                    "cancel-in-progress": "${{ " + lane + " }}",
                })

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
                    # No cache client is configured. Only the mask script may
                    # reference the cache variables, never interpolate a secret.
                    checked = dict(step)
                    if index == 1 and step.get("name") == "Mask runner cache credentials":
                        checked.pop("env")
                        if "secrets." not in step["run"]:
                            checked.pop("run")
                    if CACHE_VAR.search(json.dumps(checked)):
                        self.fail(f"{path}: {job} step {index} exposes a cache variable")
                    for field in ("run", "shell"):
                        if DUMP.search(step.get(field, "")):
                            self.fail(f"{path}: {job} step {index} dumps the environment or traces commands")
                    if re.search(r"\btoJSON\(\s*env\s*\)", json.dumps(step), re.I):
                        self.fail(f"{path}: {job} step {index} serializes the environment")

    def test_mask_first(self):
        scripts = set()
        for path, doc in self.files.items():
            for job, body in doc.get("jobs", {}).items():
                runner = str(body.get("runs-on", ""))
                if "jog" not in runner.lower() and "CI_RUNNER" not in runner:
                    continue  # Hosted-only jobs and calls to reusable workflows.
                first = body["steps"][0]
                if "if" in first or "::add-mask::" not in first.get("run", ""):
                    self.fail(f"{path}: {job} must mask runner credentials before other steps")
                self.assertEqual(first["shell"], "bash")
                self.assertEqual(first["env"], {"JOG_TOKEN": "${{ secrets.JOG_TOKEN }}"})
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

        token = "synthetic+/= %"
        result = subprocess.run(["bash", "-eo", "pipefail", "-c", script],
                                env={**values, "JOG_TOKEN": token}, text=True, capture_output=True, check=True)
        expected = [*values.values(), "fake-ccache", token, "Bearer " + token,
                    "Authorization: Bearer " + token, base64.b64encode(token.encode()).decode(),
                    quote(token, safe=""), "https://example.invalid/|bearer-token=" + token]
        self.assertEqual(result.stderr, "")
        self.assertCountEqual(result.stdout.splitlines(), ["::add-mask::" + v.replace("%", "%25") for v in expected])

    def test_scan_includes_headers_and_unlabelled_tokens(self):
        token = b"jog_" + b"x" * 32
        lines = [b"Current runner: jog-12345678-123456789abc", b"  JOG_TOKEN: ***",
                 b"  SCCACHE_WEBDAV_TOKEN: " + token, b"  CCACHE_REMOTE_STORAGE: https://host|bearer-token=***",
                 b"https://cache/" + token, base64.b64encode(token), b"  TURBO_TOKEN: unexpected",
                 b"c=$" + b"{JOG_TOKEN:i:1}"]
        self.assertEqual(list(findings(lines)), [(3, "SCCACHE_WEBDAV_TOKEN"), (5, "JOG_TOKEN"),
                                                (6, "JOG_TOKEN"), (7, "TURBO_TOKEN")])

    def test_callers_allow_nested_log_scan(self):
        # GitHub validates permissions even for a scan skipped in workflow_call.
        for path, doc in self.files.items():
            for job, body in doc.get("jobs", {}).items():
                target = body.get("uses", "").removeprefix("./")
                if "scan-logs" in self.files.get(target, {}).get("jobs", {}):
                    permissions = body.get("permissions", doc.get("permissions", {}))
                    self.assertEqual(permissions.get("actions"), "read", f"{path}: {job}")

    def test_final_scan_waits_for_every_job(self):
        for path, doc in self.files.items():
            events = doc.get("on", doc.get("true", {}))
            if "jobs" not in doc or set(events) == {"workflow_call"}:
                continue
            jobs = doc["jobs"]
            scan = jobs["scan-logs"]
            self.assertEqual(set(scan["needs"]), set(jobs) - {"scan-logs"}, path)
            self.assertEqual(scan["uses"], "./.github/workflows/cache-log-scan.yml")
            self.assertNotIn("secrets", scan)
