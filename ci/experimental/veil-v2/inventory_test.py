"""Offline controls for the experimental parent inventory replay."""
import contextlib
import io
import json
import os
import resource
import subprocess
import tempfile
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import gate
import hosted
import inventory
import limits
import observer_status
import replay

PAIR = ("InteropVeil.ofTrans.eq_def", "InteropVeil.toTrans.eq_def")
LAST = gate.OLD[-1]


def build(names):
    rows = "".join(f"info: InteropVeil.lean:489:0: '{n}' depends on axioms: [propext]\n"
                   for n in names)
    return (rows + "Build completed successfully (1 job).\n").encode()


class Parser(unittest.TestCase):
    def test_exact_source_only_inventories_do_not_change_stock_acceptance(self):
        parent = gate.OLD + PAIR
        candidate = parent + gate.NEW
        source = dict(mode="source-only", argv=["lake", "--no-cache", "build"])
        parsed = gate.source_only_rows(build(parent), 0, "parent", None, **source)
        self.assertEqual(set(parsed), set(parent))
        self.assertEqual(set(gate.source_only_rows(build(candidate), 0, "candidate", parsed, **source)),
                         set(candidate))
        legacy = gate.reports(build(gate.OLD), 0, "parent")
        self.assertEqual(set(gate.reports(build(gate.OLD + gate.NEW), 0, "candidate", legacy)),
                         set(gate.OLD + gate.NEW))
        with self.assertRaisesRegex(ValueError, "wrong candidate roots"):
            gate.reports(build(candidate), 0, "candidate", legacy)
        for stage, names, baseline in [("parent", gate.OLD, None), ("candidate", gate.OLD + gate.NEW, parsed)]:
            with self.subTest(stage=stage), self.assertRaisesRegex(ValueError, "comparison identities"):
                gate.source_only_rows(build(names), 0, stage, baseline, **source)
        with self.assertRaisesRegex(ValueError, "wrong build argv"):
            gate.source_only_rows(build(parent), 0, "parent", None, mode="stock", argv=source["argv"])
        with self.assertRaisesRegex(ValueError, "duplicate row"):
            gate.source_only_rows(build(parent + PAIR[:1]), 0, "parent", None, **source)

    def test_parent_failure_distinguishes_cardinality_and_identity(self):
        self.assertEqual(set(gate.reports(build(gate.OLD), 0, "parent")), set(gate.OLD))
        for names, count in ((gate.OLD + PAIR, 65), (gate.OLD[:-1], 62),
                             (gate.OLD[:-1] + PAIR[:1], 63)):
            with self.subTest(count=count), self.assertRaises(ValueError) as error:
                gate.reports(build(names), 0, "parent")
            self.assertIn(f"expected 63, observed {count}", str(error.exception))
            self.assertEqual(error.exception.missing, set(gate.OLD) - set(names))
            self.assertEqual(error.exception.extra, set(names) - set(gate.OLD))


def snapshot(binding, names, definition=False):
    def row(name, kind):
        parts = name.split(".")
        return dict(query=parts, present=kind is not None, found=parts if kind else None,
                    kind=kind, rendered=name, internal=False)

    kinds = {name: "thmInfo" for name in names}
    if definition:
        kinds[LAST] = "defnInfo"
    members = [dict(kernel=row(n, k), lookup=row(n, k), deps=["propext"])
               for n, k in kinds.items()]
    return dict(case="parent", inputs=binding, version="4.35.0", revision=inventory.REVISION,
                literals=[row(n, kinds.get(n)) for n in gate.OLD], members=members)


def stream(doc):
    header = doc.copy()
    members = header.pop("members")
    end = dict(complete=len(members), inputs=header["inputs"])
    return b"".join((json.dumps(row, separators=(",", ":"))+"\n").encode()
                    for row in (header, *members, end))


def environment():
    return dict(limits.EXPECTED, GITHUB_RUN_ID="1", GITHUB_RUN_ATTEMPT="1",
                GITHUB_REF="refs/heads/codex/veil-recovery", GITHUB_REF_PROTECTED="false",
                GITHUB_JOB="inventory", VEIL_MODE="source-only", RECOVERY_HEAD="a"*40, GITHUB_SHA="a"*40)


def comparison_environment():
    return dict(environment(), GITHUB_JOB="compare", GITHUB_REF="refs/heads/codex/veil-strict-eqdef")


class ObserverStatus(unittest.TestCase):
    def test_pair_requires_successful_observer_job_and_matching_final_markers(self):
        for job, outcome, stage, shape, status in [
            ("inventory", "success", "observed", "pair", 0),
            ("observer", "failure", "observed", "pair", 0),
            ("observer", "success", "result", "pair", 0),
            ("observer", "success", "observed", "exact", 0),
            ("observer", "success", "observed", "pair", 1),
        ]:
            with self.subTest(job=job, outcome=outcome, stage=stage, shape=shape, status=status), \
                    tempfile.TemporaryDirectory() as td:
                work = Path(td).resolve()/"veil-v2-1-1"
                work.mkdir()
                hosted.save(work/"shape.json", shape)
                hosted.save(work/"observation.json", "pair")
                replay.progress(work, stage)
                observer_status.record(work, status, b"")
                env = dict(environment(), GITHUB_JOB=job, RUNNER_TEMP=str(work.parent),
                           REPLAY_OUTCOME=outcome)
                with patch.dict(os.environ, env), contextlib.redirect_stdout(io.StringIO()):
                    self.assertEqual(replay.explain(observer_only=True), 1)
                self.assertFalse((work.parent/"veil-inventory-1-1.json").exists())

    def test_first_error_and_fixed_categories(self):
        for status, raw, expected in [
            (1, b"/tmp/Inventory.lean:1:0: error: unknown module prefix 'X'", "import"),
            (1, b"Inventory.lean:9:31: error: unexpected token 'x'\n"
                b"Inventory.lean:45:2: error: permission denied", "syntax-name"),
            (1, b"Inventory.lean:48:2: error(lean.unknownIdentifier): Unknown identifier",
             "resolution-fold"),
            (1, b"/tmp/Inventory.lean:42:3: error: Invalid field", "resolution-encode"),
            (1, b"Inventory.lean:45:2: error: permission denied", "storage"),
            (1, b"Inventory.lean:5:0: error: missing private directory", "environment"),
            (1, b"\x1b[31mInventory.lean:5:0: error: deterministic timeout\x1b[0m", "heartbeat"),
            (1, b"Inventory.lean:30:4: error: unknown diagnostic", "lean-binding"),
            (1, b"Inventory.lean:53:4: error: unknown diagnostic", "lean-write"),
            (1, b"input file must be contained in root directory", "module-root"),
            (1, b"unrecognized option", "arguments"),
            (1, b"out of memory", "memory"),
            (1, b"Inventory.lean:59:0: error: wrong equation type", "equation-type"),
            (1, b"Inventory.lean:59:0: error: missing structural body", "equation-missing"),
            (1, b"Stack overflow", "stack"),
            (-9, b"out of memory", "signal"),
            (137, b"", "empty"),
            (1, b"X"*1048577, "oversized"),
            (1, b"\xff\n::error::DO_NOT_EMIT", "unclassified"),
        ]:
            with self.subTest(expected=expected):
                self.assertEqual(observer_status.classify(status, raw), expected)
                self.assertIn(expected, observer_status.ERRORS)

    def test_untrusted_markers_and_inconsistent_success_fail_closed(self):
        for status, category, stage, expected in [
            ("1", "DO_NOT_EMIT\n::error::x", "exit", "exit=1 class=invalid"),
            ("-9", "memory", "exit", "exit=-9 class=invalid"),
            ("1", "signal", "exit", "exit=1 class=invalid"),
            ("1", "memory", "result", "exit=1 class=invalid"),
            ("999", "memory", "exit", "exit=unavailable class=invalid"),
            ("1\n::warning::x", "memory", "exit", "exit=unavailable class=invalid"),
            ("0", "memory", "result", "exit=0 class=invalid"),
        ]:
            with self.subTest(status=status, stage=stage), tempfile.TemporaryDirectory() as td:
                work = Path(td).resolve()/"veil-v2-1-1"
                work.mkdir()
                hosted.save(work/"observer-exit.json", status)
                hosted.save(work/"observer-error.json", category)
                replay.progress(work, stage)
                outcome = "success" if stage == "result" else "failure"
                if stage == "result":
                    hosted.save(work/"shape.json", "exact")
                    hosted.save(work/"observation.json", "exact")
                env = dict(environment(), RUNNER_TEMP=str(work.parent), REPLAY_OUTCOME=outcome)
                out = io.StringIO()
                with patch.dict(os.environ, env), contextlib.redirect_stdout(out):
                    self.assertEqual(replay.explain(observer_only=True), 1)
                self.assertEqual(out.getvalue(), expected + "\n")


class Inventory(unittest.TestCase):
    def test_stderr_tail_is_bounded_and_excludes_linked_or_unrecognized_text(self):
        with tempfile.TemporaryDirectory() as td:
            work = Path(td).resolve()
            log = work/"service.stderr"
            self.assertEqual(replay.stderr_tail(work), ["[unavailable]"])
            log.write_bytes(b"Veil stage=build\n" + b"X"*4096 + b"Veil stage=module\n"
                            + b"Veil stage=footer\n" + b"::warning::private\n"*20)
            self.assertEqual(replay.stderr_tail(work), ["Veil stage=footer", "[redacted]"])
            log.write_bytes(b"Veil stage=build\n"*100)
            self.assertEqual(replay.stderr_tail(work), ["Veil stage=build"]*6)
            os.link(log, work/"alias")
            self.assertEqual(replay.stderr_tail(work), ["[unavailable]"])
            log.rename(work/"original")
            log.symlink_to(work/"original")
            self.assertEqual(replay.stderr_tail(work), ["[unavailable]"])

    def test_only_complete_bound_streams_can_confirm_a_pair(self):
        data = build(gate.OLD + PAIR)
        inputs = dict(mode="source-only", argv=["lake", "--no-cache", "build"],
                      build=gate.digest(data))
        binding = gate.inventory_digest(inputs)
        doc = snapshot(binding, (*PAIR, *reversed(gate.OLD)))
        raw = stream(doc)
        self.assertEqual(inventory.compare(data, raw, inputs), "pair")
        rows = raw.splitlines(keepends=True)
        for bad in (raw[:-1], b"".join(rows[:-1]), b"".join(rows[:1]+rows[2:]),
                    raw+rows[-1], raw+rows[1], raw+b"\n", rows[0]+raw,
                    raw.replace(b'"complete":65', b'"complete":64'),
                    raw.replace(b'"complete":65', b'"complete":true'),
                    raw.replace(b'"complete":65', b'"complete":65,"complete":65'),
                    raw[:-len(rows[-1])]+rows[-1].replace(binding.encode(), b"stale"),
                    b" "*1048576+raw):
            self.assertRaises(ValueError, inventory.compare, data, bad, inputs)

    def test_strict_dispatch_is_confined_to_pinned_source_only_comparison(self):
        env = comparison_environment()
        limits.replay_dispatch(env)
        self.assertRaises(RuntimeError, limits.dispatch, env)
        for key, bad in [("GITHUB_REF", environment()["GITHUB_REF"]), ("GITHUB_REF", "refs/heads/main"),
                         ("VEIL_MODE", "stock"), ("GITHUB_JOB", "observer"), ("GITHUB_JOB", "inventory"),
                         ("GITHUB_JOB", "verify"), ("RECOVERY_HEAD", "b"*40)]:
            with self.subTest(key=key, bad=bad):
                self.assertRaises(RuntimeError, limits.replay_dispatch, {**env, key: bad})

    def test_replay_cannot_verify_or_relabel_a_dispatch(self):
        env = environment()
        limits.replay_dispatch(env)
        self.assertRaises(RuntimeError, limits.dispatch, env)
        for key, bad in [("GITHUB_REF", "refs/heads/main"), ("VEIL_MODE", "stock"),
                         ("GITHUB_JOB", "verify"), ("GITHUB_SHA", "b"*40), ("RECOVERY_HEAD", ""),
                         ("GITHUB_REPOSITORY", "other/repo"), ("GITHUB_EVENT_NAME", "push")]:
            with self.subTest(key=key):
                self.assertRaises(RuntimeError, limits.replay_dispatch, {**env, key: bad})

    def test_freshness_identity_and_dependency_refusals(self):
        data = build(gate.OLD)
        inputs = dict(mode="source-only", argv=["lake", "--no-cache", "build"],
                      build=gate.digest(data))
        for case in ("stale", "literal", "kind", "dotted", "duplicate", "vc", "lookup",
                     "digest", "stock", "invented"):
            with self.subTest(case=case):
                doc = snapshot(gate.inventory_digest(inputs), gate.OLD)
                record = inputs.copy()
                if case == "stale":
                    doc["inputs"] = "0"*64
                if case == "literal":
                    doc["literals"].pop()
                if case == "kind":
                    doc["literals"][-1]["kind"] = "defnInfo"
                if case == "dotted":
                    for key in ("kernel", "lookup"):
                        doc["members"][-1][key].update(query=[LAST], found=[LAST])
                if case == "duplicate":
                    doc["members"].append(doc["members"][0])
                if case == "vc":
                    doc["members"][-1]["deps"] = ["solverVC"]
                if case == "lookup":
                    doc["members"][0]["lookup"]["kind"] = "defnInfo"
                if case == "digest":
                    record["build"] = "0"*64
                if case == "stock":
                    record["argv"] = ["lake", "build"]
                    doc["inputs"] = gate.inventory_digest(record)
                if case == "invented":
                    doc["literals"][-1]["present"] = False
                self.assertRaises(ValueError, inventory.compare, data, stream(doc), record)

    def test_early_parse_refusals_take_precedence(self):
        for raw, reason in [(build(gate.OLD + PAIR + PAIR), "duplicate row"),
                            (build(gate.OLD + PAIR).replace(b"propext", b"solverVC"), "unexpected axioms"),
                            (build(gate.OLD + PAIR).replace(b"info: ", b"info: dep/"), "origin")]:
            with self.subTest(reason=reason):
                self.assertRaisesRegex(ValueError, reason, replay.shape, raw)

    def test_storage_refuses_reused_linked_and_oversized_snapshots(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td).resolve()
            observer = root/"observer"
            observer.mkdir()
            original = observer.lstat()
            path = observer/"observer.jsonl"
            path.write_bytes(b"{}")
            path.chmod(0o600)
            os.link(path, root/"alias")
            self.assertRaises(ValueError, replay.snapshot, observer, original)
            observer.rename(root/"old")
            observer.mkdir()
            path.write_bytes(b"x"*1048577)
            path.chmod(0o600)
            self.assertRaises(ValueError, replay.snapshot, observer, original)
            self.assertRaises(ValueError, replay.snapshot, observer, observer.lstat())

    def test_private_outputs_are_not_summary_text(self):
        with tempfile.TemporaryDirectory() as td:
            work = Path(td).resolve()/"veil-v2-1-1"
            work.mkdir()
            hosted.save(work/"shape.json", "other")
            hosted.save(work/"observation.json", "DO_NOT_EMIT")
            out = io.StringIO()
            env = dict(environment(), RUNNER_TEMP=str(work.parent), REPLAY_OUTCOME="failure")
            with patch.dict(os.environ, env), contextlib.redirect_stdout(out):
                self.assertEqual(replay.explain(), 1)
            self.assertNotIn("DO_NOT_EMIT", out.getvalue())
            self.assertIn("::error::", out.getvalue())

    def test_pair_refusal_survives_absent_or_untrusted_followup(self):
        for bad in ("missing", "malformed", "inconsistent", "success", "interrupted"):
            with self.subTest(case=bad), tempfile.TemporaryDirectory() as td:
                work = Path(td).resolve()/"veil-v2-1-1"
                work.mkdir()
                hosted.save(work/"shape.json", replay.shape(build(gate.OLD + PAIR)))
                if bad == "malformed":
                    (work/"observation.json").write_bytes(b"DO_NOT_EMIT")
                    hosted.save(work/"progress.json", "DO_NOT_EMIT")
                if bad == "inconsistent":
                    hosted.save(work/"observation.json", "absent")
                    hosted.save(work/"progress.json", "result")
                if bad in ("success", "interrupted"):
                    hosted.save(work/"observation.json", "pair")
                    hosted.save(work/"progress.json", "result" if bad == "success" else "invoke")
                out = io.StringIO()
                outcome = "success" if bad == "success" else "failure"
                env = dict(environment(), RUNNER_TEMP=str(work.parent), REPLAY_OUTCOME=outcome)
                with patch.dict(os.environ, env), contextlib.redirect_stdout(out):
                    self.assertEqual(replay.explain(), 1)
                text = out.getvalue()
                self.assertIn("::error::Parent inventory refused. Expected 63, observed 65", text)
                self.assertIn("predicted equation pair", text)
                self.assertIn("no valid independent result", text)
                self.assertNotIn("DO_NOT_EMIT", text)
                self.assertNotIn("inconclusive", text)
                self.assertNotIn(inventory.MESSAGES["pair"], text)

    def test_interrupted_followup_cannot_confirm_exact_inventory(self):
        with tempfile.TemporaryDirectory() as td:
            work = Path(td).resolve()/"veil-v2-1-1"
            work.mkdir()
            hosted.save(work/"shape.json", "exact")
            hosted.save(work/"observation.json", "exact")
            replay.progress(work, "limits")
            out = io.StringIO()
            env = dict(environment(), RUNNER_TEMP=str(work.parent), REPLAY_OUTCOME="success")
            with patch.dict(os.environ, env), contextlib.redirect_stdout(out):
                self.assertEqual(replay.explain(), 1)
            self.assertIn("service limits recheck", out.getvalue())
            self.assertNotIn(inventory.MESSAGES["exact"], out.getvalue())

    def test_failed_build_summary_only_reports_filtered_locations_and_categories(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td).resolve()
            work = root/"veil-v2-1-1"
            marker = work/"candidate-check"
            private = marker/"diagnostic"
            private.mkdir(parents=True)
            hosted.save(work/"progress.json", "candidate")
            hosted.save(marker/"progress.json", "build")
            log = private/"build.log"
            log.write_bytes(b"warning: unknown identifier\n"
                            b"error: /private/DO_NOT_EMIT/InteropVeil.lean:501:6: Type mismatch\n"
                            b"secret term\n::warning::DO_NOT_EMIT\n"
                            b"error: InteropVeil.lean:509:1: Unknown identifier DO_NOT_EMIT\n"
                            b"error: DO_NOT_EMIT.lean:44:2: secret\n"
                            b"error: Lean exited with code 1\n")
            env = dict(comparison_environment(), RUNNER_TEMP=str(root),
                       REPLAY_OUTCOME="failure", GITHUB_OUTPUT=str(root/"output"))
            result = subprocess.run([sys.executable, "-I", "-B", replay.__file__, "--comparison-status"],
                                    env=env, capture_output=True)
            self.assertEqual(result.returncode, 1)
            raw = (root/"veil-inventory-1-1.json").read_bytes()
            self.assertEqual(json.loads(raw)["build_errors"],
                             ["InteropVeil.lean:501:6 type", "InteropVeil.lean:509:1 resolution"])
            for token in (b"private", b"DO_NOT_EMIT", b"secret", b"::warning::"):
                self.assertNotIn(token, raw + result.stdout + result.stderr)
            log.rename(private/"original")
            log.symlink_to(private/"original")
            self.assertEqual(replay.build_errors(marker), ["unavailable"])

    def test_failed_comparison_export_never_signals_upload_readiness(self):
        def interrupt_write():
            # Limit only the reporter child. The JSON buffer fails on close.
            resource.setrlimit(resource.RLIMIT_FSIZE, (64, 64))

        for fault in ("collision", "interrupted"):
            with self.subTest(fault=fault), tempfile.TemporaryDirectory() as td:
                root = Path(td).resolve()
                work = root/"veil-v2-1-1"
                work.mkdir()
                hosted.save(work/"progress.json", "candidate")
                target = root/"veil-inventory-1-1.json"
                if fault == "collision":
                    target.write_bytes(b"old")
                output = root/"step-output"
                output.touch()
                env = dict(comparison_environment(), RUNNER_TEMP=str(root),
                           REPLAY_OUTCOME="failure", GITHUB_OUTPUT=str(output))
                result = subprocess.run(
                    [sys.executable, "-I", "-B", replay.__file__, "--comparison-status"],
                    env=env, capture_output=True,
                    preexec_fn=interrupt_write if fault == "interrupted" else None)
                self.assertEqual(result.returncode, 1)
                self.assertIn(b"Comparison summary unavailable.", result.stdout)
                self.assertEqual(output.read_bytes(), b"")
                if fault == "collision":
                    self.assertEqual(target.read_bytes(), b"old")
                else:
                    self.assertEqual(target.stat().st_size, 64)
                    self.assertRaises(json.JSONDecodeError, json.loads, target.read_bytes())

    def test_paired_replay_requires_two_bound_imports_and_exact_audit(self):
        for fault, reason in [
            ("none", None), ("one-equation", "comparison identities"),
            ("missing-parent-equation", "comparison identities"), ("extra", "comparison identities"),
            ("equation-substitution", "comparison identities"), ("non-theorem", "expected theorem"),
            ("wrong-equation-type", "equation-type"),
            ("substitution", "comparison identities"), ("missing-new", "comparison identities"),
            ("dependency", "shared dependencies"), ("equation-dependency", "shared dependencies"),
            ("stale", "foreign observer"), ("missing-type-check", "equation check"),
            ("legacy-type-check", "equation check"),
            ("unmatched-import", "comparison fingerprint"), ("short-audit", "missing or extra audit"),
            ("wrong-argv", "wrong build argv"), ("lost-marker", "incomplete"),
        ]:
            with self.subTest(fault=fault), tempfile.TemporaryDirectory() as td:
                self.paired(Path(td).resolve()/"veil-v2-1-1", fault, reason)

    def paired(self, work, fault, reason):
        # Exercise admission, both matrices, captures, comparisons and the
        # summary. Only the hosted checkouts and Lean processes are fixtures.
        for case in ("parent", "candidate"):
            (work/case/hosted.PROJECT).mkdir(parents=True)
        (work/"tool/bin").mkdir(parents=True)
        for binary in ("lean", "lake"):
            (work/"tool/bin"/binary).write_bytes(binary.encode())
        env = dict(comparison_environment(), RUNNER_TEMP=str(work.parent))
        version = f"Lean (version 4.35.0, test, commit {inventory.REVISION}, Release)\n".encode()
        run = subprocess.run
        imports = []

        def external(args, **kw):
            if args[0] == "bash":
                return run(args, **kw)
            if args[-1] == "--version":
                return subprocess.CompletedProcess(args, 0, version)
            case = kw["cwd"].relative_to(work).parts[0]
            candidate = case == "candidate"
            names = gate.OLD + PAIR
            if not candidate and fault == "missing-parent-equation":
                names = gate.OLD + PAIR[1:]
            if candidate:
                names += gate.NEW
                if fault == "extra":
                    names += ("InteropVeil.unrelated.eq_def",)
                if fault == "equation-substitution":
                    names = gate.OLD + (PAIR[0], "InteropVeil.unrelated.eq_def") + gate.NEW
                if fault == "one-equation":
                    names = gate.OLD + PAIR[:1] + gate.NEW
                if fault == "substitution":
                    names = gate.OLD[:-1] + ("InteropVeil.fake",) + PAIR + gate.NEW
                if fault == "missing-new":
                    names = names[:-1]
            changed = ({"dependency": LAST, "equation-dependency": PAIR[0]}.get(fault)
                       if candidate else None)
            if args[-1] == "build":
                module = kw["cwd"]/".lake/build/lib/lean/InteropVeil.olean"
                module.parent.mkdir(parents=True)
                module.write_bytes(case.encode())
                data = build(names)
                if changed:
                    data = data.replace(f"'{changed}' depends on axioms: [propext]".encode(),
                                        f"'{changed}' depends on axioms: [Quot.sound]".encode())
                kw["stdout"].write(data)
                if candidate and fault == "wrong-argv":
                    args = ["lake", "build"]
                return subprocess.CompletedProcess(args, 0)
            if args[-1] == str(gate.AUDITOR):
                self.assertTrue(candidate)
                self.assertEqual(list(args[:-1]), ["lake", "--no-cache", "env", "lean", "-j1",
                                                 "-M3072", "-DElab.async=false"])
                roots = gate.NEW[:-1] if fault == "short-audit" else gate.NEW
                data = "".join(f"PASS {n} [propext]\n'{n}' depends on axioms: [propext]\n"
                               for n in roots).encode()
                kw["stdout"].write(data)
                return subprocess.CompletedProcess(args, 0)
            imports.append(case)
            self.assertIn("Structural.eqnInfoExt", Path(args[-1]).read_text())
            binding = kw["env"]["VEIL_INPUT_SHA256"]
            doc = snapshot(binding, names)
            doc["case"] = case
            if candidate and fault == "non-theorem":
                for member in doc["members"]:
                    if member["kernel"]["rendered"] == PAIR[0]:
                        member["kernel"]["kind"] = member["lookup"]["kind"] = "defnInfo"
            doc["literals"] = [member["kernel"] for member in doc["members"]]
            if candidate and fault == "stale":
                doc["case"] = "parent"
            for member in doc["members"]:
                if member["kernel"]["rendered"] == changed:
                    member["deps"] = ["Quot.sound"]
            if candidate and fault == "unmatched-import":
                doc["members"][0]["deps"] = []
            path = Path(kw["env"]["VEIL_PRIVATE_DIR"])/"observer.jsonl"
            path.write_bytes(stream(doc))
            path.chmod(0o600)
            if candidate and fault == "wrong-equation-type":
                kw["stdout"].write(b"Inventory.lean:71:4: error: wrong equation type\n")
                return subprocess.CompletedProcess(args, 1)
            if candidate and fault == "legacy-type-check":
                kw["stdout"].write(b"VEIL-EQUATIONS-CHECKED\n")
            elif not (candidate and fault == "missing-type-check"):
                kw["stdout"].write(b"VEIL-STRICT-EQUATIONS-CHECKED\n")
            return subprocess.CompletedProcess(args, 0)

        with patch.dict(os.environ, env), patch.object(Path, "cwd", return_value=work), \
                patch.object(limits, "check_service", side_effect=lambda selected, _: selected), \
                patch.object(replay.runner, "provision", return_value=inventory.REVISION), \
                patch.object(hosted, "verify", return_value=gate.PINS["git"]), \
                patch.object(subprocess, "run", external), contextlib.redirect_stderr(io.StringIO()):
            if fault == "wrong-equation-type":
                with self.assertRaises(subprocess.CalledProcessError):
                    replay.main()
            elif reason and fault != "lost-marker":
                with self.assertRaisesRegex(ValueError, reason):
                    replay.main()
            else:
                self.assertEqual(replay.main(), 0)
                self.assertEqual(imports, ["parent", "candidate"])
        self.assertFalse(list(work.rglob("verified.json")))
        self.assertFalse(list(work.rglob("complete.json")))
        if fault == "lost-marker":
            (work/"candidate-check"/"observer-exit.json").unlink()
        env["REPLAY_OUTCOME"] = "failure" if reason and fault != "lost-marker" else "success"
        output = work.parent/"step-output"
        output.touch()
        env["GITHUB_OUTPUT"] = str(output)
        result = run([sys.executable, "-I", "-B", str(Path(replay.__file__)), "--comparison-status"],
                     env=env, capture_output=True)
        self.assertEqual(result.returncode, int(bool(reason)))
        self.assertEqual(output.read_text(), "diagnostics=ready\n")
        raw = (work.parent/"veil-inventory-1-1.json").read_bytes()
        self.assertNotIn(b"InteropVeil", raw + result.stdout + result.stderr)
        summary = json.loads(raw)
        self.assertEqual(summary["class"], "incomplete" if reason else "compared")
        if reason:
            self.assertEqual(summary["strict_inventory"], "unconfirmed")
            if fault == "wrong-equation-type":
                self.assertEqual(summary["observer_class"], "equation-type")
        else:
            self.assertEqual(summary["strict_inventory"], "accepted")
            self.assertIn(b"65 parent and 69 candidate", result.stdout)
            self.assertIn(b"no receipt", result.stdout)
            self.assertEqual(summary["head"], env["GITHUB_SHA"])
            self.assertEqual(summary["job"], "compare")

    def test_parent_replay(self):
        for case, names, expected in [
            ("direct", gate.OLD, "exact"),
            ("pair", gate.OLD + PAIR, "pair"),
            ("observed", gate.OLD + PAIR, "pair"),
            ("observed-exact", gate.OLD, "exact"),
            ("one-equation", gate.OLD + PAIR[:1], "extra"),
            ("changed-deps", gate.OLD + PAIR, "disagreement"),
            ("absent", gate.OLD[:-1], "absent"),
            ("definition", gate.OLD[:-1], "non-theorem"),
            ("extra", gate.OLD + ("InteropVeil.extraProbe",), "extra"),
            ("other-two", gate.OLD + ("InteropVeil.a", "InteropVeil.b"), "extra"),
            ("substitute", gate.OLD[:-1] + ("InteropVeil.Nested.lentil_strong_fairness_eq",),
             "substitution"),
            ("different", gate.OLD + PAIR, "disagreement"),
            ("stock", gate.OLD, "argv"),
            ("missing-module", gate.OLD + PAIR, "subject module"),
            ("failed-import", gate.OLD + PAIR, "observer command failure"),
            ("admission", gate.OLD + PAIR, "observer output policy"),
            ("oversized", gate.OLD + PAIR, "observer output policy"),
            ("memory", gate.OLD + PAIR, "observer command failure"),
            ("missing-snapshot", gate.OLD + PAIR, "snapshot storage"),
            ("wrong-binding", gate.OLD + PAIR, "snapshot validation"),
            ("bad-footer", gate.OLD + PAIR, "completion footer"),
            ("failed-exact", gate.OLD, "observer command failure"),
        ]:
            with self.subTest(case=case), tempfile.TemporaryDirectory() as td:
                self.exercise(Path(td).resolve()/"veil-v2-1-1", case, names, expected)

    def exercise(self, work, case, names, expected):
        # Replace the unavailable release and remote subject only. Exercise real
        # capture files, Bash matrix, strict parser, classifier and explanation.
        cwd = work/"parent"/hosted.PROJECT
        cwd.mkdir(parents=True)
        tools = work/"tool/bin"
        tools.mkdir(parents=True)
        for name in ("lean", "lake"):
            (tools/name).write_bytes(name.encode())
        run = subprocess.run
        invocations = []
        version = f"Lean (version 4.35.0, test, commit {inventory.REVISION}, Release)\n".encode()

        def external(args, **kw):
            if args[0] == "bash":
                return run(args, **kw)
            self.assertEqual(kw["cwd"], cwd)
            if args[-1] == "--version":
                return subprocess.CompletedProcess(args, 0, version)
            self.assertEqual(list(args[:2]), ["lake", "--no-cache"])
            if args[-1] == "build":
                module = cwd/".lake/build/lib/lean/InteropVeil.olean"
                module.parent.mkdir(parents=True)
                if case != "missing-module":
                    module.write_bytes(b"fixture")
                kw["stdout"].write(build(names))
                actual = ["lake", "build"] if case == "stock" else args
                return subprocess.CompletedProcess(actual, 0)
            invocations.append(list(args))
            if case == "memory":
                kw["stdout"].write(b"out of memory\nDO_NOT_EMIT\n")
                return subprocess.CompletedProcess(args, 134)
            if case in ("failed-import", "failed-exact"):
                error = (b"/private/Inventory.lean:24:14: error(lean.typeMismatch): Type mismatch\n"
                         b"DO_NOT_EMIT\n::warning::DO_NOT_EMIT\n")
                kw["stdout"].write(error)
                return subprocess.CompletedProcess(args, 1)
            if case == "missing-snapshot":
                return subprocess.CompletedProcess(args, 0, b"")
            env = kw["env"]
            directory = Path(env["VEIL_PRIVATE_DIR"])
            self.assertFalse(directory.is_relative_to(work/"parent"))
            source = Path(args[-1]).read_text()
            self.assertIn("import InteropVeil", source)
            self.assertNotIn("[ROOTS]", source)
            for n in gate.OLD:
                self.assertIn("`" + n, source)
            doc = snapshot(env["VEIL_INPUT_SHA256"], gate.OLD if case == "different" else names,
                           case == "definition")
            if case == "changed-deps":
                doc["members"][-1]["deps"] = []
            if case == "wrong-binding":
                doc["inputs"] = "0"*64
            path = directory/"observer.jsonl"
            encoded = stream(doc)
            if case == "bad-footer":
                encoded = encoded.replace(b'"complete":65', b'"complete":64')
            path.write_bytes(encoded)
            path.chmod(0o600)
            if case == "admission":
                kw["stdout"].write(b"declaration uses sorry\n")
            if case == "oversized":
                kw["stdout"].write(b"X"*1048576 + b"\n")
            return subprocess.CompletedProcess(args, 0)

        env = environment()
        if case not in ("direct", "pair"):
            env["GITHUB_JOB"] = "observer"
        stderr = work/"service.stderr"
        with stderr.open("x") as capture, contextlib.redirect_stderr(capture), \
                patch.object(hosted, "verify", return_value=gate.PINS["git"]), \
                patch.object(subprocess, "run", external):
            interrupted = expected not in inventory.MESSAGES
            if interrupted:
                with self.assertRaises((ValueError, OSError, subprocess.CalledProcessError)):
                    replay.replay(work, env)
                self.assertFalse((work/"observation.json").exists())
                status = 1
            else:
                with patch.dict(os.environ, env), patch.object(Path, "cwd", return_value=work), \
                        patch.object(limits, "check_service", side_effect=lambda selected, _: selected), \
                        patch.object(replay.runner, "provision", return_value=inventory.REVISION):
                    status = replay.main()
        self.assertFalse(list(work.rglob("verified.json")))
        self.assertFalse(list(work.rglob("complete.json")))
        self.assertFalse((work/"candidate").exists())
        self.assertEqual(status, 0 if expected == "exact" or case == "observed" else 1)
        if case == "pair":
            self.assertIn("Expected 63, observed 65", stderr.read_text())
        out = io.StringIO()
        outcome = "failure" if status else "success"
        with patch.dict(os.environ, dict(env, RUNNER_TEMP=str(work.parent), REPLAY_OUTCOME=outcome)), \
                contextlib.redirect_stdout(out):
            self.assertEqual(replay.explain(), int(expected != "exact"))
        self.assertEqual("::error::" in out.getvalue(), expected != "exact")
        self.assertNotIn("InteropVeil", out.getvalue())
        self.assertNotIn("DO_NOT_EMIT", out.getvalue())
        # A fresh process sees only the persisted status, never the private output.
        if case == "failed-import":
            self.assertEqual(replay.read_code(work/"observer-exit.json", {"1"}), "1")
            self.assertEqual(replay.read_code(work/"observer-error.json", {"type-describe"}),
                             "type-describe")
        command = [sys.executable, "-I", "-B", str(Path(replay.__file__)), "--observer-status"]
        report = run(command, env=dict(env, RUNNER_TEMP=str(work.parent), REPLAY_OUTCOME=outcome),
                     stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        self.assertEqual(report.returncode, status)
        self.assertEqual(report.stderr, b"")
        if case in ("stock", "missing-module"):
            self.assertEqual(invocations, [])
            message = "exit=unavailable class=not-run"
        else:
            source = work/"diagnostic"/"Inventory.lean"
            self.assertEqual(invocations, [["lake", "--no-cache", "env", "lean", "-j1",
                                            "-M3072", "-DElab.async=false", str(source)]])
            if case in ("failed-import", "failed-exact"):
                message = "exit=1 class=type-describe"
            elif case == "memory":
                message = "exit=134 class=memory"
            elif interrupted:
                message = "exit=0 class=postcheck-failed"
            else:
                message = f"exit=0 class={expected}"
        self.assertEqual(report.stdout, (message + "\n").encode())
        if case in ("pair", "bad-footer", "memory", "missing-module", "direct"):
            self.check_artifact(work, case, status, run, env)
        if interrupted:
            self.assertIn(expected, out.getvalue())
            self.assertNotIn(inventory.MESSAGES["pair"], out.getvalue())
            self.assertNotIn(inventory.MESSAGES["exact"], out.getvalue())
            self.assertEqual("Expected 63, observed 65" in out.getvalue(), names == gate.OLD + PAIR)
            return
        if case in ("observed", "observed-exact"):
            summary = json.loads((work.parent/"veil-inventory-1-1.json").read_text())
            self.assertEqual(summary["job"], "observer")
            self.assertEqual(summary["head"], env["GITHUB_SHA"])
            self.assertEqual(summary["class"], expected)
            self.assertEqual(summary["observer_exit"], "0")
            self.assertEqual(summary["service_exit"], 0)
            self.assertEqual(summary["footer"], "validated")
            self.assertEqual(summary["strict_inventory"], "refused" if case == "observed" else "exact")
            self.assertNotIn("InteropVeil", json.dumps(summary))
            self.assertNotIn("stderr_tail", summary)
            self.assertIn("no adapter verification", summary["reason"])
            self.assertEqual(json.loads((work/"diagnostic/inputs.json").read_text())["run"]["GITHUB_JOB"],
                             "observer")
        self.assertIn(inventory.MESSAGES[expected], out.getvalue())
        if case == "stock":
            self.assertFalse((work/"shape.json").exists())
            self.assertFalse((work/"diagnostic/finding.json").exists())
            return
        result = json.loads((work/"diagnostic/finding.json").read_text())
        self.assertEqual(result["observation"], expected)
        self.assertEqual(result["snapshot"], gate.digest(next(work.rglob("observer.jsonl")).read_bytes()))

    def check_artifact(self, work, case, status, run, env):
        target = work.parent/"veil-inventory-1-1.json"
        command = [sys.executable, "-I", "-B", str(Path(replay.__file__)), "--failure", str(status)]
        with (work/"service.stderr").open("ab") as f:
            f.write(b"::warning::DO_NOT_EMIT\nprivate/path\x1b[31m\xff\n")
        args = dict(env=dict(env, RUNNER_TEMP=str(work.parent)), capture_output=True)
        result = run(command, **args)
        if status == 0:
            self.assertNotEqual(result.returncode, 0)
            self.assertFalse(target.exists())
            return
        self.assertEqual(result.returncode, 0)
        self.assertEqual(result.stdout, b"")
        raw = target.read_bytes()
        self.assertLess(len(raw), 4096)
        for token in (b"DO_NOT_EMIT", b"private/path", b"::warning::", b"InteropVeil"):
            self.assertNotIn(token, raw + result.stderr)
        record = json.loads(raw)
        self.assertEqual(record["head"], env["GITHUB_SHA"])
        self.assertEqual(record["service_exit"], status)
        self.assertIn("[redacted]", record["stderr_tail"])
        self.assertIn("stage=" + record["stage"], result.stderr.decode())
        self.assertIn(record["reason"], result.stderr.decode())
        self.assertIn("stderr tail", result.stderr.decode())
        if case == "pair":
            self.assertEqual(record["stage"], "inventory")
            self.assertEqual(record["footer"], "validated")
            self.assertEqual(record["observer_exit"], "0")
            self.assertEqual(record["class"], "pair")
            self.assertIn("Expected 63, observed 65", record["reason"])
            self.assertTrue(any("observed 65" in line for line in record["stderr_tail"]))
        elif case == "bad-footer":
            self.assertEqual(record["stage"], "footer")
            self.assertEqual(record["footer"], "rejected")
            self.assertEqual(record["class"], "postcheck-failed")
        elif case == "memory":
            self.assertEqual(record["observer_exit"], "134")
            self.assertEqual(record["class"], "memory")
        else:
            self.assertEqual(record["stage"], "module")
        self.assertNotEqual(run(command, **args).returncode, 0)
        self.assertEqual(target.read_bytes(), raw)


if __name__ == "__main__":
    unittest.main()
