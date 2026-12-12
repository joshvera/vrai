# Experimental translation inventory, review round 1

The target is local origin/main `344b2e0ecb719f0a8b81f66b7988c64a963e6095`.
The merge base and fresh recipe input are `8fa28feb63178f2a4ad68dd500343afe10a7ba20`.
The reviewed parent is `a59f3115a1e4d94a223de8d04908606ecbfd7f1e`.
Git reads used GIT_NO_REPLACE_OBJECTS=1. GitHub DNS was unavailable.
Only the experimental corpus tools ran. No SMT, full proof build, axiom audit,
temporal search or remote CI ran. The observations establish no new theorem.

## Fresh run

Working directory research/translation-gaps. D was `/private/tmp/gapfix.0yGAC4ej`.
Each recipe used PYTHONOPTIMIZE=2. Logs under D use the recipe name plus
`.log`. The cache supplied Lean artifacts. Cargo used one new private target
directory. The table records the invocations and process exits.

| Invocation | Exit |
|---|---:|
| `just prepare "$D" /private/tmp/gaps.mMYQkbdn/base` | 0 |
| `just pin "$D"` | 0 |
| `just experimental-export "$D"` | 0 |
| `just experimental-capture "$D"` | 0 |
| `just experimental-report "$D"` | 0 |
| `just controls "$D"` | 0 |

Selected output from prepare, export, capture and report follows. The report
diff was empty. The raw nine stepProps fields map to one affected model.

```text
    Finished `dev` profile [unoptimized + debuginfo] target(s) in 41.66s
Build completed successfully (1313 jobs).
target/debug/examples/ast_dump: OK
target/debug/examples/ir_dump: OK
base/formal/Pipeline/.lake/build/bin/pipeline: OK
python3 capture.py --experimental '/private/tmp/gapfix.0yGAC4ej'
target/debug/examples/ast_dump: OK
target/debug/examples/ir_dump: OK
base/formal/Pipeline/.lake/build/bin/pipeline: OK
{"match": 233, "differ": 7, "lift_refused": 24, "proved": 188}
     9 part stepProps
     6 part next
     5 lift: lift: random
     4 lift: lift: bit vector
     4 lift: lift: match with nested patterns
     4 lift: lift: match step on a non-variant
     3 lift: lift: match step with nested patterns
     2 lift: lift: builtin SpockIR.Builtin.toNat
     1 lift: lift: builtin SpockIR.Builtin.remove
     1 lift: lift: seq comprehension
python3 gaps.py --experimental '/private/tmp/gapfix.0yGAC4ej' > '/private/tmp/gapfix.0yGAC4ej'/inventory.jsonl
Counter({'models': 264, 'accepted': 264, 'IR': 264, 'match': 233, 'proved check': 188, 'temporal translated': 110, 'unproved': 76, 'ledger unsupported': 65, 'ledger established': 55, 'match without proved check': 45, 'temporal unsupported': 41, 'models with unsupported temporal': 33, 'ledger unchecked': 25, 'lift_refused': 24, 'differ': 7, 'spike normalizer succeeds': 6, 'ledger unknown': 6, 'structural differences': 2, 'translation refused': 0, 'missing IR': 0, 'ignored fairness': 0}) Counter({'invariant': 327, 'temporal': 151, 'step_property': 42, 'refinement': 37})
diff -u inventory.jsonl '/private/tmp/gapfix.0yGAC4ej'/inventory.jsonl
```

## Regressions

The seed checkout at the exact merge base used the pre-validation join in
the report executable with the summary and controls overlaid. That base has
no translation-gaps recipe of its own. The mutation allowed missing rows
and bypassed ledger validation. The following are the six original cases
from `seed-red.log` (`just controls "$D"`, exit 1).

```text
MISSED exit=0 examples/sensor_trace.spock stale_at_start: model settings differ
MISSED exit=0 property ledger: missing [('examples/sensor_trace.spock stale_at_start', 'temporal State::starts_empty')], unexpected []
MISSED exit=0 spike exceptions: missing ['examples_effects_token_ring__bag'], unexpected []
MISSED exit=0 lowering: missing ['examples_lease_deadline__one_change'], unexpected []
MISSED exit=0 F0020 proved: missing ['examples_lease_deadline__one_change'], unexpected []
MISSED exit=0 Lean models: missing [('examples/sensor_trace.spock', 'stale_at_start')], unexpected []
detected 0/20 faults, optimize=2
```

The reviewed checkout used unchanged a59f3115 report code with the new
control driver alongside it. The driver exited 1. The clean output lacked
the diagnostic split and rankings. MISSED with exit 1 means rejection
for a different reason. MISSED with exit 0 means the report accepted
the mutation. Selected output from `reviewed-red.log` follows.

```text
clean exit=0 models=264 failed=['fairness', 'normalisation', 'structural', 'next', 'stepProps']
MISSED exit=0 stale capture: lower.json
MISSED exit=0 examples/tide_ferry.spock recurring_windows: invalid unsupported
MISSED exit=0 examples/tide_ferry.spock recurring_windows: invalid unsupported
MISSED exit=1 examples/tide_ferry.spock recurring_windows: invalid error
MISSED exit=0 examples/tide_ferry.spock recurring_windows: invalid ok
MISSED exit=1 examples/tide_ferry.spock recurring_windows: invalid fairness
MISSED exit=1 examples/tide_ferry.spock recurring_windows: invalid translated
MISSED exit=0 examples/tide_ferry.spock recurring_windows: invalid ignored
MISSED exit=0 examples/tide_ferry.spock recurring_windows: invalid ignored
MISSED exit=0 examples/tide_ferry.spock recurring_windows: ignored fairness
MISSED exit=0 examples/tide_ferry.spock recurring_windows: invalid fairness request
MISSED exit=1 empty Lean census
MISSED exit=0 stale capture: census
MISSED exit=0 stale capture: ir/examples_lease_deadline__one_change.json
detected 6/20 faults, optimize=2
```

The four review cases also ran through experimental-report itself, with
the optimization variable overridden to 2 on the reviewed recipe. Each
used its own directory under D named after the case. The reviewed and
fixed logs have suffixes `.red` and `.green`. Truncated kept the IR
filename and saved lowering. The ferry cases used a null refusal reason,
omitted ignored, and added fairness to ignored, respectively.

```text
truncated reviewed=0
truncated fixed=1
ValueError: stale capture: ir/examples_lease_deadline__one_change.json
null reviewed=0
null fixed=1
ValueError: examples/tide_ferry.spock recurring_windows: invalid unsupported
missing reviewed=0
missing fixed=1
ValueError: examples/tide_ferry.spock recurring_windows: invalid ignored
ignored reviewed=0
ignored fixed=1
ValueError: examples/tide_ferry.spock recurring_windows: ignored fairness
```

The fixed controls require clean success, typed counts, the expected
structural model identities and exact rejection diagnostics. Output from
`controls.log` follows. Each exit 1 below is the expected report rejection.

```text
python3 controls.py --experimental '/private/tmp/gapfix.0yGAC4ej'
clean exit=0 models=264 failed=[]
detected exit=1 examples/sensor_trace.spock stale_at_start: model settings differ
detected exit=1 property ledger: missing [('examples/sensor_trace.spock stale_at_start', 'temporal State::starts_empty')], unexpected []
detected exit=1 spike exceptions: missing ['examples_effects_token_ring__bag'], unexpected []
detected exit=1 lowering: missing ['examples_lease_deadline__one_change'], unexpected []
detected exit=1 F0020 proved: missing ['examples_lease_deadline__one_change'], unexpected []
detected exit=1 stale capture: lower.json
detected exit=1 Lean models: missing [('examples/sensor_trace.spock', 'stale_at_start')], unexpected []
detected exit=1 examples/tide_ferry.spock recurring_windows: invalid unsupported
detected exit=1 examples/tide_ferry.spock recurring_windows: invalid unsupported
detected exit=1 examples/tide_ferry.spock recurring_windows: invalid error
detected exit=1 examples/tide_ferry.spock recurring_windows: invalid ok
detected exit=1 examples/tide_ferry.spock recurring_windows: invalid fairness
detected exit=1 examples/tide_ferry.spock recurring_windows: invalid translated
detected exit=1 examples/tide_ferry.spock recurring_windows: invalid ignored
detected exit=1 examples/tide_ferry.spock recurring_windows: invalid ignored
detected exit=1 examples/tide_ferry.spock recurring_windows: ignored fairness
detected exit=1 examples/tide_ferry.spock recurring_windows: invalid fairness request
detected exit=1 empty Lean census
detected exit=1 stale capture: census
detected exit=1 stale capture: ir/examples_lease_deadline__one_change.json
detected 20/20 faults, optimize=2
```

## Toolchain and SHA-256

The three executed project binaries are pinned in pins.sha256. The
capture manifest in D includes individual SHA-256 digests of every IR
file and the other captured inputs and outputs. Tool versions and
SHA-256 digests from versions.log follow.

```text
00ccd61189e35029b0788342a99b47e06ec644dfa1e4ece32939e8dd5c641f3a  target/debug/examples/ast_dump
5f312a1f36af5ba6179ad201fc7e71fb2505009ad38d0397591c786cfb67787a  target/debug/examples/ir_dump
b8cf3557b363d020c1dc9e47f0288b8676c99f623a48950054a06a99f1e5e3a6  base/formal/Pipeline/.lake/build/bin/pipeline
git version 2.54.0 (Apple Git-157)
just 1.50.0
Python 3.14.7 (main, Aug 14 2026, 15:24:10) [Clang 22.1.3 ]
cargo 1.97.1 (c980f4866 2026-06-30)
release: 1.97.1
commit-hash: c980f4866141969fab6254a680546a277789d6f0
commit-date: 2026-06-30
host: aarch64-apple-darwin
libgit2: 1.9.2 (sys:0.20.4 vendored)
libcurl: 8.7.1 (sys:0.4.88+curl-8.20.0 system ssl:(SecureTransport) LibreSSL/3.3.6)
ssl: OpenSSL 3.6.2 7 Apr 2026
os: Mac OS 27.2.0 [64-bit]
rustc 1.97.1 (8bab26f4f 2026-07-14)
binary: rustc
commit-hash: 8bab26f4f68e0e26f0bb7960be334d5b520ea452
commit-date: 2026-07-14
host: aarch64-apple-darwin
release: 1.97.1
LLVM version: 22.1.6
Lake version 5.0.0-src+611c117 (Lean version 4.36.0)
Lean (version 4.36.0, arm64-apple-darwin24.6.0, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)
GNU bash, version 5.3.9(1)-release (aarch64-apple-darwin25.1.0)
Darwin 27.2.0 arm64
6.02
bsdtar 3.5.3 - libarchive 3.7.4 zlib/1.2.12 liblzma/5.4.3 bz2lib/1.0.8
c8a41706db062af069cf32b388a29eb2879b810d2d8dd4a5fd5bda3d163132ac  ~/.local/share/mise/installs/python/latest/bin/python3
fd1273d55a023608061760e6680c857742a1edb2557c03926e08f51fe767f215  /opt/homebrew/bin/just
ed6f5284033aa2aae6a58427c25ba3ab119947b40365627b24e5d51a4b70a1cd  /usr/bin/git
94d661f8e2d6922f16d5eeb918359750f70d5e9a99fd179d438eeb27bb6ca045  /opt/homebrew/bin/bash
7672ead309d505577c018fff2cafb3433601f073e38cbe87359ac1f7b944bbf5  ~/.rustup/toolchains/1.97-aarch64-apple-darwin/bin/cargo
210df6794001b73ec3d453878707fa1e0bdcb63c427024a6e6574bbe5615a4da  ~/.rustup/toolchains/1.97-aarch64-apple-darwin/bin/rustc
a0e516de0ba03a26cb90c80f06666022ef9de3f0943f8b26e9b902d229b43ebe  ~/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lake
a4c5d3dfc1672faf014e59bd17724035259ff0d22a4ffbdf5a75e142f564817e  ~/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean
```

## Round 2

The separate red checkout was the exact reviewed head
`3f1922f12907770c6271bf7896936ec66ab29eaa`. Local origin/main was
`64ef4b929c4ec0eb9732b8fbe6e985bbd4c406ab`. The merge base and corpus
snapshot remain `8fa28feb63178f2a4ad68dd500343afe10a7ba20`.
The runs used GIT_NO_REPLACE_OBJECTS=1 and PYTHONOPTIMIZE=2, Python 3.14.7,
just 1.50.0 and Git 2.54.0. D and the log directory were
`/private/tmp/gaps2.6CvxsV3z`. The run reused the three verified binaries
in pins.sha256 from round 1, with no rebuild. See versions.log for SHA-256
digests. No SMT, remote CI or proof audit ran.

In a private copy of the round 1 capture, removing the final one_change
declaration from examples/lease_deadline.spock left two_changes intact.
On the reviewed head, experimental-report exited 0 both before and after
deletion. The stale output still contained the following row.

```json
{"accepted": true, "differences": [], "ignored": ["properties", "expect"], "ir": true, "lift": null, "model": "examples/lease_deadline.spock one_change", "proved": true, "refusal": null, "refusedPart": null, "requests": {"temporal State::respond_in_one": {"cli": "unsupported:translator: a temporal formula of another form", "error": "translator: a temporal formula of another form"}}, "settings": "fair=0/0/0", "spike": "match", "spikeDifferences": []}
```

On the fixed code, export and capture ran against a fresh source snapshot.
The report matched inventory.jsonl byte for byte. A separate copy of that
capture received the same deletion. Each recipe ran from this directory.

| Invocation | Exit | Log under D |
|---|---:|---|
| Reviewed `just experimental-report "$D/stale"` before deletion | 0 | red-clean.log |
| Reviewed `just experimental-report "$D/stale"` after deletion | 0 | red-report.log |
| Reviewed `just experimental-capture "$D/stale"` after deletion | 0 | red-capture.log |
| Reviewed `just experimental-export "$D/empty-red"` | 0 | empty-red.log |
| Fixed `just experimental-export "$D/empty-green"` | 1 | empty-green.log |
| Fixed `just experimental-export "$D"` | 0 | experimental-export.log |
| Fixed `just experimental-capture "$D/changed-before-capture"` | 1 | before.log |
| Fixed `just experimental-capture "$D"` | 0 | experimental-capture.log |
| Fixed `just experimental-report "$D"` | 0 | experimental-report.log |
| Fixed `just experimental-report "$D/deleted"` | 1 | deleted-experimental-report.log |
| Fixed `just experimental-capture "$D/deleted"` | 1 | deleted-experimental-capture.log |

Both successful captures produced the same counts. The fixed capture
rejected the pre-capture deletion before creating a census or result
manifest. Selected output in table order follows.

```text
{"match": 233, "differ": 7, "lift_refused": 24, "proved": 188}
ValueError: empty source corpus
ValueError: stale capture: examples/lease_deadline.spock
{"match": 233, "differ": 7, "lift_refused": 24, "proved": 188}
ValueError: stale capture: examples/lease_deadline.spock
ValueError: stale capture: examples/lease_deadline.spock
```

The fixed `just controls "$D"` exited 0. Selected output from controls.log
includes the clean coverage gate and both deleted-model rejections.

```text
clean exit=0 models=264 failed=[]
capture rejected exit=1 stale capture: examples/lease_deadline.spock
detected exit=1 stale capture: examples/lease_deadline.spock
detected 21/21 faults, optimize=2
```
