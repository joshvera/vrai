# Experimental clean D60 and W60 replay for #200

All 12 frozen walks matched the pinned Spock checker. The three testbed
drivers took all 325 ordered inputs and matched all 337 observations,
including 12 resets. Across those observations, the checker agreed on
2,662 taken and 8,848 refused probes. In every walk, replacing the first
post-step state with the reset state produced exit 14, a state difference
at line 2 and exactly one matched line. No cells or probes were skipped.

| Model | Seed | Taken inputs D60 / W60 | Taken probes D60 / W60 | Refused probes D60 / W60 |
|---|---:|---:|---:|---:|
| `three_ballots` | 100000000 | 16 / 16 | 78 / 72 | 330 / 336 |
| `three_ballots` | 200000000 | 11 / 12 | 44 / 46 | 244 / 266 |
| `three_rms` | 100000000 | 5 / 10 | 30 / 47 | 72 / 140 |
| `three_rms` | 200000000 | 7 / 8 | 38 / 35 | 98 / 118 |
| `small` | 100000000 | 60 / 60 | 631 / 631 | 1748 / 1748 |
| `small` | 200000000 | 60 / 60 | 505 / 505 | 1874 / 1874 |

The four resets per model agreed. KVS's D60 and W60 input, trace and probe
digests agreed within each seed. The 24 Paxos probes come from the driver
eval domain and cover ballots 0 and 1. The frozen main walks can also use
ballot 2. The other domains have 17 and 39 inputs. Each domain is replayed
at reset and after every step, including repeated observations.

These are finite observations of clean drivers against the pinned binary.
The lane exercises the session interface described in
[F0022](../../docs/F0022-in-process-driving.md). Detection, timing, the
600-transition comparison, the S60 repair and Lean evidence are outside
this experiment.

## Reproduction

Use this directory's justfile. The build needs the pinned testbed commit
`3c672a881c9f5ded920aeb90b56f5dba8e2634f0` in a local Git repository,
Rust 1.97 and cached Cargo dependencies.

1. Run `build` with a fresh private scratch directory under `/private/tmp`
   and optionally the testbed path. It exports the pinned commit, adds the
   adapter in scratch and builds it offline with the lockfile and one
   private target directory. Keep the workspace and the printed SHA-256
   receipt trusted.
2. Run `replay` with scratch, the absolute path to the original Spock
   executable, the adapter SHA-256 from the receipt and `--experimental`.
   It reads the capture directly from Git revision
   `caee4746325ec02c1baae1fee7a58490ba52fcee`. Both Git input reads
   disable replacements. The runner checks the binaries and the spec and
   import bytes before and after the batch.
3. Run `control` with the same four arguments. It exercises the actual
   `replay` recipe, including its stdout publication gate, under
   `PYTHONOPTIMIZE=2`. An optional case and recipe directory select a
   focused control or a separate checkout. Adapter faults use a forwarding
   adapter in private scratch with a freshly supplied SHA-256. Each
   adapter control checks the typed diagnostic and requires empty stdout
   on failure. The clean control compares every field of every published
   row against the SHA-256-pinned recording. The publication control runs
   the focused clean control against a private runner that omits the first
   row's probe summary immediately before stdout.
4. Run `probe-pins` with `--experimental` and optionally the testbed path.
   It reads the generated `INPUTS` constants directly from the pinned
   testbed Git objects with replacement refs disabled. It expands each
   action's argument domains in declaration order, with the first argument
   varying slowest. The replay requires these ordered domains to match by
   SHA-256 before checking any probe result.

The adapter initializes the existing drivers with the model's zero-step
initial state, round-trips frozen inputs through each generated action type
and observes each cloned probe branch. The runner matches each full main
observation against batch strict trace. A refusal must preserve state and
receive an enabled count of zero from a nonempty model state set. For a
taken probe the session marks its main prefix, pushes the probe, compares
the complete last state in the resulting behavior, then rewinds. The
comparison catches omissions that a successful speculative match can
accept. Every case must finish before the runner publishes the
[replay rows](replay.jsonl). SHA-256 fields use compact JSON with sorted
object keys and no trailing newline, except the digest of the whole JSONL
file, which covers its literal bytes.

## Initial implementation evidence

The exact local `origin/main` at the start of edits was Git commit
`ab7e8422833084607b2aa91ffa6072ac29f5d946`. Red controls ran in a
separate detached checkout of that commit. The base lacks this adapter,
so each red variant used the new recipe with a targeted bypass in its
executed runner. Red and green used the same Spock and testbed adapter
binaries. Each forwarding wrapper had its own path and receipt. Both
runs used Python 3.14.7 at optimization level 2, just 1.50.0,
Git 2.54.0 (Apple Git-157), Cargo 1.97.1, rustc 1.97.1 and Spock 0.15.0
(unknown).

| Check | Exit | Observed output |
|---|---:|---|
| Fresh `build` | 0 | Locked offline release build finished and printed the adapter digest. |
| `replay` | 0 | 12 JSONL rows, 6,548 bytes. No stderr. |
| `control` against the accepted runner | 0 | `8/8 recipe controls passed, Python optimize=2`. Seven faults gave replay exit 1 and 0 stdout bytes. |
| `control` against the validation bypass | 1 | `1/8 recipe controls passed, Python optimize=2`. The bypass accepted every fault with replay exit 0 and 6,548 stdout bytes. |
| `control` against the runner sending the clean trace as the corruption | 1 | `0/1 recipe controls passed, Python optimize=2`. Spock returned exit 0, `matches`, 17 matched. Replay rejected it with `corruption-verdict` and 0 stdout bytes. |
| `control` against empty publication | 1 | `0/1 recipe controls passed, Python optimize=2`. The bypass returned exit 0 with 0 rows. |
| `replay` with a Git replacement for the dispatch commit | 0 | Normal Git read exited 128. Replay emitted the same 12 rows byte for byte. |
| `replay` without the full experimental flag | 2 | Zero stdout bytes. |

The faults substituted the other real Paxos walk of the same length,
removed `msgs` from the reset or first transition, removed every probe
answer from one frame, marked an enabled input as refused, or removed
`msgs` from a refused or a taken probe. The two missing probe observation
controls reached the late two-phase W60 cell at seed 200000000.

| Artifact | SHA-256 |
|---|---|
| Frozen dispatch JSONL | `8e044dfc23f7b4b022aa85d18f77d7d4ea3f14dd5e8a23e78e9493d815446487` |
| Spock replay executable | `1ffaa37dc257495182cc7e61d33aae8a6609c7c0fd82bf468d8497b1a8195cce` |
| Testbed adapter executable | `939b59658bb1a2d4ce721240c95eea2c65f859f61f21829489907b433202a6d8` |
| Published replay JSONL | `caf7eae6b57d2dc5cdff383a50d068630699c234d76f48a17b364429e8bf7a42` |

Logs, wrapper digests, replacement control and the exact red deltas are in
`/private/tmp/walk-replay-dw.yamU4uMc`.

## Round-one review evidence

The fix is based on reviewed Git commit
`5af6950b63c13ed9b226e15c477e4d7293ca459f`. The red runner and seeded
publication variant ran in a separate detached checkout of that commit
with the same pinned Spock and adapter digests as the green run.

| Check | Reviewed runner | Corrected runner |
|---|---|---|
| `control`, `probe-domain` case | Replay exit 0, 6,548 bytes; control exit 1 | Replay exit 1, `probe-domain` with 24 probes, 0 stdout bytes; control passes |
| `control`, `clean` case with `probes` omitted from row 1 | Control exit 0, 12 rows, 6,425 bytes | Control exit 1, `matches_recorded` false, `missing_probe_rows` is `[1]` |
| `control`, clean unmodified publication | | All 12 complete recorded rows match, including 12 corruption rejections |

The Paxos substitution replaced ballot 0 by ballot 2 in the ordered probe
`State::phase2b("a1", {"bal": 0, "val": "v1"})` and kept every reply. The
published rows on the corrected clean run were byte-identical to the
recording. The fresh locked build, `probe-pins`, `replay` and `control`
exited 0. The pin recipe verified 24, 17 and 39 distinct ordered probes,
and the full control suite reported `10/10 recipe controls passed, Python
optimize=2`. Logs and the publication mutation are in
`/private/tmp/walk-replay-dw-round1.dea4ZMlx`.

## Shortcuts

All four recipes ran and all requested clean cells completed.
GitHub API access was unavailable in the sandbox. Full-corpus CI
remains outside this experimental fixture's evidence.
