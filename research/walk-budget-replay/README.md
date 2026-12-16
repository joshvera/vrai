# Experimental clean budget replay for #200

The [paired design](../../docs/research/walk-baseline.md) budgets 600 ordered
action and argument pairs per model, seed block and policy. The reviewed
capture has 18 cells, 10,800 transitions and 869 walks. With a reset on
each walk and all generated probes at every observation, that predicts
11,669 observations and 305,712 probe replies.

## What runs

* Generate twice with walk-budget at Git commit
  `004520c9690ed3dc6058f33028cdbeebfff25d11`. The complete JSONL must
  match its SHA-256 pin. Verify the ordered inventory, contiguous seeds,
  clipped requests, actual lengths, stopping reasons and budget before
  starting replay. This fixture requires nonempty walks, as in the capture.
* Start the clean walk-replay-dw adapter from
  `ad637c42b3a990aaa49e5b56bcd29e2418ebe2b5` afresh for each walk.
  Its generated actions round-trip the ordered inputs. The same revision's
  checker compares the whole reset and every post-step observation with
  strict Spock trace behavior, including line numbers. Reset digests must
  agree across each model. The checker also substitutes the reset for the
  first post-step state on every walk and requires exit 14, one match and
  a state difference at line 2.
* Probe pristine clones at reset and after every step, including repeated
  states. Verify the ordered domain digest on every walk. A refusal must
  preserve the full state and have zero enabled candidates in a nonempty
  set. A taken probe must match the complete final observation of a
  temporary session branch before rewind. The Paxos probe domain covers
  ballots 0 and 1. Main inputs can also use ballot 2.
* Compare each first walk with its prior replay. D60 and W60 use the full
  walk-replay-dw rows. S60 uses the six walk-clean-replay rows at
  `c51bdf4689ee02e15549f2e03908f0e540c6ce35`, including their input and
  trace hashes. Those rows have no per-frame probe digest. The new run
  checks S60 probes on every frame using the same checker as D60 and W60.

The [published rows](replay.jsonl) give walk lengths in seed order beginning
at `start`. The SHA-256 fields cover the reset state, full generator cell,
and ordered per-walk checker reports (including input, trace, probe and
corruption evidence). Objects use compact sorted-key JSON. Reports use one
LF per record. All cells are buffered until the checks finish and the
binary, spec and import hashes are verified again.

## Reproduction

Use this directory's justfile with Python optimization level 2, set by the
recipes. All Git input reads disable replacements. The local Vrai object
store needs the three revisions above and dispatch
`caee4746325ec02c1baae1fee7a58490ba52fcee`. Keep the release receipt,
scratch directory and adapter digest trusted. The testbed must contain
`3c672a881c9f5ded920aeb90b56f5dba8e2634f0`.

1. `build` takes a fresh private scratch directory under /private/tmp,
   `--experimental` and optionally the testbed path. It runs the pinned
   adapter's locked offline release build with Cargo +1.97 and one private
   target directory. Save the printed adapter SHA-256.
2. `capture` takes the original dispatch release directory,
   `--experimental` and optionally the testbed path. Save stdout as a
   panel file. The release contains Spock from Vrai
   `2820aa0996ee7efcf5306a0b59ce1c318b0d0927` and its release.json.
3. `replay` takes scratch, the Spock executable, the adapter SHA-256,
   the panel file and `--experimental`. Progress goes to stderr.
4. `control` takes the same five arguments. It invokes the actual replay
   recipe for each fault, verifies the structured error, exit 1 and zero
   stdout bytes, then repeats the clean run and compares all 18 published
   rows byte for byte with the recording.

## Evidence

Implementation and detached control base
`64ef4b929c4ec0eb9732b8fbe6e985bbd4c406ab`. The supplied worktree had
already advanced to `4fa98e78bc2a4c14d9b78d8ad7ccc82bb107d9fa`.
The review guide was read at `a36a90a2b727ab1060b2dbfcbe4c88eb5f35b264`.
Tools were just 1.50.0, Python 3.14.7 (optimize 2), Git 2.54.0
(Apple Git-157), Cargo 1.97.1, rustc 1.97.1 and Spock 0.15.0 (unknown).

| Artifact | SHA-256 |
|---|---|
| Spock | `1ffaa37dc257495182cc7e61d33aae8a6609c7c0fd82bf468d8497b1a8195cce` |
| Clean adapter | `939b59658bb1a2d4ce721240c95eea2c65f859f61f21829489907b433202a6d8` |
| Generated panel (487,139 bytes) | `a94cae14a3211b573dbc3c7c387a27f3ef17edcbf831cea0d1b2f66ef3e7c453` |
| Replay JSONL (10,114 bytes) | `81e4b0fd71fe5979e0517b1c6623ca75ec03438013076495a85bc0a0e2425c92` |

The fresh build, capture and replay each exited 0. Capture reproduced
the previously recorded generation byte for byte. Replay ran on that
identical recording. Recounting against the freshly generated inputs
gave the following observed totals. Each model had six complete cells
with 600 transitions apiece and no skips.

| Model | Resets | Matched including resets | Probes taken | Probes refused |
|---|---:|---:|---:|---:|
| three_ballots | 269 | 3,869 | 14,476 | 78,380 |
| three_rms | 552 | 4,152 | 19,251 | 51,333 |
| small | 48 | 3,648 | 31,513 | 110,759 |
| Total | 869 | 11,669 | 65,240 | 240,472 |

### Faults through publication

The base has no such runner. In its separate checkout I added the
candidate files and seeded an extra stdout write immediately after each
cell. The probe fault after the first complete cell still gave the
expected diagnostic but leaked 579 bytes. The control caught it,
`8/9 controls passed, Python optimize=2`, exit 1. The intact runner
rejected every injected case with exit 1 and empty stdout. Each driver
fault edited a real adapter reply once. Panel faults used the same
replay command with changed input bytes.

| Seeded change | Observed rejection |
|---|---|
| Swap first two Paxos phase1a arguments | ordered-inputs |
| Replace first post-step state with reset | trace-exit, Spock 14, diverges at line 2 |
| Remove phase1a at reset | reset-observation |
| Remove phase1a on a refused probe | refusal-observation |
| Remove phase1a on a taken probe in W60 | probe-observation |
| No cells | inventory, 0 cells |
| Repeat the penultimate seed | walk-boundary, expected 200000004 |
| Reverse the last walk's input order | panel-digest |
| Drop the final 92-step KVS S60 walk | budget, 508 taken |

An abbreviated experimental flag gave exit 2 and zero stdout bytes.
Local evidence is under `/private/tmp/walk-budget-replay.fORIt0BZ`.
See commands.log, versions.log (tool SHA-256), build.log, capture.log,
first.log, recount.log, red.patch, red-full.log and control.log. The
control logs include each temporary forwarding executable's SHA-256.

The final `control` run on the fresh panel exited 0 and reported
`9/9 controls passed, Python optimize=2`. Its clean replay published all
18 rows with the same SHA-256 as the recording.

## Shortcuts

No requested cell or fault was skipped. GitHub DNS failed, so the remote
tip, issue and latest reviews could not be checked. Independent review is
pending. These are finite observations of the clean drivers and Spock's
[F0022 session interface](../../docs/F0022-in-process-driving.md). They
establish no theorem or full-corpus result. No Lean build, CI run,
mutant campaign, timing comparison or policy selection was performed.
