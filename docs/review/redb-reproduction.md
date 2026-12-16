# C8 redb reproduction at testbed #44

**Status.** The [reading packet](headline-claims.md) limits C8 to the three
corrected certificate runs below. The excerpts still pin `4fe6f53`.
[#259](https://github.com/vrai-lang/vrai/issues/259) tracks moving those pins
and reconciling the property inventory. The eviction-enabled `cert` in the
historical excerpt has an unbounded pending sequence at the tested revision
even with three versions. Testbed [PR 48](https://github.com/joshvera/conformance-testbed/pull/48)
proposes bounding that queue and reports a Spock search. A certificate for
that case remains open. The narrowed C8 wording is unsigned: Josh decides
whether to sign it.

## Corrected runs

All four IR exports succeeded. `VMAX` bounds version IDs, `NV` counts
values per key including absence, and `EVICT` allows early writeback.
The cut `at` ranges from 0 through 15, the first I/O not performed.
At or beyond the length of the operation list there is no crash.
Reorder can retain any subset of unsynced writes in order, including
the early-page alternatives in `survivors`. Despite the README's
description of immediate durability, `Strict.io` (lines 158–174) drops
unsynced writes on failure and ignores evictions.

| Model | Disk | VMAX / NV / EVICT | Search, distinct / generated | Binary emission, edges | IR-bound Lean chunks |
|---|---|---|---|---|---|
| `cert_strict` | Strict | 3 / 3 / true | pass 109,739 / 221,591,784 | pass 233,049 | 16/16 pass |
| `cert_noevict` | Reorder | 3 / 3 / false | pass 241,006 / 88,827,181 | pass 489,039 | 16/16 pass |
| `cert5` | Reorder | 5 / 2 / false | pass 3,628,563 / 804,519,694 | pass 7,901,755 | 16/16 pass |
| `cert` | Reorder | 3 / 3 / true | budget 678,505 / 1,761,499,595 | no closed graph, not emitted | 0/16, incomplete |

Only `cert` had a search cap. Spock exited 150 with cause `budget`,
`stopped after 678505 distinct states (limit 500000)`. It checks the
limit at level boundaries (459,188 at depth 6, 678,505 at depth 7).
Those are partial counts. No emission or Lean process was run on this
prefix. The other models ran without a time or state cap.

| Model | Search s / peak RSS bytes | Emission s / peak RSS bytes | Lean span s / max child RSS bytes | Binary bytes |
|---|---:|---:|---:|---:|
| `cert_strict` | 248.224 / 163,938,304 | 124.325 / 3,582,689,280 | 3,090.046 / 683,425,792 | 6,163,274 |
| `cert_noevict` | 80.198 / 303,824,896 | 26.557 / 3,528,179,712 | 620.940 / 344,014,848 | 13,469,690 |
| `cert5` | 138.116 / 3,321,692,160 | 155.904 / 24,927,715,328 | 6,705.801 / 3,997,810,688 | 211,779,553 |
| `cert` | 735.276 / 501,465,088 | n/a | n/a | n/a |

The 16-core, 128 GiB Mac had a reserved window. The runs were serialized
by stage, one emission at a time. Host load still varied sharply and the
system swapped during the small emissions. The sandbox denied `nice` and
`time -l` could not query the clock rate. Timings are observations under
contention, unsuitable as benchmarks. Lean span runs from first start
to last exit including pauses. Strict ran 0–3 together, then 4–15
after the larger Spock runs. The first four peaked at 652,886,016 bytes
per child and `memory_pressure -Q` reported 86% free before scaling.
No-eviction used eight workers. For cert5, chunks 0–3 peaked at 3,997,810,688 bytes
per process. With 86% free reported after that batch, chunks 4–9 and
10–15 ran in groups of six. Swap-outs stayed flat during cert5 replay.

### Reading the historical table

[The README at #44](https://github.com/joshvera/conformance-testbed/blob/890601b2a231481ed7331ac272c8feaec3bfbf9e/eval/redb/README.md#L125-L142)
reports Strict 111,811 states / 1,872,905 edges / 219 s, no-eviction
243,022 / 3,629,638 / 364 s, and cert5 3,786,132 / 49,301,319 / 39 min
(1.18 billion generated, 221 MB binary, 89 s and 30.6 GB to emit).
Those runs predate eviction, the changed crash projection and the page
guard. Today's Strict inherits `EVICT=true` even though it ignores
`Evict`. The extra choices still change work. The corrected model
changes which down states coincide and excludes some transitions.
These runs do not isolate the contribution of each change. The old
467,797-state observation for eviction had no certificate. The repeatable
abort path and current budget result rule out using it as a bound here.

There are three different counts. Search counts generated choices.
`spock_engine/src/live.rs` removes self-loops and deduplicates targets
before the binary is written. Lean's `SpockLoad.lean` constructs target
rows only for the chunk's nodes here, retaining repeated non-stuttering
successors. Summing the 16 reported edge counts gives 103,453,570
(Strict), 33,318,979 (no eviction) and 408,032,626 (cert5).
At `80189d3`, `formal/Cert/Main.lean` also printed a per-chunk count
and the workflow displayed one chunk per job. The README gives no raw
edge-count provenance. Its column cannot be assumed to count unique
binary edges or full runs of the corrected models.

## What changed

Write U(x,d) for an up state showing pair x with durable pair d, and D(w,d)
for a down state. Both stores start at U((0,0),(0,0)). A returning commit
changes the visible pair atomically, advancing d on a durable commit. A
returning check makes the visible pair durable. Halt preserves both pairs
and goes down. Open takes D(w,d) to U(d,d).

* At `4fe6f53`, a crash from U(x,d) could reach D(x,d) or D(x,y) for
  **any** pair y drawn by `next`. It discarded the evidence of which write
  was interrupted. Even losing every durable commit or inventing one key
  while idle could look like a legal crash.
* At `890601b`, a crash from U(x,d) reaches D(w,d) or D(w,w). The abstract
  action still quantifies over all w. The same w must now appear in the
  post-state. The concrete interrupted commit records its arguments in
  `a,b` even on power loss, and an interrupted check retains the visible
  pair. `as_store` copies those fields and takes d from `hist` at the
  in-memory primary while up or the primary selected by `served(img,base)`
  while down. This makes the mapping and the recovery algorithm part of
  the argument. The abstract state alone does not authenticate a write
  against client inputs or distinguish a halt from a crash writing x.

### Counterexamples

The same #44 `breaks/torn.spock` expects a step failure. Against the
historical store Spock returned `ok` (42 distinct, 169 generated, exit 1
because the expectation failed). Against #44, `crash(1,false)` from the
initial state left (0,0) down with durable (0,1). Neither the previous
durable pair nor the retained write is (0,1). Spock found
`step_property` on `refines store::main via State::as_store` (exit 0).

In a separate copy the supplied patch removes the page guard in `check`
and adds `break_check_skips_pages` extending `cert_strict`. Spock found
the same named step failure (exit 0, depth 4, 12,414 distinct, 5,991,307
generated). The trace has three actions.

1. `commit(0,1,false,false,0)` returns with pending version 1.
2. `check(2)` returns after writing and syncing a one-phase primary for
   version 2 with data (0,1). Only version 0 has pages. The mapping now
   says (0,1) is durable.
3. `commit(0,1,false,false,0)` loses power before its first I/O. Recovery
   sees no pages for version 2 and selects slot 0, serving (0,0). Both
   allowed pairs are (0,1). The violation is already visible **down**,
   before an open. The original guard requires pages when the pending
   data differs from the durable data.

### Why VMAX does not bound cert

In #44 `specs/redb/redb.spock` lines 122–139, 197–210 and 416–431, choose
`abort(0,0,7)`, zero grows, mask 1 and no trim. The body is just
`Evict(-1)`. Power stays on. Reorder appends the operation to its
`pending` sequence without syncing. No other field changes. Starting at
init, repeat this choice k times to get k entries, still up at n = 0.
Different lengths are different concrete states. There is no view or
constraint collapsing them. This is a source argument about exploration,
not a crash-safety counterexample or a Lean theorem.

As a finite check, Spock matched init plus 16 such aborts (17 states,
64,513 generated). `cert_noevict` diverged on line 2 (exit 14).
The model bound guards commit, check and reopen. The comment that
nothing is enabled at the bound overlooks audit and, while up, abort.
All four models disable deadlock checking. No progress claim follows.

## Inputs and compatibility

Offline on arm64 macOS. The Vrai review base is
`c3ce108c7e980d62400bcb0543adba4910813ad7` (includes `f36bfd5`).
The supplied testbed checkout was at `aff932646694e5640bebb94c131ea4328037b108`
with untracked files. Only committed objects in clean local clones were used
for the models.

| Role | Commit |
|---|---|
| Historical C8 | `4fe6f535acebe1cfb04239606b2497d62ad8f519` |
| Corrected testbed | `890601b2a231481ed7331ac272c8feaec3bfbf9e` |
| Campaign testbed | `8ccdb07cfd205de5526f1f7325e10e33b9ab3419` |
| Earlier three-version testbed | `ea85613b8297eced48b2310fb3ad366df8fe77f2` |
| Earlier cert5 testbed | `301244048eb1411d515bd0a20380adb8d3aff02f` |
| Vrai three-version dispatch | `a5f3b9198b03fea238876e35d99e5c0863ad83df` |
| Vrai cert5 dispatch | `80189d34ae6849bf5a43924d59279ff7f8b7fb4a` |
| Vrai campaign and #44 breaks workflow, local replay tools | `9053281b960eb7ee2c17f5bc47ec2058ce69404a` |

Vrai's historical `ci/redb/dispatch.json` pairs `a5f3b91` with `ea85613`
and `80189d3` with `3012440` (4 jobs × 4 chunks). Only dispatch and
workflow files differ between those Vrai revisions. The earlier three-version Reorder
model was called `cert`. Neither testbed had eviction. The campaign's
two source files match historical C8 byte for byte. I checked IR export
from the earlier sources with the supplied 9053281 binary, including
`3012440`'s `cert5`. This does not replay their old certificates. The #44 merge and the
claims draft's `327384b` have the same `specs/redb` tree,
`74016820d7af761233c74b3cd59fb7da05a55f9f`.

For #44 I built the `interface`-compatible 9053281 Spock 0.13.0 (Rust
1.97.1, locked, offline) for export, search and binary v3 emission, and
its matching `formal/Cert` executable (Lean 4.36.0, `611c117`). The default
Rust 1.94 failed the minimum version check. I used no source adaptations.
The four independent IR exports name `redb.spock` and `store.spock`, bind
the disk through the constructor called by `State::init`, and have one
refinement, index 0, with no fairness. Spock's parsing and lowering are
trusted here. A successful compiled Lean run checks the supplied IR,
without a kernel reduction of this particular certificate, a Pipeline
proof of the export, or a guarantee about a redb binary.

## Artifacts and SHA-256

The local run directory is `/private/tmp/redb8.EbKosnj7`. Preserve
`out/` (binaries, IR, manifests, logs, timings and source checksums),
`negative/`, the rerun scripts and `SHA256SUMS` through independent
review and Josh's disposition. The inventory also covers the two built
executables. From that directory run `shasum -a 256 -c SHA256SUMS`
before replay. Each `out/MODEL.manifest.json` binds the checker, IR and
binary digests to 16 rows in index order with timings, peak RSS and
hashes of the individual log and process record. No manifest or binary
exists for `cert`. The bundle contains only this record. Temporary
storage can be purged. For longer retention copy the run directory to
local archival storage and verify the inventory there. If lost, rerun
from the pinned commits and record new digests. Timestamps, paths and
parallel enumeration can affect artifact hashes.

```text
fae1444913b49a48ba53e1e8bfd9683ff4f225a1730b625f3e03d31e3bc87609  historical redb.spock
72fa5419a956fd1a1d1d2d356ce67ae99beed1852798233cecd742c56db087fd  historical store.spock
b05996acb969f1bbd83b2347e0ebd2286dffca44c99d01109e46de91dc9423bd  corrected redb.spock
f028f7e7f02873aa618cee87f4badc880bc3b4025e75f176c158f142bc360424  corrected store.spock
5152c554ea145e170eec7520558b0e2f5c910d5b389ae14a679a10ef2688a3cd  breaks/torn.spock
5801a169ce2e0301d5b3aa607d5a03408e5e11a2e7ce1bf81d7250d5cf6d5e08  breaks/check-skips-pages.patch
56fe4054c326caa393cf66c0cba0417c6529ff8ebb3b2827ff3f8e2f63d9e2c0  patched redb.spock
0f99966565d2a8e40ef7f941f0aeff908c09c656fb7f20d60a67697b135a82b3  supplied spock
c58398eecce8613c59ffb8e3aab6f9108b38918894e879edd84abb2da4af314d  rebuilt spock
9faa78ab6e5204f6150b2aad426b0bcced371f9750bfd3dad6059f3de0859791  rebuilt spockcert
8ce0211b03a437cbb8b3f2c0d74599763d043b61b2fd51bcae516d7d222bc7ae  cert_strict.ir.json
d5960f986f3d617d4abe9724a94627f6f8a274a05b1f51c95ed96764566f4730  cert_noevict.ir.json
6d9b949055588ecb5b582df33d31bd2b6eb003ca0ae5f3c5c0dd0ea1b7a43d96  cert5.ir.json
825fcef5bf5a2fdb40b1f31c105e4a65c825132a6d10c46c6caef7b81318f705  cert.ir.json
79936884fe74e2bd9e86c04f95af1e224bd85f904f8470665a14e79d8683c5dc  aborts.jsonl
704571da0a56115202338e62f7668cc47f4637cc79b6329e05036909c68e953e  cert_strict.bin
a432f01f76666827112c3c696e1849d073f2e3171afbf8c9fb7783184d81d372  cert_noevict.bin
d4e19b2b488be28007e54f87a8ce1520a7c3ab5531e44e95336718f3f954c4a9  cert5.bin
ed080ee61f4adb032ccbf7232d05733d445f9337133b57a8b3a5de801157c899  cert_strict.manifest.json
6be54a2e4bacf50086dd1e7d84eea4d056f1c70d627bcc0d5d8768f56afd2848  cert_noevict.manifest.json
016f57177c7bcee8ab5740395258967a3790b2596df3a4d4f4211a0fd72249e7  cert5.manifest.json
7bf81dcae4452a9e8dbdc496536950288db2a395e9d1b0bf4ca2662ecf72d148  SHA256SUMS
```

## Offline rerun

Use an empty temporary directory, the local Git object stores, cached Cargo
crates and installed toolchains. Run the commands from that directory unless
a subshell changes it. Use a fresh output directory for each attempt.
Do not combine logs across attempts. The following shell variables also
name the original artifact layout. Run each block separately and check
expected nonzero statuses in the controls.

```sh
R=$(mktemp -d /private/tmp/redb8.XXXXXXXX)
cd "$R"
V=/Users/vera/github/vrai/.worktrees/codex/redb8
T=/Users/vera/github/conformance-testbed
O="$R/out"
mkdir "$O"
export CARGO_NET_OFFLINE=true
clone_at() {
  git clone --local --no-hardlinks --no-checkout "$1" "$2" &&
  git -C "$2" checkout --detach "$3" &&
  test -z "$(git -C "$2" status --porcelain)" &&
  git -C "$2" rev-parse HEAD
}
clone_at "$V" tools 9053281b960eb7ee2c17f5bc47ec2058ce69404a
clone_at "$T" old 4fe6f535acebe1cfb04239606b2497d62ad8f519
clone_at "$T" corrected 890601b2a231481ed7331ac272c8feaec3bfbf9e
D="$R/corrected/specs/redb"
shasum -a 256 old/specs/redb/*.spock "$D"/*.spock "$D"/breaks/*
(cd tools/spock && cargo +1.97 build --offline --release --locked -j 3 -p spock-cli)
(cd tools/formal/Cert && LEAN_NUM_THREADS=3 lake build spockcert)
S="$R/tools/spock/target/release/spock"
L="$R/tools/formal/Cert/.lake/build/bin/spockcert"
"$S" --version
```

Check the hashes above. The control uses the same breaking model in two
different source roots. Read `outcome` separately from `passed`.

```sh
cp -R old/specs/redb historical-torn
mkdir -p historical-torn/breaks
cp "$D/breaks/torn.spock" historical-torn/breaks/
cp -R "$D" mutant
(cd mutant && git apply --check breaks/check-skips-pages.patch &&
 git apply breaks/check-skips-pages.patch && shasum -a 256 redb.spock)
(cd historical-torn && "$S" check --workers 2 --json --no-cache --root . breaks/torn.spock)
(cd "$D" && "$S" check --workers 2 --json --no-cache --root . breaks/torn.spock)
(cd mutant && "$S" check --workers 2 --json --no-cache --model break_check_skips_pages redb.spock)
(cd "$D" && "$S" walk --json --model cert --steps 3 --seed 1 redb.spock) > "$O/walk.json"
python3 - "$O/walk.json" > "$O/aborts.jsonl" <<'PY'
import json, sys
with open(sys.argv[1]) as f:
    initial, step = json.load(f)["trace"][:2]
assert step["action"] == "State::abort" and step["args"] == [0, 0, 7]
pending = step["state"]["disk"]["pending"]
assert pending == [{"Evict": -1}]
print(json.dumps(initial))
for k in range(1, 17):
    step["state"]["disk"]["pending"] = pending * k
    print(json.dumps(step))
PY
(cd "$D" && "$S" trace --json --model cert redb.spock "$O/aborts.jsonl")
(cd "$D" && "$S" trace --json --model cert_noevict redb.spock "$O/aborts.jsonl")
```

### Search, emission and independent replay

Run one stage at a time in a reserved compute window. The original runs
used Python `os.wait4` on each child, wall seconds from launch to exit,
and Darwin `ru_maxrss` in bytes. The paths, statuses and measurements
are in `out/*.stats`. Use the same cwd and relative spec name for stable
IR paths. The controls above run separately. Use Bash for the loop.

```bash
cd "$D"
for m in cert_strict cert_noevict cert5 cert; do
  "$S" check --workers 8 --no-cache --model "$m" --ir-json "$O/$m.ir.json" redb.spock || exit 1
done
for m in cert_strict cert_noevict cert5 cert; do
  workers=2
  cap=()
  case "$m" in
    cert5) workers=8 ;;
    cert) workers=8; cap=(--max-distinct 500000) ;;
  esac
  "$S" check --workers "$workers" --no-cache --model "$m" "${cap[@]}" --json redb.spock \
    > "$O/$m.search.log" || { echo "$m incomplete"; continue; }
  "$S" check --workers 8 --no-cache --model "$m" "${cap[@]}" --certificate "$O/$m.bin" redb.spock \
    > "$O/$m.emit.log" || { echo "$m emission failed"; continue; }
  shasum -a 256 "$O/$m.ir.json" "$O/$m.bin"
done
```

Require one matching `ok` report, `passed=true`, empty `unchecked`, and
agreement between search and emission counts. Inspect IR `files`,
`model.name`, `consts`, `model.refinements`, and the disk constructor
bound in the init action. For each binary, read the little-endian u64 at
offset 16 after `SPOCKCRT`, version 3 and reserved word. Decode that
many bytes at offset 24 as JSON. Check the header's `spec`, `model`,
`refinement` and equality of `program` to the separately exported JSON.
Recheck source hashes before and after emission.

A reviewer can skip the searches by copying the retained binaries into a
fresh output directory, checking their SHA-256 and regenerating the IR
from the clean corrected checkout. For a sequential replay use the
following with each available model. For parallel replay split the same
indices across workers, starting with at most four, using separate fresh
logs. Never mix inputs or count a retry as a second success.

```bash
set -e
for m in cert_strict cert_noevict cert5; do
  mkdir "$O/$m.replay"
  for ((j=0; j<16; j++)); do
    "$L" --chunk "$j/16" --ir "$O/$m.ir.json" "$O/$m.bin" > "$O/$m.replay/$j.log"
  done
  python3 - "$O" "$m" <<'PY'
import pathlib, re, sys
root, m = pathlib.Path(sys.argv[1]), sys.argv[2]
n = {"cert_strict": 109739, "cert_noevict": 241006, "cert5": 3628563}[m]
indices, fps = [], set()
for log in (root / (m + ".replay")).glob("*.log"):
    match = re.fullmatch(
        re.escape(str(root / (m + ".bin"))) +
        r": pass \(chunk (\d+) of 16; the certificate passes when all 16 do\): "
        r"refinement 0 of 1 \(refines store::main via State::as_store\); "
        r"ir fingerprint (\d+) \(64-bit, not a digest\); (\d+) nodes, \d+ edges, "
        r"0 spec fairness instances, 0 helpers; load \d+ ms, check \d+ ms\n",
        log.read_text())
    if not match or int(match[3]) != n:
        sys.exit(f"failed or unexpected verdict in {log}")
    indices.append(int(match[1]))
    fps.add(match[2])
if sorted(indices) != list(range(16)) or len(fps) != 1:
    sys.exit(f"incomplete {indices}")
print(m, "16/16")
PY
done
```

`Cert/Spock.lean`'s `certifyChunk_all` relates **every** index at fixed
positive k to `certify` on one world and file. Require exit 0 and a bound
pass for each j in 0–15 exactly once on the same inputs. The printed
64-bit fingerprint is diagnostic. It does not replace `--ir` or SHA-256.

For the negative control, in a separate disposable directory,
`head -c 128 "$O/cert_strict.bin" > cut.bin`
produces SHA-256
`018f0cdb3b61889296796c5ee7b5147dcc91a8c1e09c13cd162d66ed56f85d7d`.
`"$L" --chunk 0/16 --ir "$O/cert_strict.ir.json" cut.bin` exited 1 with
`the file ends early (at byte 24, need 132324)`. In a disposable
directory, a genuine passing chunk 0 alone failed aggregation, as did
two copies of that pass under different filenames. The real 0–3 batch
also failed completeness before the rest ran. For each full set, the
replay script above rejected a missing log, a repeated index in its
place, and a failed verdict in its place.

### Packet control

In a disposable clone of Vrai at the review base, with `T2=$R/corrected`,
`python3 tools/review/review.py check --testbed "$T2"` passed with the
original pins. Temporarily replacing the three redb revisions in
`docs/review/items.toml` with the full corrected SHA, leaving the packet
alone, made that command exit 1 on `redb.store`. The other two bodies are
unchanged. The checker compares excerpt text, so an old link alone does
not trigger it. Running `python3 tools/review/review.py render --testbed "$T2"`
then the same check gave `review: ok`. The C8 links became lines 1–76,
492–497 and 533–541. Rendering also refreshed unrelated Vrai links.
None of this disposable diff belongs in the unresolved packet.
The tool reads pinned Git objects, skips pinned items in sign-off
comparisons, and does not validate certificate hashes or chunk coverage.

## Shortcuts

None approved or taken. The eviction run failed to close. Keep C8
unresolved until there is evidence for the intended model or Josh
approves a narrower claim. Any change to the model or guarantee needs
its own decision. No human review or signature is recorded here.
