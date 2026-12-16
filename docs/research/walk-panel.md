# Walk panel preflight for #200

**The panel passes the inventory and patch checks at the requested pin.**
All 76 viable diffs apply independently. Only D60 and W60 ship as Vrai
walk modes. No arm has passed end-to-end preflight.

## Sources and evidence boundary

- B is the pending [walk design](https://github.com/vrai-lang/vrai/blob/6ba383d3962f9b87e227b0f7527324a977c13aba/docs/research/walk-baseline.md)
  on codex/walk200 at 6ba383d3962f9b87e227b0f7527324a977c13aba.
  Its pins (lines 9–13), panel (79–87) and arm definitions (21–59)
  are proposals. Reconcile them with the reviewed head before freezing.
- V is B's Vrai 32eb6f732690a699022187942e58013575cc1a0e.
  This note's local origin/main is 1dcdd874c4ce5518dff6aa1114983f5b109ccafe.
  The walk CLI and W60 source agree across those revisions. The engine
  changed its empty-init check (base spock/crates/spock_engine/src/search.rs:1583–1589).
  Record which revision actually produced the binary.
- T is testbed 3c672a881c9f5ded920aeb90b56f5dba8e2634f0, also named in
  Vrai ci/eval/raftrs-ready.json:2.
  The commit became available locally during validation. GitHub DNS failed
  for remote refresh and issue/PR checks. Review status is from the brief.
  No recalled results count here.
- L is testbed 02fbef574b03a41662f2494d496e569c01f110b7.
  I read committed blobs without changing the testbed checkout.

## Observed on T

| Target | Walk model | Inventory in eval/mutants | Rows | Viable | Applied and changed | D60 steps taken |
|---|---|---|---:|---:|---:|---:|
| paxos | three_ballots | paxos.json:1–408 | 40 | 32 | 32 | 16 |
| two_phase | three_rms | two_phase.json:1–228 | 22 | 16 | 16 | 5 |
| kvs | small | kvs.json:1–338 | 33 | 28 | 28 | 60 |

The inventory procedure below gave 76 distinct IDs, 19 excluded rows and
SHA-256 **445b77df24c4103f906f90795693a283127efd3936ea71826fca85a81bc0d85c**,
matching B:79–84. Apple patch 2.0-12u11 returned success for all 76 fresh
copies, with distinct resulting bytes within each target. No build or
behavioral equivalence follows. These are the SHA-256 values of T's raw inventory and clean implementation blobs.

| Target | JSON | Rust |
|---|---|---|
| paxos | 8ce71774b5460b6f7124a506b13202f86a11e8b2fe46cc5ca5c49c12ee6a1fef | c0a716c4345703dd951b2604a4c48ac48c3f4dabb29b38bdb748f239777bc282 |
| two_phase | 46b95ae5d1389ff1f9ee5c3b16a01ad834762b9d8d13d8e3bcdf0d6fd2f8fc24 | ca12202680159725bdfb93d51492d8e372f6dd8be42de1618801923b4f5176e0 |
| kvs | dd1683e72771f2139e2e3b30f2cf147a3b21fbb8da68caf366f02134223c85c7 | b60690bca11be61400b77927a36012067e29bb3cfbec11a9b45dbd074b2b7b78 |

The D60 smoke used the byte-identical spec trees from testbed
890601b2a231481ed7331ac272c8feaec3bfbf9e (verified against T). It covers one generation per model at seed 100000000, limit 60,
with an existing debug executable (SHA-256
017d03e5e7f27e861af1ab2235f217e303b71531b7b9b4b4a447e5f4fc2f2d39,
source unverified). All reported uniform. The first two stopped with
no moves. Paxos initially failed twice with missing imports until both
siblings were present (T specs/paxos/paxos.spock:26 and voting.spock:12).
An existing release executable (SHA-256
619c7b8505f873f081ef2de6788c347d732e103e033f487d4491648549274ba2)
rejected the uniform option on all three calls before parsing.

## Policy availability by source inspection

V paths start at spock/crates/spock/src. Testbed paths start at the repository root.

| Arm | Available part | Missing connection or check |
|---|---|---|
| D60 | V walk_cmd.rs:42–52,75–107 selects explicit uniform. T crates/harness/src/shrink.rs:768–780 does so for empty weights unless overridden. | Clear walk overrides. Verify reported scheme and 60-step limit. Bare walk can derive W60. |
| Saved R | T crates/harness/src/eval.rs:681–702 regenerates inputs from seed, length and weights and supports parallel corpus replay. | T eval/corpus3c.py:39–40,63–68,107 requests obsolete families and passes six arguments to the five-argument batch helper in eval/reach.py:95–112. Rebuild the guard selector, persist ordered inputs, replay once serially, then fill with D60 (B:25–34). |
| W60 | V w60.rs:149–184 derives from guard search and calibration. T crates/xtask/src/eval.rs:535–536,559–577 loads a weights file. | Replace legacy derivation (T eval/reach.py:115–125 requests actions). Freeze V's selected vector per model and block. Distinguish a uniform winner from an error fallback (V walk_cmd.rs:83–105). Compare ordered inputs against D60. |
| S60 | T crates/harness/src/eval.rs:558–603 samples the whole mask, included weights and length 30–300 in order. | Replace the action coverage request in T crates/xtask/src/eval.rs:651–674. Freeze a nonempty declaration-order step list, check membership against guard witnesses plus unreachable names, retain explicit zeros. Missing weights default to one. |
| L60 | L eval/targets/learned/lw.py:119–183 contains Luce fitting and training. The learned directory is absent on T. | Replace conditions, action IDs and action discovery (same file:29–36,55–69,101–106). Use full guards/writes plans, preserve offered sets and first-visit prefixes. Private action keys from one-based taken steps depend on review. Freeze learned weights by model and slice. |

## Proposed Vrai justfile recipes

These are recipe specifications for implementation after review. No recipe
ships with this note. Run in order and retain a manifest and per-ID errors
even on failure.

1. **walk-panel-inventory** takes the read-only testbed repository and exact
   T commit. Require the commit object and export its tree to private scratch.
   Read the three JSON files in table order. Check protocol, implementation
   path (crates/consensus/src followed by the target name and .rs), and
   boolean viability. Select only true rows, require diff changes and unique
   IDs. Sort within each target by ID bytes, concatenate UTF-8 IDs each
   followed by one LF, including the last, with no headers. Require the
   counts and digest above. Record raw file hashes separately since ID
   equality cannot detect edited diffs.
2. **walk-panel-patches** consumes that manifest. For each ID restore the
   pristine target bytes in isolation. Feed the decoded diff to patch with
   the explicit implementation path, forward only, silent, no mismatch
   backup and rejects to stdout (T crates/xtask/src/eval.rs:1178–1203).
   The second header describes the mutation (T eval/mutants/kvs.json:13–14).
   Require success and changed bytes. Log tool version, diagnostics and
   before, diff and after hashes. Flag duplicate outputs for investigation.
   Keep every survivor. A failed patch blocks the panel.
3. **walk-panel-controls** takes the verified manifest, reviewed Vrai and
   runner revisions and L. Build locked release tools, clean drivers and
   each mutant once in isolation. Hash binaries, toolchain and transitive
   specs. Clear SPOCK_WALK_ARGS and SPOCK_VM. Check uniform, explicit
   weights, weight reporting and full walk plans. Parse the walk models
   (T eval/reach.py:26–30, especially Paxos three_ballots). Require complete
   clean reference searches and reviewed guard fixtures before selection.
   Freeze clean setup independently for both blocks using B:117–127.
   Repeat seed 100000000 and a block B seed of 200000000 per model and
   arm, comparing inputs and setup records across repeats. Check saved
   order and refill, swarm mask and length, learned slice and W60 outcome.
   Require strict clean passes with fresh drivers and the same probe domain
   (T crates/harness/src/eval.rs:249–285). Report identical streams as such.
   Never substitute another policy for a failed dispatch.

The runner still needs cell-local probe deduplication, transition accounting
across early stops, last-walk clipping, monotonic deadlines during generation
and probes, and exact prefix/probe capture for two fresh confirmations on
each side (B:104–113,129–150). T crates/harness/src/eval.rs:607–644
limits walk count and logs whole-walk outcomes. Exercise timeout, empty
walk, setup exhaustion and replay error paths before timing. Block on
invalid cells and rerun the repaired paired block without dropping IDs.

## Open decisions

Josh and reviewers still need to settle guard-form credit and private
action features (B:61–75), confirm the runner pins, reuse horizon and
decision rules (B:131–177), and authorize any campaign or retirement
separately. Recompute affected fixtures and manifests if review changes
the design. No policy recommendation follows from this check.

## Shortcuts

Adapter implementation, builds, strict replay, calibration
and both 15,200-cell budgets remain open under #200 (B:191–215). The risk
is admitting stale patches or comparing unintended policies. Close preflight
only with the pinned manifest, all builds and five verified dispatches per
model. No campaign or Lean build was run.
