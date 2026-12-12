# Experimental walk streams for #200

Only KVS D60 and W60 produced identical complete inputs at both seeds.
S60 differed from each at step 5 or 3, well inside the first 60 steps.
These are clean generation observations. They give no detection result
or basis for choosing a policy.

## Capture pins

- D and W are D60 and W60 in `research/walk-dispatch/walks.jsonl` (DW)
  at origin/main `e820678ab84490817c1c2cb0f92d60f94db8b0dd`, from
  #236 (`71ab3b956e925aea0f33c4f5419ff214a6e944e9`).
- S is S60 in `research/walk-s60/walks.jsonl` (S) at codex/walk-s60
  `d9c13aa58cb27b7a1b2c890fc83a3a06b3eac7f1`. S:1 pins the entire
  DW file by SHA-256, including the spec and import hashes at DW:2,7,12.
  Both file digests match `research/walk-dispatch/README.md:84` and
  `research/walk-s60/README.md:63` at their respective revisions.
- DW:1 and S:1 agree on Vrai `2820aa0996ee7efcf5306a0b59ce1c318b0d0927`,
  testbed `3c672a881c9f5ded920aeb90b56f5dba8e2634f0` and binary SHA-256
  `1ffaa37dc257495182cc7e61d33aae8a6609c7c0fd82bf468d8497b1a8195cce`.
  The target/model headers pair paxos/three_ballots (DW:2, S:2),
  two_phase/three_rms (DW:7, S:5) and kvs/small (DW:12, S:8).

## Observed inputs

For each model and seed, compare ordered `[action, arguments]` pairs after
initialization. All 18 lengths and input hashes recompute and all ambiguous
lists are empty (`research/walk-dispatch/README.md:53-59` defines the hash).
D and W request 60 each. Prefix counts consecutive equal pairs from step 1
until the first difference or end. The shared window is the shortest of
the three actual lengths. Zeros count S selections with named weight zero
over the full walk and within that window.

| Target | Seed | DW lines / S line | Taken D/W/S | S requested | Prefix DW/DS/WS | Shared window | Zeros full/window |
|---|---:|---|---:|---:|---:|---:|---:|
| paxos | 100000000 | DW:3-4 / S:3 | 16/16/22 | 259 | 3/6/3 | 16 | 14/11 |
| paxos | 200000000 | DW:5-6 / S:4 | 11/12/17 | 70 | 8/2/2 | 11 | 5/3 |
| two_phase | 100000000 | DW:8-9 / S:6 | 5/10/9 | 38 | 0/0/5 | 5 | 3/2 |
| two_phase | 200000000 | DW:10-11 / S:7 | 7/8/7 | 266 | 0/1/0 | 7 | 1/1 |
| kvs | 100000000 | DW:13-14 / S:9 | 60/60/299 | 299 | 60/4/4 | 60 | 248/50 |
| kvs | 200000000 | DW:15-16 / S:10 | 60/60/97 | 97 | 60/2/2 | 60 | 1/1 |

All 12 Paxos and two-phase walks stopped early with `no_moves`. All six
KVS walks reached `limit`. W selected inverse, goal_path and uniform
respectively (DW:2,7,12). D is uniform (DW:1). Neither D nor W has
explicit zeros. Every S row's one-based `zero_steps` matches its inputs
and vector, including 248 of 299 selections at S:9 versus 1 of 97 at S:10.

At the pinned Vrai revision, `spock/crates/spock_engine/src/search.rs:2921-2942`
defaults missing weights to one and draws uniformly when the available
weights sum to zero. This explains how a zero can be selected. Verifying
the available actions at each pick independently would require offered
sets or state reconstruction (`research/walk-s60/README.md:41-46`).

## What equal steps support

Within each pair's shorter walk, every unequal pair already diverges.
No unequal stream is a strict prefix of its partner. At the three-way
window, two-phase seed 100000000 adds one tie. W and S agree for five
steps and split at six, after D stops. All other pairwise conclusions
survive clipping. KVS supplies no distinct W input exposure over D here.
S's extra 239 and 37 KVS steps have no captured D or W counterpart.

These seeds cover only the first walk of runs 100 and 200
(`docs/research/walk-baseline.md:117-119` at the base). Equal requested
lengths do not establish equal replay budgets. The planned 600-transition
comparison needs successive seeds, restarts after early stops and clipping
the final walk. Detection needs strict driver replay on fixed mutants,
probes and confirmed failures against clean controls. The separate 2 s
comparison also needs timing and setup charges
(`docs/research/walk-baseline.md:109-113,129-150`). None follows from
input equality, different prefixes or zero counts.

This audit adds no check. Any future check stays behind an experimental
flag with experimental help and docs until a promotion PR links both a
failure on a model that breaks it and clean full-corpus CI
(`AGENTS.md:23-30` at the base).
