# Plain Spock after NV0

**Two of 220 models and 30 of 160 lifts changed proof kind.** Every one
stopped at the new `init_nonempty` check in both post-NV0 runs. Five were
failures and 27 were undecided. Four more lifts were already unknown and
now stop earlier. Both post runs agreed on all proof kinds and memberships.

This compares the current measurements at [a479346c](../corpus.tsv)
and [dca66e3a](corpus.tsv), the merge of main at `a86e01e3` into `cc8af396`.
It uses the first cold pass of each build, including all timeouts. The specs,
model hashes, lift caps, IR classes and frozen learner data match. The
historical spike is a separate reference in [changes.tsv](changes.tsv).

## What changed

* **Empty initial states.** The assumptions-only models `simple_math.seven_values`
  and `sums_even.mc` went from proved 0/0 to failed 0/1. Both explicit checks
  returned ok with **zero** distinct states. Both became E-eligible under the
  existing rule. Their graded exits stayed 15. The `sums_even.mc.MAX_NAT` lift
  failed at 1. Both `cat` lifts failed at BOXES = 2, where the admitted
  `ObservedBox` range `2..BOXES` is empty. All three lifts left the controls.
  The six existing `init-fails` lifts in UR concern invariants at initialization
  and are unchanged.
* **Undecided prerequisite.** Of 31 lifts that stopped with one unknown at
  `init_nonempty`, 14 were proved, 13 failed and four were unknown before.
  In pass one, 30 reported timeout and FIFO reported incomplete quantifiers.
  These results give no evidence that the old induction failures were fixed
  or that initialization is empty. They identify where the new prover stopped.
  The older `nv0` column still runs the separate dump-based emulation. It
  stayed unchanged, including `holds` on both cat lifts and no `impl State`
  on the assumptions-only models. Use `failing_kinds` and `prove_detail` for
  the native result.
* **Different obligations.** Both `checkpoint_coordination` models and their
  MAJORITY lifts stayed failed, with 826 → 850 obligations and more
  `node_recovery` failures in both runs. The same PR changed small range
  maps to store chains (`72faa4c3`). This model builds maps over
  `1..=MAX_LOG` with MAX_LOG = 3. The extra obligations are consistent with
  that encoder change. A successful native prerequisite adds no counted
  obligation. These runs do not isolate the encoder commit.
* **Deadline sensitivity.** The other eleven changed corpus rows and two
  changed lifts retain their proof kinds and totals. The tables below mark
  rows that varied within either cold pair as *variable*. This establishes
  sensitivity of the row, without explaining every changed count.
  *Unattributed* means the remaining change in decided obligations repeated
  within each pair. Neither row shows a native NV0 stop. See
  [pre-NV0 cold runs](../cold.md) for the 750 ms CTI query limit, shared
  four-second triage budget and five-second proof deadlines.

## Lists and coverage

“Edited” counts shared keys whose row changed. Additions and removals are
separate. Each control that moved appears in the lift table below.

| Current table | Pre | Post | Added | Removed | Edited | Interpretation |
|---|---:|---:|---:|---:|---:|---|
| [R](R.tsv) | 20 | 20 | 0 | 0 | 1 | stale_shrink.patient_too_short proved one more obligation |
| [E](E.tsv) | 34 | 34 | 0 | 0 | 1 | lamport_mutex.three_procs reported two more failures. The fixture keys are frozen |
| [UA](UA.tsv) | 32 | 41 | 9 | 0 | 9 | Two empty cat lifts and seven undecided controls joined |
| [UB](UB.tsv) | 27 | 35 | 8 | 0 | 11 | One empty sums_even lift and seven undecided controls joined |
| [UR](UR.tsv) | 17 | 17 | 0 | 0 | 1 | checkpoint_coordination.failure.MAJORITY changed diagnostics |
| [U_controls](U_controls.tsv) | 23 | 6 | 0 | 17 | 0 | Three failures and fourteen unknowns left |
| [H](H.tsv) | 5 | 5 | 0 | 0 | 0 | Identical |
| [DI](DI.tsv) | 5 | 5 | 0 | 0 | 0 | Identical |
| [PC](PC.tsv) | 2 | 2 | 0 | 0 | 0 | Identical |
| [V](V.tsv) | 19 | 19 | 0 | 0 | 0 | Identical |
| [corpus](corpus.tsv) | 220 | 220 | 0 | 0 | 15 | 205 identical |
| [U](U.tsv) | 160 | 160 | 0 | 0 | 38 | 122 identical |
| [changes](changes.tsv) | 69 | 101 | 32 | 0 | 15 | Comparisons with the historical spike |

Of the 32 new historical differences, 29 involve the new prerequisite,
two are checkpoint lifts and one is stale_shrink. Across all 101 keys,
59 cite proof results, 35 cite candidate or explicit-check evidence,
20 cite the current U partition, ten cite cap selection and six cite IR
classification. Reasons overlap. The spike lacked the sums_even binding.
Missing historical learner results remain unavailable on 166 corpus rows,
91 lifts and both PC probes. No learner ran.

Post-NV0 corpus totals are 70 proved, 88 failed, nine unknown, 52 encoding
errors and one wall timeout (`yo_yo.five_nodes`). Of the lifts, 99 are
in the four lists, 60 are unencodable and one is unavailable after Z3
exited with SIGSEGV (`dining_philosophers_pcal.five.NP`). The three
disruptor SIZE proof timeouts are counted in UB. The emulated query for
`bakery.two_procs` timed out. These limitations also occurred pre-NV0.

## Cold check

Both generations exited 0. The recursive diff exited 1. All 13 files agreed
on keys and order. Nine were byte-identical. The only changes in pass two were

* [corpus.tsv](corpus.tsv) had different CTI counts for eight rows, shown
  in the last column below. No failure labels or proof counts changed.
* [U.tsv](U.tsv) had a timeout instead of incomplete quantifiers for
  `fifo.three_messages.Q_LEN` and an ok check instead of a 20 s timeout
  at 3 for `nbacc_ray97.two.N`.
* [UA.tsv](UA.tsv) repeated the FIFO reason change. Six reason strings
  in [changes.tsv](changes.tsv) changed with FIFO and five CTI rows.

## Reproduce

Spock 0.15.0 (dca66e3a), Z3 version 5.4.2 - 64 bit, Darwin 27.2.0 arm64,
Python 3.14.7, rustc 1.97.1 (8bab26f4f), Cargo 1.97.1 (c980f4866).
The [shared flags and limits](../pins.py) and [component commands](../README.md#reproduce)
apply with `--pins post_nv0` on each Python measurement command.
Table and lift ran concurrently with four jobs each, followed by serial lists.
Each proof used `--json --no-cache --workers 1 --timeout 5` with a 180 s wall
limit. Lifts and hand probes added `--ignore-expect`. Explicit and symbolic
checks had 120 s, rebounds 20 s. The emulation used a 300 s dump limit,
10 s per obligation and Z3 -T:20 with a 30 s wall limit.

The release was built at the clean merge. The two runs used the scripts
from `10be96d1` in the same checkout.

```sh
(cd spock && cargo +1.97 build --release --locked --offline -p spock-cli)
python3 -B research/unbounded-liveness/regenerate.py spock --pins post_nv0
python3 -B research/unbounded-liveness/regenerate.py spock /private/tmp/l0-post-second --pins post_nv0
diff -ru research/unbounded-liveness/post_nv0 /private/tmp/l0-post-second
```

The diff ran before this report was added. To repeat from a later checkout
without changing any tracked results, run from the repository root.

```sh
set -eu
tmp=$(mktemp -d)
git clone --no-hardlinks --no-checkout . "$tmp/src"
git -C "$tmp/src" checkout --detach "$(python3 research/unbounded-liveness/pins.py --pins post_nv0)"
(cd "$tmp/src/spock" && cargo +1.97 build --release --locked --offline -p spock-cli)
python3 -B research/unbounded-liveness/regenerate.py "$tmp/src/spock" "$tmp/first" --pins post_nv0
python3 -B research/unbounded-liveness/regenerate.py "$tmp/src/spock" "$tmp/second" --pins post_nv0
diff -ru "$tmp/first" "$tmp/second"
```

### Additional probes outside the lists

For each of the two release binaries (`S`), each command ran serially with
a 180 s wall limit. The loop continues after raw exit 10.

```sh
for m in c2 nv_some epr_empty epr_guard; do
  "$S" prove "research/unbounded-liveness/models/$m.spock" --model live --root research/unbounded-liveness/models \
    --json --no-cache --workers 1 --timeout 5 --ignore-expect || test "$?" = 10
done
```

All four changed from proved (exit 0) to failed 0/1 (exit 10) with one
`init_nonempty` failure. In order, the pre counts were 12/12, 9/9, 3/3
and 5/5. The post labels reported no initial state at N = 4611686018427387903,
N = 0, unconditionally, and FLAG = false, respectively.

## All 38 changed lifts

Keys are file stem, model and removed binding. Proof counts are proved/total.
“Empty” and “undecided” both refer to the native prerequisite. At either
stop the sole obligation is initial nonemptiness, replacing any previously
reported failures. The last column shows newly run rebound checks, the
reason for an unknown or changes to failure labels. Unlisted lifts match
in every field. See [pre](../U.tsv) and [post](U.tsv) for full diagnostics.

| Current lift | Pre → post list | Pre → post proof | Evidence | Other details in pass one |
|---|---|---|---|---|
| `aba_asyn_byz.four.N` | U-B | failed 105/107 → unknown 0/1, 1 unknown | undecided | timeout |
| `aba_asyn_byz.four.T` | U-A | failed 105/107 → unknown 0/1, 1 unknown | undecided | timeout |
| `aba_asyn_byz.four.F` | U-A | failed 105/107 → unknown 0/1, 1 unknown | undecided | timeout |
| `async_termination_detection.four.N` | U-control → U-B | proved 77/77 → unknown 0/1, 1 unknown | undecided | timeout. 1:ok 2:ok 3:ok |
| `bakery.two_procs.N` | U-control → U-B | proved 777/777 → unknown 0/1, 1 unknown | undecided | timeout. 1:ok 2:ok 3:timeout |
| `bakery.two_procs.MAX_NAT` | U-control → U-A | proved 777/777 → unknown 0/1, 1 unknown | undecided | timeout. 1:ok 2:ok 3:ok |
| `bcast_byz.four.T` | U-control → U-A | proved 92/92 → unknown 0/1, 1 unknown | undecided | timeout. 1:ok 2:assumption 3:assumption |
| `bcast_byz.four.F` | U-control → U-A | proved 92/92 → unknown 0/1, 1 unknown | undecided | timeout. 1:ok 2:assumption 3:assumption |
| `bcast_byz.no_bcast.T` | U-A | unknown 100/105, 5 unknown → unknown 0/1, 1 unknown | undecided | timeout |
| `bcast_byz.no_bcast.F` | U-A | failed 100/105, 4 unknown → unknown 0/1, 1 unknown | undecided | timeout |
| `bcast_folklore.four.N` | U-control → U-B | proved 45/45 → unknown 0/1, 1 unknown | undecided | timeout. 1:assumption 2:assumption 3:ok |
| `bcast_folklore.four.T` | U-control → U-A | proved 45/45 → unknown 0/1, 1 unknown | undecided | timeout. 1:timeout 2:assumption 3:assumption |
| `bcast_folklore.four.F` | U-control → U-A | proved 45/45 → unknown 0/1, 1 unknown | undecided | timeout. 1:timeout 2:assumption 3:assumption |
| `cat.odd_boxes.BOXES` | U-control → U-A | proved 7/7 → failed 0/1 | empty | no initial state when BOXES = 2. 1:assumption 2:ok 3:ok |
| `cat.even_boxes.BOXES` | U-control → U-A | proved 7/7 → failed 0/1 | empty | no initial state when BOXES = 2. 1:assumption 2:ok 3:ok |
| `cf1s_folklore.four_procs.N` | U-B | unknown 151/162, 11 unknown → unknown 0/1, 1 unknown | undecided | timeout |
| `cf1s_folklore.four_procs.T` | U-A | failed 157/162 → unknown 0/1, 1 unknown | undecided | timeout |
| `cf1s_folklore.four_procs.F` | U-A | failed 157/162 → unknown 0/1, 1 unknown | undecided | timeout |
| `chang_roberts.three.N` | U-B | unknown 37/38, 1 unknown → unknown 0/1, 1 unknown | undecided | timeout |
| `checkpoint_coordination.three.MAJORITY` | U-A | failed 815/826, 4 unknown → failed 835/850, 5 unknown | changed obligations | +3× node_recovery evaluation well-defined: the key isn't in the map |
| `checkpoint_coordination.failure.MAJORITY` | U-R | failed 815/826, 5 unknown → failed 836/850, 4 unknown | changed obligations | +3× node_recovery evaluation well-defined: the key isn't in the map, +send_replicated_request establishes safety_invariant at a successor the constraints exclude |
| `disruptor_mpmc.mpmc.MAX_PUBLISHED` | U-A | failed 107/123, 4 unknown → failed 107/123, 3 unknown | variable | +begin_read evaluation well-defined: the key isn't in the map |
| `disruptor_mpmc.mpmc_liveliness.MAX_PUBLISHED` | U-B | failed 105/121, 1 unknown → failed 105/121 | variable | +begin_read evaluation well-defined: the key isn't in the map |
| `elevator.safety_small.FLOOR_COUNT` | U-B | failed 205/210, 2 unknown → unknown 0/1, 1 unknown | undecided | timeout |
| `elevator.liveness_medium.FLOOR_COUNT` | U-B | failed 205/210, 1 unknown → unknown 0/1, 1 unknown | undecided | timeout |
| `elevator.safety_medium.FLOOR_COUNT` | U-B | failed 215/220, 2 unknown → unknown 0/1, 1 unknown | undecided | timeout |
| `elevator.safety_large.FLOOR_COUNT` | U-B | failed 209/214, 1 unknown → unknown 0/1, 1 unknown | undecided | timeout |
| `elevator.liveness_large.FLOOR_COUNT` | U-B | failed 205/210, 1 unknown → unknown 0/1, 1 unknown | undecided | timeout |
| `ewd840.ring_of_3.N` | U-B | unknown 81/82, 1 unknown → unknown 0/1, 1 unknown | undecided | timeout |
| `ewd840.json.N` | U-control → U-B | proved 38/38 → unknown 0/1, 1 unknown | undecided | timeout. 1:ok 2:ok 3:ok |
| `fifo.three_messages.Q_LEN` | U-control → U-A | proved 15/15 → unknown 0/1, 1 unknown | undecided | incomplete quantifiers. 1:ok 2:ok 3:ok |
| `nbacc_ray97.two.N` | U-control → U-B | proved 47/47 → unknown 0/1, 1 unknown | undecided | timeout. 1:ok 2:ok 3:timeout |
| `nbacg_guer01.three.N` | U-B | failed 149/159, 4 unknown → unknown 0/1, 1 unknown | undecided | timeout |
| `span_tree_test.four_nodes.MAX_CARDINALITY` | U-A | failed 39/43, 2 unknown → unknown 0/1, 1 unknown | undecided | timeout |
| `sums_even.mc.MAX_NAT` | U-control → U-B | proved 0/0 → failed 0/1 | empty | no initial state when MAX_NAT = 1. 1:ok 2:ok 3:ok |
| `sync_termination_detection.seven.N` | U-control → U-B | proved 18/18 → unknown 0/1, 1 unknown | undecided | timeout. 1:ok 2:ok 3:ok |
| `token_ring.six.N` | U-control → U-B | proved 16/16 → unknown 0/1, 1 unknown | undecided | timeout. 1:ok 2:ok 3:ok |
| `token_ring.six.M` | U-control → U-A | proved 16/16 → unknown 0/1, 1 unknown | undecided | timeout. 1:assumption 2:assumption 3:assumption |

## All 220 corpus rows

Keys are file stem and model. “Same” means every column matched between
the committed passes. The proof column shows the kind on both builds,
with an arrow for a change. Counts, exits, failure label additions (+)
and removals (-), and CTI differences refer to pass one. The last column
gives the second post CTI when different. Compare [pre](../corpus.tsv)
and [post](corpus.tsv) for full labels. State prefixes are omitted here.

| Current model | Proof | Evidence | Pass one differences | Post CTI in pass two |
|---|---|---|---|---|
| `ab_correctness.two_data` | proved | same | - | - |
| `aba_asyn_byz.four` | failed | same | - | - |
| `acp_nb.two_participants` | failed | variable | CTI none:32,unreachable:1 → none:33 | none:32,unreachable:1 |
| `acp_nb.all_commit` | failed | same | - | - |
| `acp_nb.all_abort` | failed | same | - | - |
| `acp_nb.decision_reached_no_fault` | failed | same | - | - |
| `acp_nb.abort_implies_no_vote` | failed | same | - | - |
| `acp_nb.stronger_ac3_1` | failed | same | - | - |
| `acp_nb_wrong.two_participants` | failed | variable | counts 58/81 → 58/81, 1 unknown. exit 1 → 15. -abort_on_timeout evaluation well-defined: the key isn't in the map. CTI none:22,unreachable:1 → none:22 | none:21,unreachable:1 |
| `acp_sb.three_participants` | failed | same | - | - |
| `acp_sb.valid` | failed | same | - | - |
| `acp_sb.decision_reached_no_fault` | failed | same | - | - |
| `acp_sb.abort_implies_no_vote` | failed | same | - | - |
| `acp_sb.ac5` | failed | same | - | - |
| `allocator_implementation.three_clients` | error | same | - | - |
| `alternating_bit.two_data` | failed | same | - | - |
| `async_termination_detection.four` | proved | same | - | - |
| `asynch_interface.three_data` | proved | same | - | - |
| `bakery.two_procs` | proved | same | - | - |
| `barrier.six` | proved | same | - | - |
| `barriers.six` | proved | same | - | - |
| `bcast_byz.four` | proved | same | - | - |
| `bcast_byz.no_bcast` | failed | variable | counts 100/105, 3 unknown → 101/105, 2 unknown | - |
| `bcast_folklore.four` | proved | same | - | - |
| `binary_search.five_values` | error | same | - | - |
| `bosco.four` | error | same | - | - |
| `boulanger.three_procs` | unknown | same | - | - |
| `braf.braf` | error | same | - | - |
| `btree.mc` | error | same | - | - |
| `car_talk_puzzle.model_1` | error | same | - | - |
| `car_talk_puzzle.model_2` | error | same | - | - |
| `cat.odd_boxes` | proved | same | - | - |
| `cat.even_boxes` | proved | same | - | - |
| `cf1s_folklore.four_procs` | failed | same | - | none:3,unreachable:2 |
| `chameneos.four` | error | same | - | - |
| `chang_roberts.three` | failed | same | - | - |
| `channel.three_data` | proved | same | - | - |
| `checkpoint_coordination.three` | failed | changed obligations | counts 814/826, 5 unknown → 835/850, 3 unknown. +3× node_recovery evaluation well-defined: the key isn't in the map, +node_recovery establishes safety_invariant at a successor the constraints exclude, +node_recovery preserves safety_invariant. CTI none:7 → none:12 | - |
| `checkpoint_coordination.failure` | failed | changed obligations | counts 814/826, 4 unknown → 835/850, 3 unknown. -send_replicated_request preserves safety_invariant, +3× node_recovery evaluation well-defined: the key isn't in the map, +node_recovery establishes safety_invariant at a successor the constraints exclude, +node_recovery preserves safety_invariant. CTI none:8 → none:12 | - |
| `cigarette_smokers.three_ingredients` | failed | same | - | - |
| `coffee_can.hundred_beans` | failed | same | - | - |
| `coffee_can.thousand_beans` | failed | same | - | - |
| `coffee_can.three_thousand_beans` | failed | same | - | - |
| `consensus.inductive` | proved | same | - | - |
| `consensus.three_values` | proved | same | - | - |
| `consensus.live` | proved | same | - | - |
| `crdt.mc` | proved | same | - | - |
| `die_hard.die_hard` | failed | same | - | - |
| `die_harder.three_and_five` | failed | same | - | - |
| `die_hardest.five_three_three` | failed | same | - | - |
| `dijkstra_mutex.three` | failed | same | - | - |
| `dijkstra_mutex.four` | failed | same | - | - |
| `dining_philosophers.five` | unknown | same | - | - |
| `dining_philosophers.anim` | proved | same | - | - |
| `dining_philosophers_pcal.five` | failed | same | - | - |
| `disruptor_mpmc.mpmc` | failed | variable | CTI none:5,unreachable:7 → none:6,unreachable:6 | none:5,unreachable:7 |
| `disruptor_mpmc.mpmc_liveliness` | failed | variable | CTI none:5,unreachable:8 → none:9,unreachable:4 | none:6,unreachable:7 |
| `disruptor_spmc.spmc` | failed | same | - | - |
| `echo.three_nodes` | error | same | - | - |
| `elevator.safety_small` | failed | same | - | - |
| `elevator.liveness_medium` | failed | same | - | - |
| `elevator.safety_medium` | failed | same | - | - |
| `elevator.safety_large` | failed | same | - | - |
| `elevator.liveness_large` | failed | same | - | - |
| `ewd687a.mc` | error | same | - | - |
| `ewd840.ring_of_3` | proved | same | - | - |
| `ewd840.json` | proved | same | - | - |
| `ewd998.small` | proved | same | - | - |
| `ewd998.small_live` | proved | same | - | - |
| `ewd998.four` | proved | same | - | - |
| `ewd998.five` | proved | same | - | - |
| `ewd998.six` | proved | same | - | - |
| `ewd998_chan.three` | error | same | - | - |
| `ewd998_chan.trace` | failed | same | - | - |
| `ewd998_pcal.three` | error | same | - | - |
| `fair_recovery.plant` | proved | same | - | - |
| `fair_recovery.ordinary` | proved | same | - | - |
| `fair_recovery.fair` | proved | same | - | - |
| `fair_recovery.unfair_parking` | proved | same | - | - |
| `fast_paxos.four_replicas` | error | same | - | - |
| `fifo.three_messages` | proved | same | - | - |
| `find_highest.mc` | error | same | - | - |
| `flash_with_mutex.mc` | failed | same | - | - |
| `flash_with_mutex.live` | failed | same | - | - |
| `game_of_life.four_by_four` | error | same | - | - |
| `german_cmp_with_mutex.two_nodes` | failed | variable | CTI none:4 → none:2,unreachable:2 | - |
| `german_control.two_nodes` | failed | same | - | - |
| `german_data.two_nodes` | failed | variable | CTI none:10 → none:7,unreachable:3 | none:6,unreachable:4 |
| `hanoi.five_disks` | failed | same | - | - |
| `hanoi.three_disks` | failed | same | - | - |
| `history_ghost_map.clean` | failed | same | - | - |
| `history_ghost_map.stale` | failed | same | - | - |
| `history_idioms.clean` | failed | same | - | - |
| `history_idioms.clean_native` | proved | same | - | - |
| `history_idioms.naive_prev_distinct` | failed | same | - | - |
| `history_idioms.skip_native` | proved | same | - | - |
| `history_idioms.skip_ghost` | failed | same | - | - |
| `history_idioms.skip_step` | failed | same | - | - |
| `history_idioms.revise_ready_native` | proved | same | - | - |
| `history_idioms.revise_ready_ghost` | failed | same | - | - |
| `history_idioms.revise_ready_step` | proved | same | - | - |
| `history_idioms.ship_held_native` | proved | same | - | - |
| `history_idioms.ship_held_ghost` | failed | same | - | - |
| `history_idioms.ship_held_step` | failed | same | - | - |
| `history_idioms.unhold_ship_native` | proved | same | - | - |
| `history_idioms.unhold_ship_ghost` | proved | same | - | - |
| `history_idioms.unhold_ship_step` | proved | same | - | - |
| `hour_clock.hc` | proved | same | - | - |
| `hour_clock.hc2` | proved | same | - | - |
| `hour_clock.live` | proved | same | - | - |
| `huang.five` | error | same | - | - |
| `increment_abstract.two_threads` | failed | same | - | - |
| `increment_locked.two_threads` | failed | same | - | - |
| `increment_racy.two_threads` | failed | same | - | - |
| `increment_seq.seq_threads` | error | same | - | - |
| `inner_sequential.mc` | error | same | - | - |
| `inner_serial.mc` | error | same | - | - |
| `internal_memory.two_procs` | proved | same | - | - |
| `internal_memory.live` | proved | same | - | - |
| `key_value_store.small` | proved | same | - | - |
| `key_value_store.medium` | proved | same | - | - |
| `kvstore.three_keys` | proved | same | - | - |
| `lamport_mutex.three_procs` | failed | unattributed | counts 114/120, 4 unknown → 114/120, 2 unknown. +request preserves bounded_network, +exit preserves bounded_network. CTI none:2 → none:2,unreachable:2 | - |
| `least_circular_substring.small` | error | same | - | - |
| `least_circular_substring.medium` | error | same | - | - |
| `lock.two_procs` | proved | same | - | - |
| `lock_hs.two_procs` | proved | same | - | - |
| `lost_update.two_procs` | failed | same | - | - |
| `lost_update.one_proc` | failed | same | - | - |
| `majority.three_values` | error | same | - | - |
| `mc_reachability.graph_7` | error | same | - | - |
| `missionaries_and_cannibals.three_each` | failed | same | - | - |
| `multi_paxos.small` | error | same | - | - |
| `multi_paxos.mc` | error | same | - | - |
| `nbacc_ray97.two` | proved | same | - | - |
| `nbacg_guer01.three` | failed | same | - | none:5,unreachable:1 |
| `packet_sequence.wrapped` | error | same | - | - |
| `packet_sequence.no_reuse` | error | same | - | - |
| `par_reach.mc` | unknown | same | - | - |
| `paxos.one_acceptor` | unknown | same | - | - |
| `paxos.three_acceptors` | unknown | same | - | - |
| `paxos.three_ballots` | unknown | same | - | - |
| `paxos_commit.two_rms` | error | same | - | - |
| `pcon_proof.mc` | error | same | - | - |
| `pcr_clean.five` | proved | same | - | - |
| `pcr_product.five` | failed | same | - | - |
| `pcr_stages.five` | failed | same | - | - |
| `peterson.two_procs` | proved | same | - | - |
| `prisoner.three` | failed | same | - | - |
| `prisoner.three_light_unknown` | failed | same | - | - |
| `prisoner.solo` | failed | same | - | - |
| `prisoner.solo_light_unknown` | failed | same | - | - |
| `prisoners.four` | error | same | - | - |
| `queens.four` | error | same | - | - |
| `queens_pluscal.four` | error | same | - | - |
| `quicksort.three_values` | error | same | - | - |
| `random_access_file.small` | error | same | - | - |
| `reachability_test.all_graphs` | error | same | - | - |
| `reachable.mc` | error | same | - | - |
| `readers_writers.three` | unknown | same | - | - |
| `real_time_hour_clock.mc` | failed | same | - | - |
| `recovery_choices.recoverable` | proved | same | - | - |
| `recovery_choices.no_rollback` | proved | same | - | - |
| `recovery_choices.may_retry_forever` | proved | same | - | - |
| `replicated_log.mc` | proved | same | - | - |
| `replicated_log.exec_fair` | proved | same | - | - |
| `replicated_log.stuttering` | proved | same | - | - |
| `replicated_log.insufficiently_fair_a` | proved | same | - | - |
| `replicated_log.insufficiently_fair_b` | proved | same | - | - |
| `replicated_log.insufficiently_fair_c` | proved | same | - | - |
| `replicated_log.effectively_false_a` | proved | same | - | - |
| `replicated_log.effectively_false_b` | proved | same | - | - |
| `retrying_delivery.retry` | error | same | - | - |
| `retrying_delivery.may_park` | error | same | - | - |
| `retrying_delivery.may_lose` | error | same | - | - |
| `sailfish.three_nodes` | error | same | - | - |
| `scheduling_allocator.three_clients` | error | same | - | - |
| `scheduling_allocator.refinement` | error | same | - | - |
| `shipping_history.signed_orders` | proved | same | - | - |
| `shipping_history.missing_signoff` | proved | same | - | - |
| `simple.five` | proved | same | - | - |
| `simple_allocator.three_clients` | proved | same | - | - |
| `simple_math.seven_values` | proved → failed | empty | counts 0/0 → 0/1. kinds - → init_nonempty. +no initial state. CTI - → none:1. candidate no → yes. explicit - → ok. distinct - → 0 | - |
| `simple_regular.eight` | proved | same | - | - |
| `simplified_paxos.four_replicas` | failed | same | - | - |
| `single_lane_bridge.two_each_way` | error | same | - | - |
| `sliding_puzzles.klotski` | error | same | - | - |
| `slush.small` | failed | same | - | - |
| `slush.medium` | failed | same | - | - |
| `span_tree.five_nodes` | failed | same | - | - |
| `span_tree_test.four_nodes` | failed | same | - | - |
| `spanning.mc` | failed | same | - | - |
| `stale_shrink.patient` | failed | same | - | - |
| `stale_shrink.tie_break_cascade` | failed | same | - | - |
| `stale_shrink.patient_too_short` | failed | unattributed | counts 69/73, 1 unknown → 70/73 | - |
| `stale_shrink.patient_waits_twice` | failed | same | - | - |
| `stones.forty_pounds` | error | same | - | - |
| `sums_even.mc` | proved → failed | empty | counts 0/0 → 0/1. kinds - → init_nonempty. +no initial state. CTI - → none:1. candidate no → yes. explicit - → ok. distinct - → 0 | - |
| `sync_termination_detection.seven` | proved | same | - | - |
| `tcommit.three_rms` | proved | same | - | - |
| `tcp.two_peers` | failed | same | - | - |
| `tlcmc.graph_7` | error | same | - | - |
| `token_ring.six` | proved | same | - | - |
| `transitive_closure.up_to_three` | error | same | - | - |
| `two_phase.three_rms` | failed | same | - | - |
| `two_phase_btm.three_rms` | failed | same | - | - |
| `two_phase_handshake.mc` | proved | same | - | - |
| `vote_proof.three_acceptors` | error | same | - | - |
| `voting.three_acceptors` | unknown | same | - | - |
| `voting.three_ballots` | unknown | same | - | - |
| `voucher_life_cycle.three_vouchers` | proved | same | - | - |
| `voucher_transaction.issue` | failed | same | - | - |
| `voucher_transaction.transfer` | failed | same | - | - |
| `voucher_transaction.redeem` | failed | variable | CTI none:4,unreachable:2 → none:2,unreachable:4 | none:1,unreachable:5 |
| `voucher_transaction.cancel` | failed | variable | CTI none:5,unreachable:1 → none:3,unreachable:3 | - |
| `write_through_cache.two_procs` | error | same | - | - |
| `write_through_cache.live` | error | same | - | - |
| `yo_yo.five_nodes` | timeout | same | - | - |
| `yo_yo_pruning.five_nodes` | error | same | - | - |
| `yo_yo_pruning.all_graphs` | error | same | - | - |
