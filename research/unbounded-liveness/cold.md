# Two cold passes on a479346c

Both passes used the same clean release build, inputs, concurrency and limits in
[Reproduce](README.md#reproduce). The committed TSVs are the first pass in full.
The second was run after the first completed. Each started with an empty output
directory and fresh temporary files. All Spock invocations bypassed the cache.

```sh
python3 -B research/unbounded-liveness/regenerate.py spock /private/tmp/l0-first
python3 -B research/unbounded-liveness/regenerate.py spock /private/tmp/l0-second
diff -ru /private/tmp/l0-first /private/tmp/l0-second
```

Both generations exited 0. The diff exited 1. No current elapsed-time columns
are emitted. All 13 files agreed on keys and order. Both passes agreed on model
hashes, every proof kind, candidate flags, U classes and partitions, the ten
lists' membership, all historical fields and the 69 keys in `changes.tsv`.
R, H, DI, PC, UR and U_controls were byte-identical.

## Non-timing differences

16 of 220 corpus rows and 6 of 160 lifts differed. The table groups each once.
Names without a suffix refer to the corpus. Lift names give the unbound constant.

| Observation in pass two compared with pass one | Rows |
|---|---|
| Only CTI counts changed between `none` and `unreachable` | `acp_nb.two_participants`, `disruptor_mpmc.mpmc_liveliness`, `german_cmp_with_mutex.two_nodes`, `german_data.two_nodes`, `stale_shrink.patient_waits_twice`, `two_phase_btm.three_rms`, `voucher_transaction.{issue,transfer,cancel}` |
| Fewer obligations proved, more undecided | `bcast_byz.no_bcast` (100 to 99), `voting.three_acceptors` (51 to 50), `voting.three_ballots` (50 to 48), lift `bcast_byz.no_bcast.F` (100 to 99) |
| One fewer reported failure and one more undecided obligation | `acp_nb_wrong.two_participants` (graded exit 1 to 15), `span_tree.five_nodes` (lost its step-inductive failure), `tcp.two_peers`, lifts `disruptor_mpmc.{mpmc,mpmc_liveliness}.MAX_PUBLISHED` |
| Explicit check timed out at 120 s after completing in pass one | `elevator.safety_medium` (17,997,111 distinct states to unavailable, E-eligible to unresolved outside the frozen lists) |
| Explicit check at 1 timed out at 20 s after returning ok | lifts `slush.medium.{SAMPLE_SIZE,FLIP_THRESHOLD}` |
| Symbolic check went from ok to unknown with a timeout | lift `span_tree_test.four_nodes.MAX_CARDINALITY` |

The changes propagate to one row each of E, V and UB, two of UA and nine of
`changes.tsv`. The explicit and symbolic timeouts are directly reported.
The prover allows five seconds per obligation. CTI triage has a separate
750 ms solver limit per query and a four-second shared wall budget across failures
(`triage` in `spock/src/suite/run.rs` and `triage_failure_ctis_here` in
`spock_smt/src/symbolic.rs`, under `spock/crates/`). After the deadline a
failure gets no reachability result. These limits make the detailed results
sensitive to scheduling. The aggregate proof counts alone cannot attribute
each undecided obligation or missing CTI to a particular deadline. No outcomes
were substituted, filtered or retried for agreement.
