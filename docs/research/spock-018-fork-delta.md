# Spock v0.18.0 fork inventory

For [#319](https://github.com/vrai-lang/vrai/issues/319), compare the **root** of
[stock v0.18.0](https://github.com/leostera/spock/tree/59c04aa3b50a7cb5f9dc74837fcf101a427d4668)
with [Vrai’s `spock/` at 058b0fce](https://github.com/vrai-lang/vrai/tree/058b0fcec82c343d69b9d1936cedb1b22501f0fe/spock)
(tree `1ae91b3e40384a92517314450603e7552cb89cbb`). The comparison covers **785 paths, including 286 Rust files**.
It excludes Vrai files outside the vendor directory, including the parent repository’s CI.

Each tracked path appears once under its primary reason. A file can contain several changes.
For instance, `encode.rs` also implements checked arithmetic. The groups describe why Vrai
keeps the differences, without implying that upstream has accepted them.

| Reason | Paths | Rust | Why it differs |
| --- | ---: | ---: | --- |
| [Vrai feature](#vrai-feature) | 458 | 136 | Carry the fork’s language, engine, trace and tooling extensions together with the models, documentation and fixtures that specify them. |
| [Kept safety check](#kept-safety-check) | 99 | 81 | Preserve exact search, checked evaluation, valid evidence and diagnostics when upstream takes a different path. |
| [Refusal or gate](#refusal-or-gate) | 66 | 42 | Keep unsupported inputs explicit and make wider language support, reduced search and remote execution opt-in where required. |
| [Build and CI](#build-and-ci) | 154 | 23 | Build and test the vendored workspace with Vrai’s dependencies, generated artifacts, differential checks and performance harnesses. |
| [Our patch](#our-patch) | 8 | 4 | Isolate fixes to solver cost, symmetry, measurement and recorder behavior for separate review or upstream submission. |

## Where to start the review

- **State identity.** Compare [stock seen.rs](https://github.com/leostera/spock/blob/59c04aa3b50a7cb5f9dc74837fcf101a427d4668/crates/spock_engine/src/seen.rs)
  with [Vrai seen.rs](../../spock/crates/spock_engine/src/seen.rs).
  Check the plain and packed sets together. Unpackable states retain full words for comparison.
  [Accessor and growth tests](../../spock/crates/spock_engine/src/seen.rs#L1204) cover collisions on the escape path,
  one writer per arena and preservation of states and marks on allocation failure.
  [store.rs](../../spock/crates/spock_engine/src/store.rs) keeps retired tables alive while readers can still probe them.
- **Search.** Compare [stock search.rs](https://github.com/leostera/spock/blob/59c04aa3b50a7cb5f9dc74837fcf101a427d4668/crates/spock_engine/src/search.rs)
  with [Vrai’s dispatch](../../spock/crates/spock_engine/src/search.rs#L765).
  [Defaults](../../spock/crates/spock_engine/src/report.rs#L51) leave COI and POR off. Only eligible plain checks
  can reduce. Follow projection through concrete replay, then check [memory stops and parked growth](../../spock/crates/spock_engine/src/search.rs#L324)
  and [certificate publication after workers finish](../../spock/crates/spock_engine/src/search.rs#L1035).
  [Regression cases](../../spock/crates/spock_engine/src/search.rs#L4801) exercise stutters, small batches, denied growth,
  overflow, missing keys and late limits. [calls.rs](../../spock/crates/spock_engine/tests/calls.rs) compares worker summaries.
- **Symmetry.** [Permutation sizes](../../spock/crates/spock_engine/src/symmetry.rs#L66) skip singleton domains
  when computing keys. The evaluator still sees the original domains. See [leostera/spock#80](https://github.com/leostera/spock/issues/80).
- **Proof.** For a [short-circuited map read](../../spock/crates/spock_smt/src/encode.rs#L4634), proving key presence
  without the branch guard suffices. A failed attempt must still reach the [exact guarded query](../../spock/crates/spock_smt/src/prove.rs#L2173).
  [The absent-key case](../../spock/crates/spock_smt/src/encode.rs#L8152) distinguishes those paths.

## Reading the lists

Paths are relative to the stock root and to Vrai’s `spock/`. The columns give status,
added lines, removed lines and path, using Git’s line counts with rename detection off.
**A** means added in Vrai (529), **M** means modified (254) and **D** means present only
in stock (2). The two deletions are upstream workflows. Generated files count in full.

## Vrai feature

Carry the fork’s language, engine, trace and tooling extensions together with the models, documentation and fixtures that specify them.

<details>
<summary>Commands, reports and their examples (49)</summary>

```text
M     68     27  crates/spock/SKILL.md
A    708      0  crates/spock/src/cases.rs
A    263      0  crates/spock/src/contracts.rs
A    288      0  crates/spock/src/cover_walks.rs
M     14      9  crates/spock/src/fmt_cmd.rs
A    609      0  crates/spock/src/generate.rs
A    617      0  crates/spock/src/inputs.rs
M      1      1  crates/spock/src/proof_progress.rs
A    193      0  crates/spock/src/reach_cmd.rs
M     29      2  crates/spock/src/suite/mod.rs
M    123      8  crates/spock/src/suite/report.rs
A    107      0  crates/spock/src/suite/report/tests.rs
M    391     64  crates/spock/src/test_cmd.rs
M    493     27  crates/spock/src/types_cmd.rs
A    921      0  crates/spock/src/types_rust.rs
A    239      0  crates/spock/src/w60.rs
A    245      0  crates/spock/src/walk_cmd.rs
A    702      0  crates/spock/tests/contracts.rs
A    317      0  crates/spock/tests/diagnostics.rs
A     33      0  crates/spock/tests/diagnostics_cli.rs
A     15      0  crates/spock/tests/fixtures/causes.spock
A     22      0  crates/spock/tests/fixtures/contracts/counter.spock
A     25      0  crates/spock/tests/fixtures/packed_probability.spock
A     39      0  crates/spock/tests/fixtures/walk_ambiguous.spock
A     26      0  crates/spock/tests/fixtures/walk_constrained.spock
A     27      0  crates/spock/tests/fixtures/walk_violated.spock
A    537      0  crates/spock/tests/generate.rs
A     75      0  crates/spock/tests/golden.rs
A     87      0  crates/spock/tests/golden/invariant.json
A    172      0  crates/spock/tests/golden/invariant_two_procs.json
A    565      0  crates/spock/tests/golden/ok_cover_all_families.json
A    743      0  crates/spock/tests/golden/ok_cover_lock.json
M     16      0  crates/spock/tests/probability.rs
M      2      0  crates/spock/tests/proof_progress.rs
A    206      0  crates/spock/tests/reach.rs
M    156      4  crates/spock/tests/test_cmd.rs
M    296      0  crates/spock/tests/types_cmd.rs
A    148      0  crates/spock/tests/walk.rs
A    299      0  crates/spock/tests/walk_goals.rs
A     89      0  crates/spock_report/src/bounds.rs
A    369      0  crates/spock_report/src/diagnostics.rs
M    702     86  crates/spock_report/src/json.rs
M      9      3  crates/spock_report/src/lib.rs
M      1      1  crates/spock_report/src/quote.rs
M     28      1  crates/spock_report/src/show.rs
M     66      6  crates/spock_report/src/smt.rs
M    369     28  crates/spock_report/src/trace.rs
M     11      1  crates/spock_report/tests/bitvec.rs
M      2      2  crates/spock_report/tests/color.rs
```

</details>

<details>
<summary>Designs, examples and models (64)</summary>

```text
M      2      1  README.md
A     96      0  docs/design/arms.md
A    200      0  docs/design/rewrite-fuzz.md
A    230      0  docs/design/rfd0008-slice2-log-mapping.md
A     37      0  docs/exit-codes.md
A    157      0  docs/notes/footprint-por-sketch.md
A     62      0  docs/review-findings.md
A    702      0  docs/rfds/F0001-fork-extensions.md
A    361      0  docs/rfds/F0002-action-footprints.md
A    694      0  docs/rfds/F0003-shrinking.md
A    780      0  docs/rfds/F0004-concurrent-drivers.md
A    100      0  docs/rfds/F0005-constraints-in-opportunities.md
A    318      0  docs/rfds/F0006-keyed-case-lanes.md
A    790      0  docs/rfds/F0008-lint.md
A    147      0  docs/rfds/F0009-past-properties-and-traces.md
A    471      0  docs/rfds/F0010-steps-a-rig-doesnt-drive.md
A     85      0  docs/rfds/F0011-who-takes-a-step.md
A    137      0  docs/rfds/F0012-folds-and-derived-fields.md
M     36     18  docs/rfds/RFD0001-spock-language.md
M      4      0  docs/rfds/RFD0002-never-rerun-unchanged-checks.md
M      4      2  docs/rfds/RFD0003-the-oracle.md
M     77      0  docs/rfds/RFD0004-compiled-engine.md
M     12      0  docs/rfds/RFD0006-liveness.md
M     48      8  docs/rfds/RFD0007-symmetry-and-views.md
M    269     10  docs/rfds/RFD0008-trace-validation.md
M     11     10  docs/rfds/RFD0009-contracts-and-proofs.md
M     11      3  docs/rfds/RFD0012-branching-and-bounded-properties.md
M      2      2  docs/rfds/RFD0013-test-runner-integrations.md
M      1      1  docs/rfds/RFD0014-live-telemetry.md
A     32      0  docs/rfds/f0004-example/README.md
A      2      0  docs/rfds/f0004-example/absorb/a.jsonl
A      2      0  docs/rfds/f0004-example/absorb/b.jsonl
A      2      0  docs/rfds/f0004-example/absorb/last.jsonl
A     43      0  docs/rfds/f0004-example/bank.spock
A      2      0  docs/rfds/f0004-example/early/a.jsonl
A      2      0  docs/rfds/f0004-example/early/b.jsonl
A      2      0  docs/rfds/f0004-example/early/last.jsonl
A      2      0  docs/rfds/f0004-example/late/a.jsonl
A      2      0  docs/rfds/f0004-example/late/b.jsonl
A      2      0  docs/rfds/f0004-example/late/last.jsonl
A      2      0  docs/rfds/f0004-example/lost/a.jsonl
A      2      0  docs/rfds/f0004-example/lost/b.jsonl
A      2      0  docs/rfds/f0004-example/lost/last.jsonl
A      3      0  docs/rfds/f0004-example/ok/a.jsonl
A      2      0  docs/rfds/f0004-example/ok/b.jsonl
A      2      0  docs/rfds/f0004-example/ok/last.jsonl
A      7      0  docs/rfds/f0004-example/probe/one-order.jsonl
A      3      0  docs/rfds/f0004-example/taken/a.jsonl
A      2      0  docs/rfds/f0004-example/taken/b.jsonl
A      4      0  docs/rfds/f0004-example/taken/last.jsonl
A     11      0  docs/rfds/f0004-example/taken/run.json
A      1      0  docs/rfds/f0004-example/taken/trace.json
A     50      0  examples/effects/init_order.spock
A     78      0  examples/effects/keyed_log.spock
A     45      0  examples/effects/ring_spec.spock
A    164      0  examples/effects/token_ring.spock
A     47      0  examples/effects/two_counters.spock
M      1      1  sites/spock.leostera.dev/src/book/chapters/ch10.ts
M    103      1  specs/ewd998.spock
M    104      0  specs/ewd998_chan.spock
A     66      0  specs/history_ghost_map.spock
A    187      0  specs/history_idioms.spock
A    104      0  specs/increment_seq.spock
M      4      4  specs/packet_sequence.spock
```

</details>

<details>
<summary>Effect and typing cases (137)</summary>

```text
A    408      0  crates/spock_types/tests/effect_cases/VERDICTS
A     21      0  crates/spock_types/tests/effect_cases/c_any_range.spock
A     21      0  crates/spock_types/tests/effect_cases/c_any_set.spock
A     21      0  crates/spock_types/tests/effect_cases/c_one_of_set.spock
A     21      0  crates/spock_types/tests/effect_cases/c_refutable_nested.spock
A     21      0  crates/spock_types/tests/effect_cases/c_refutable_result.spock
A     21      0  crates/spock_types/tests/effect_cases/c_require_let.spock
A     21      0  crates/spock_types/tests/effect_cases/o_binder_over_handler.spock
A     21      0  crates/spock_types/tests/effect_cases/o_bt_any_expr.spock
A     21      0  crates/spock_types/tests/effect_cases/o_bt_block.spock
A     21      0  crates/spock_types/tests/effect_cases/o_bt_if.spock
A     21      0  crates/spock_types/tests/effect_cases/o_bt_setof.spock
A     23      0  crates/spock_types/tests/effect_cases/o_fn_chain.spock
A     21      0  crates/spock_types/tests/effect_cases/o_quant_body.spock
A     21      0  crates/spock_types/tests/effect_cases/o_set_of_state.spock
A     21      0  crates/spock_types/tests/effect_cases/ok_c_any_literal.spock
A     21      0  crates/spock_types/tests/effect_cases/ok_c_any_type.spock
A     21      0  crates/spock_types/tests/effect_cases/ok_c_one_of_literal.spock
A     21      0  crates/spock_types/tests/effect_cases/ok_c_require_before.spock
A     21      0  crates/spock_types/tests/effect_cases/ok_c_tuple_let.spock
A     21      0  crates/spock_types/tests/effect_cases/ok_c_wild_result.spock
A     22      0  crates/spock_types/tests/effect_cases/ok_o_invariant_reads.spock
A     27      0  crates/spock_types/tests/effect_cases/ok_r_read_action.spock
A     27      0  crates/spock_types/tests/effect_cases/ok_r_read_fn.spock
A     27      0  crates/spock_types/tests/effect_cases/ok_r_spec_invariant.spock
A     22      0  crates/spock_types/tests/effect_cases/ok_t_action_pair.spock
A     21      0  crates/spock_types/tests/effect_cases/ok_t_const_set_iface.spock
A     21      0  crates/spock_types/tests/effect_cases/ok_t_fn_param_iface.spock
A     22      0  crates/spock_types/tests/effect_cases/ok_t_fn_ret_carrier.spock
A     22      0  crates/spock_types/tests/effect_cases/ok_t_other_action_returns_carrier.spock
A     21      0  crates/spock_types/tests/effect_cases/ok_t_variant_payload_carrier.spock
A     27      0  crates/spock_types/tests/effect_cases/r_read_action_after_op.spock
A     27      0  crates/spock_types/tests/effect_cases/r_read_used_up.spock
A     27      0  crates/spock_types/tests/effect_cases/r_spec_in_action.spock
A     22      0  crates/spock_types/tests/effect_cases/t_action_triple.spock
A     21      0  crates/spock_types/tests/effect_cases/t_field_map_key_iface.spock
A     21      0  crates/spock_types/tests/effect_cases/t_field_tuple_iface.spock
A     21      0  crates/spock_types/tests/effect_cases/t_reached_const_set_iface.spock
A     22      0  crates/spock_types/tests/effect_cases/t_reached_fn_ret_carrier.spock
A     21      0  crates/spock_types/tests/effect_cases/t_reached_variant_payload_carrier.spock
A     25      0  crates/spock_types/tests/typed_cases/a_peek.spock
A     26      0  crates/spock_types/tests/typed_cases/b_dup.spock
A     25      0  crates/spock_types/tests/typed_cases/c2_enabled_fn.spock
A     25      0  crates/spock_types/tests/typed_cases/c_enabled_op.spock
A     26      0  crates/spock_types/tests/typed_cases/d_spy.spock
A     25      0  crates/spock_types/tests/typed_cases/e_reset.spock
A     25      0  crates/spock_types/tests/typed_cases/f2_cross.spock
A     24      0  crates/spock_types/tests/typed_cases/f3_same_swap.spock
A     24      0  crates/spock_types/tests/typed_cases/f4_same_cross.spock
A     25      0  crates/spock_types/tests/typed_cases/f_swap.spock
A     25      0  crates/spock_types/tests/typed_cases/g_derived.spock
A     22      0  crates/spock_types/tests/typed_cases/k_alias.spock
A     22      0  crates/spock_types/tests/typed_cases/k_bindcarrier.spock
A     22      0  crates/spock_types/tests/typed_cases/k_dup.spock
A     22      0  crates/spock_types/tests/typed_cases/k_keys.spock
A     22      0  crates/spock_types/tests/typed_cases/k_nobk.spock
A     22      0  crates/spock_types/tests/typed_cases/k_oldput.spock
A     22      0  crates/spock_types/tests/typed_cases/k_peek.spock
A     22      0  crates/spock_types/tests/typed_cases/k_spread.spock
A     22      0  crates/spock_types/tests/typed_cases/k_twok.spock
A     22      0  crates/spock_types/tests/typed_cases/k_wrongk.spock
A     25      0  crates/spock_types/tests/typed_cases/l_alias_drop.spock
A     25      0  crates/spock_types/tests/typed_cases/l_alias_reuse.spock
A     25      0  crates/spock_types/tests/typed_cases/l_alias_self_reuse.spock
A     26      0  crates/spock_types/tests/typed_cases/l_reached_ctor.spock
A     25      0  crates/spock_types/tests/typed_cases/ok_alias_bind.spock
A     25      0  crates/spock_types/tests/typed_cases/ok_any_branch.spock
A     25      0  crates/spock_types/tests/typed_cases/ok_basic.spock
A     25      0  crates/spock_types/tests/typed_cases/ok_bind_then_op.spock
A     25      0  crates/spock_types/tests/typed_cases/ok_block.spock
A     25      0  crates/spock_types/tests/typed_cases/ok_enabled_fair.spock
A     25      0  crates/spock_types/tests/typed_cases/ok_expr_if_state.spock
A     25      0  crates/spock_types/tests/typed_cases/ok_full_literal.spock
A     25      0  crates/spock_types/tests/typed_cases/ok_full_literal_noop.spock
A     26      0  crates/spock_types/tests/typed_cases/ok_handler_helper_action.spock
A     25      0  crates/spock_types/tests/typed_cases/ok_helper_ctor.spock
A     25      0  crates/spock_types/tests/typed_cases/ok_helper_fn_ctor.spock
A     25      0  crates/spock_types/tests/typed_cases/ok_ifexpr_yield.spock
A     25      0  crates/spock_types/tests/typed_cases/ok_inv_reads.spock
A     22      0  crates/spock_types/tests/typed_cases/ok_keyed_ok1.spock
A     22      0  crates/spock_types/tests/typed_cases/ok_keyed_ok2.spock
A     22      0  crates/spock_types/tests/typed_cases/ok_keyed_whole.spock
A     25      0  crates/spock_types/tests/typed_cases/ok_let_alias_handler.spock
A     25      0  crates/spock_types/tests/typed_cases/ok_match.spock
A     25      0  crates/spock_types/tests/typed_cases/ok_oneof.spock
A     25      0  crates/spock_types/tests/typed_cases/ok_param_action.spock
A     27      0  crates/spock_types/tests/typed_cases/ok_s_alias.spock
A     25      0  crates/spock_types/tests/typed_cases/ok_same_iface.spock
A     25      0  crates/spock_types/tests/typed_cases/ok_two_ifaces.spock
A     25      0  crates/spock_types/tests/typed_cases/ok_two_ret.spock
A     25      0  crates/spock_types/tests/typed_cases/p2_wrap_forge.spock
A     26      0  crates/spock_types/tests/typed_cases/p3_spy_keep.spock
A     25      0  crates/spock_types/tests/typed_cases/p_wrap.spock
A     25      0  crates/spock_types/tests/typed_cases/q10_let_expr.spock
A     25      0  crates/spock_types/tests/typed_cases/q11_any_dup.spock
A     25      0  crates/spock_types/tests/typed_cases/q2_eqstate.spock
A     25      0  crates/spock_types/tests/typed_cases/q3_drop_bind.spock
A     25      0  crates/spock_types/tests/typed_cases/q4_twice.spock
A     25      0  crates/spock_types/tests/typed_cases/q5_fn_handler.spock
A     25      0  crates/spock_types/tests/typed_cases/q6_enabled_state.spock
A     25      0  crates/spock_types/tests/typed_cases/q7_matchtuple.spock
A     25      0  crates/spock_types/tests/typed_cases/q8_ifexpr.spock
A     25      0  crates/spock_types/tests/typed_cases/q9_setof.spock
A     25      0  crates/spock_types/tests/typed_cases/q_tuple.spock
A     25      0  crates/spock_types/tests/typed_cases/r_any_handler_drop.spock
A     25      0  crates/spock_types/tests/typed_cases/r_choose.spock
A     25      0  crates/spock_types/tests/typed_cases/r_cross_recv.spock
A     26      0  crates/spock_types/tests/typed_cases/r_dup2.spock
A     25      0  crates/spock_types/tests/typed_cases/r_enabled_inv_called.spock
A     25      0  crates/spock_types/tests/typed_cases/r_enabled_op_inv.spock
A     25      0  crates/spock_types/tests/typed_cases/r_fn_eq.spock
A     25      0  crates/spock_types/tests/typed_cases/r_impl_net_action.spock
A     25      0  crates/spock_types/tests/typed_cases/r_impl_net_fn.spock
A     25      0  crates/spock_types/tests/typed_cases/r_init_drop.spock
A     25      0  crates/spock_types/tests/typed_cases/r_let_comp.spock
A     25      0  crates/spock_types/tests/typed_cases/r_other_init.spock
A     25      0  crates/spock_types/tests/typed_cases/r_path_peek.spock
A     25      0  crates/spock_types/tests/typed_cases/r_qual.spock
A     25      0  crates/spock_types/tests/typed_cases/r_recv_twice_any.spock
A     25      0  crates/spock_types/tests/typed_cases/r_reset.spock
A     25      0  crates/spock_types/tests/typed_cases/r_selfnew.spock
A     25      0  crates/spock_types/tests/typed_cases/r_sink.spock
A     25      0  crates/spock_types/tests/typed_cases/r_swap_bind.spock
A     25      0  crates/spock_types/tests/typed_cases/r_swap_lit.spock
A     25      0  crates/spock_types/tests/typed_cases/r_swap_lit_ops.spock
A     25      0  crates/spock_types/tests/typed_cases/r_swap_ops.spock
A     25      0  crates/spock_types/tests/typed_cases/r_swap_recv.spock
A     27      0  crates/spock_types/tests/typed_cases/s_commit.spock
A     27      0  crates/spock_types/tests/typed_cases/s_enabled.spock
A     27      0  crates/spock_types/tests/typed_cases/s_new.spock
A     27      0  crates/spock_types/tests/typed_cases/s_ok.spock
A     27      0  crates/spock_types/tests/typed_cases/s_peek.spock
A     27      0  crates/spock_types/tests/typed_cases/s_read.spock
A     27      0  crates/spock_types/tests/typed_cases/s_reset.spock
A     27      0  crates/spock_types/tests/typed_cases/s_swap.spock
A     27      0  crates/spock_types/tests/typed_cases/s_twice.spock
A     26      0  crates/spock_types/tests/typed_cases/t_dup.spock
```

</details>

<details>
<summary>Execution, coverage and backends (32)</summary>

```text
M    143     12  crates/spock_engine/src/code.rs
M   1831    560  crates/spock_engine/src/compile.rs
M    266     91  crates/spock_engine/src/cover.rs
M     14      9  crates/spock_engine/src/past/product.rs
M      7      0  crates/spock_engine/src/past/product_tests.rs
M     71      6  crates/spock_engine/src/rt.rs
M   2290    321  crates/spock_engine/src/trace.rs
A    805      0  crates/spock_engine/src/trace/logs.rs
A    303      0  crates/spock_engine/src/trace/owes.rs
M     21     10  crates/spock_engine/src/types.rs
M    370     42  crates/spock_engine/src/vm.rs
M    317    104  crates/spock_engine/src/vm/native.rs
A    312      0  crates/spock_engine/src/walk.rs
M   1129    462  crates/spock_engine/src/writes.rs
M     22      9  crates/spock_engine/tests/common/mod.rs
M      7      7  crates/spock_engine/tests/cover.rs
A     92      0  crates/spock_engine/tests/effect_reduce/commit.spock
A    456      0  crates/spock_engine/tests/effects.rs
A    412      0  crates/spock_engine/tests/owes.rs
M      8      7  crates/spock_engine/tests/past.rs
M     26      4  crates/spock_engine/tests/probability.rs
A    123      0  crates/spock_engine/tests/probe.rs
M    383     20  crates/spock_engine/tests/trace.rs
A    527      0  crates/spock_engine/tests/trace_logs.rs
M      1      1  crates/spock_engine/tests/types.rs
M      2      0  crates/spock_gpu/src/eval.rs
M      3      0  crates/spock_gpu/src/layout.rs
M     10      0  crates/spock_gpu/src/lib.rs
M     31      0  crates/spock_gpu/src/lower.rs
M      5      1  crates/spock_gpu/src/msl.rs
M      1      0  crates/spock_gpu/tests/parity.rs
M     14     12  crates/spock_wasm/src/lib.rs
```

</details>

<details>
<summary>Language, lowering, proof extensions and editors (66)</summary>

```text
A    285      0  crates/spock_ir/src/commit.rs
M    473     12  crates/spock_ir/src/lib.rs
M    397     25  crates/spock_ir/src/sroa.rs
A    303      0  crates/spock_ir/src/subaction.rs
M    111      1  crates/spock_ir/src/trace.rs
M     16      1  crates/spock_lsp/src/analysis.rs
M      3      2  crates/spock_lsp/src/facts.rs
A     97      0  crates/spock_smt/src/commit.rs
M     10      6  crates/spock_smt/src/decode.rs
M      1      1  crates/spock_smt/src/progress.rs
A    142      0  crates/spock_smt/tests/effects.rs
M      5      1  crates/spock_smt/tests/progress.rs
A     91      0  crates/spock_smt/tests/sum_expansion.rs
M    177     56  crates/spock_syntax/src/ast.rs
M     13      4  crates/spock_syntax/src/diagnostic.rs
M      1      1  crates/spock_syntax/src/formatter.rs
M     44     32  crates/spock_syntax/src/formatter/canonical.rs
M     47      3  crates/spock_syntax/src/formatter/layout.rs
M    246     85  crates/spock_syntax/src/parser.rs
M     24      0  crates/spock_syntax/tests/format.rs
M    109      1  crates/spock_syntax/tests/parse.rs
A    313      0  crates/spock_types/src/effects/cases.rs
A    118      0  crates/spock_types/src/effects/hygiene.rs
A    981      0  crates/spock_types/src/effects/mod.rs
A    160      0  crates/spock_types/src/effects/reach.rs
A    112      0  crates/spock_types/src/effects/traits.rs
A   1418      0  crates/spock_types/src/effects/typed.rs
A    364      0  crates/spock_types/src/effects/visit.rs
A   1029      0  crates/spock_types/src/effects/walk.rs
M     32      0  crates/spock_types/src/files.rs
M    133      5  crates/spock_types/src/lib.rs
A    342      0  crates/spock_types/src/logs.rs
A     61      0  crates/spock_types/src/lower/contracts.rs
A    230      0  crates/spock_types/src/lower/derived.rs
M      3      1  crates/spock_types/src/lower/probability.rs
A    472      0  crates/spock_types/src/lower/stored.rs
M     12      3  crates/spock_types/src/order.rs
A   1276      0  crates/spock_types/src/pure.rs
M    420     23  crates/spock_types/src/trace.rs
A    228      0  crates/spock_types/src/trace/derived.rs
A    560      0  crates/spock_types/tests/effects.rs
A    110      0  crates/spock_types/tests/hygiene.rs
M     62      3  crates/spock_types/tests/trace.rs
M     10      0  editors/README.md
M      4      0  editors/spock.nvim/queries/spock/folds.scm
M     84      7  editors/spock.nvim/queries/spock/highlights.scm
M      5      0  editors/spock.nvim/queries/spock/indents.scm
M      3      0  editors/spock.nvim/queries/spock/locals.scm
M      4      3  editors/spock.nvim/syntax/spock.vim
M      1      1  editors/test/fixtures/highlights.spock
M      5      5  editors/test/highlighting.test.ts
M     26      3  editors/test/tree-sitter.test.ts
M    234     44  editors/tree-sitter-spock/grammar.js
M      4      0  editors/tree-sitter-spock/queries/folds.scm
M     84      7  editors/tree-sitter-spock/queries/highlights.scm
M      5      0  editors/tree-sitter-spock/queries/indents.scm
M      3      0  editors/tree-sitter-spock/queries/locals.scm
M     74      7  editors/tree-sitter-spock/src/scanner.c
M      2      1  editors/tree-sitter-spock/test/corpus/expressions.txt
M     22      3  editors/tree-sitter-spock/test/corpus/items.txt
M      1      1  editors/tree-sitter-spock/test/corpus/range_bounds.txt
A    481      0  editors/tree-sitter-spock/test/corpus/traits.txt
M      2      2  editors/tree-sitter-spock/test/corpus/types.txt
A    176      0  editors/tree-sitter-spock/test/corpus/upstream.txt
M     11      4  editors/tree-sitter-spock/test/highlight/items.spock
A     47      0  editors/tree-sitter-spock/test/highlight/traits.spock
```

</details>

<details>
<summary>Trace formats, drivers, sessions and bindings (110)</summary>

```text
A    894      0  crates/spock/src/trace/package.rs
A    544      0  crates/spock/src/trace/session.rs
A    179      0  crates/spock/tests/derived.rs
A     48      0  crates/spock/tests/derived/lease.spock
A      3      0  crates/spock/tests/derived/ok.jsonl
A     20      0  crates/spock/tests/fixtures/ewd998_trace/README.md
A     28      0  crates/spock/tests/fixtures/ewd998_trace/decode.py
A    654      0  crates/spock/tests/fixtures/ewd998_trace/ewd998_chan_trace.jsonl
A      2      0  crates/spock/tests/golden/trace/a.jsonl
A      2      0  crates/spock/tests/golden/trace/b.jsonl
A      2      0  crates/spock/tests/golden/trace/b_diverges.jsonl
A     85      0  crates/spock/tests/golden/trace/bounded_invariant.json
A     59      0  crates/spock/tests/golden/trace/branching_props_error.json
A     59      0  crates/spock/tests/golden/trace/depth_first_diverges.json
A     61      0  crates/spock/tests/golden/trace/depth_first_invariant.json
A     46      0  crates/spock/tests/golden/trace/depth_first_matches.json
A     55      0  crates/spock/tests/golden/trace/depth_first_unchecked_gate_failed.json
A     82      0  crates/spock/tests/golden/trace/diverges.json
A      2      0  crates/spock/tests/golden/trace/diverges.jsonl
A     25      0  crates/spock/tests/golden/trace/error.json
A      2      0  crates/spock/tests/golden/trace/error.jsonl
A     73      0  crates/spock/tests/golden/trace/gate_failed.json
A     83      0  crates/spock/tests/golden/trace/golden.spock
A     85      0  crates/spock/tests/golden/trace/invariant.json
A      4      0  crates/spock/tests/golden/trace/invariant.jsonl
A    117      0  crates/spock/tests/golden/trace/logs_diverges.json
A     20      0  crates/spock/tests/golden/trace/logs_error.json
A     76      0  crates/spock/tests/golden/trace/logs_matches.json
A     85      0  crates/spock/tests/golden/trace/logs_unchecked_gate_failed.json
A     86      0  crates/spock/tests/golden/trace/mapping_error.json
A      2      0  crates/spock/tests/golden/trace/mapping_error.jsonl
A     70      0  crates/spock/tests/golden/trace/matches.json
A      3      0  crates/spock/tests/golden/trace/matches.jsonl
A     59      0  crates/spock/tests/golden/trace/past_props_error.json
A     67      0  crates/spock/tests/golden/trace/step_property.json
A      2      0  crates/spock/tests/golden/trace/step_property.jsonl
A      3      0  crates/spock/tests/golden/trace/strict.jsonl
A     87      0  crates/spock/tests/golden/trace/strict_diverges.json
A      3      0  crates/spock/tests/golden/trace/strict_fails.jsonl
A     79      0  crates/spock/tests/golden/trace/strict_inconclusive.json
A     77      0  crates/spock/tests/golden/trace/strict_matches.json
A    155      0  crates/spock/tests/rfd0019.rs
A      3      0  crates/spock/tests/rfd0019/a.jsonl
A      2      0  crates/spock/tests/rfd0019/absorb_a.jsonl
A      2      0  crates/spock/tests/rfd0019/absorb_b.jsonl
A      2      0  crates/spock/tests/rfd0019/absorb_last.jsonl
A      2      0  crates/spock/tests/rfd0019/absorb_last_unnamed.jsonl
A      2      0  crates/spock/tests/rfd0019/b.jsonl
A     43      0  crates/spock/tests/rfd0019/bank.spock
A      1      0  crates/spock/tests/rfd0019/empty_lane.jsonl
A      4      0  crates/spock/tests/rfd0019/empty_last.jsonl
A      2      0  crates/spock/tests/rfd0019/last.jsonl
A      4      0  crates/spock/tests/rfd0019/misplaced_a.jsonl
A      2      0  crates/spock/tests/rfd0019/one_trace_step.jsonl
A      3      0  crates/spock/tests/rfd0019/one_trace_stutter.jsonl
A      6      0  crates/spock/tests/rfd0019/probe_last.jsonl
A      2      0  crates/spock/tests/rfd0019/stutter_action.jsonl
A      1      0  crates/spock/tests/rfd0019/stutter_first.jsonl
A    100      0  crates/spock/tests/trace_ewd998.rs
A    163      0  crates/spock/tests/trace_golden.rs
A    466      0  crates/spock/tests/trace_log.rs
A    377      0  crates/spock/tests/trace_logs.rs
A    329      0  crates/spock/tests/trace_session.rs
M     55      0  crates/spock_trace/src/adapters.rs
A    614      0  crates/spock_trace/src/drive.rs
M     17      0  crates/spock_trace/src/event.rs
M     11      2  crates/spock_trace/src/lib.rs
A     90      0  crates/spock_trace/tests/batch_log.rs
A    106      0  crates/spock_trace/tests/drive/cache.spock
A    232      0  crates/spock_trace/tests/drive/cache_background.rs
A    240      0  crates/spock_trace/tests/drive/cache_hook.rs
A     84      0  crates/spock_trace/tests/drive/cache_store.rs
A    162      0  crates/spock_trace/tests/drive/kvs.spock
A    264      0  crates/spock_trace/tests/drive/kvs_bounded.rs
A    293      0  crates/spock_trace/tests/drive/kvs_generated.rs
A    171      0  crates/spock_trace/tests/drive/kvs_store.rs
A     64      0  crates/spock_trace/tests/drive/rooms.spock
A    182      0  crates/spock_trace/tests/drive_cache.rs
A    143      0  crates/spock_trace/tests/drive_kvs.rs
A    188      0  crates/spock_trace/tests/drive_rooms.rs
A     78      0  crates/spock_trace/tests/ewd998_log.rs
M     34      5  plugins/README.md
M    138     23  plugins/npm/spock-trace/README.md
M    309      4  plugins/npm/spock-trace/src/drive.ts
M     14      0  plugins/npm/spock-trace/src/index.ts
M     29     11  plugins/npm/spock-trace/src/recorder.ts
M      8      5  plugins/npm/spock-trace/src/types.ts
A     32      0  plugins/npm/spock-trace/tests/drive-cache.mjs
A    131      0  plugins/npm/spock-trace/tests/drive.test.mjs
M     12      9  plugins/npm/spock-trace/tests/spock-trace.test.mjs
M     37     11  plugins/npm/vitest-spock/src/adapters.ts
M      6      0  plugins/npm/vitest-spock/src/trace.ts
M     11      0  plugins/npm/vitest-spock/src/types.ts
A     58      0  plugins/npm/vitest-spock/tests/log-lines.test.ts
M     16      2  plugins/npm/vitest-spock/tests/vitest-spock.test.ts
M    160     40  plugins/pypi/spock-trace/README.md
M     28      5  plugins/pypi/spock-trace/src/spock_trace/__init__.py
M    278      4  plugins/pypi/spock-trace/src/spock_trace/drive.py
M     17      5  plugins/pypi/spock-trace/src/spock_trace/recorder.py
A     32      0  plugins/pypi/spock-trace/tests/drive_cache.py
A    144      0  plugins/pypi/spock-trace/tests/test_drive.py
M     55      7  plugins/pypi/spock-trace/tests/test_spock_trace.py
M     49      4  plugins/rubygems/spock-trace/README.md
M     35     29  plugins/rubygems/spock-trace/lib/spock/trace.rb
A    208      0  plugins/rubygems/spock-trace/lib/spock/trace/drive.rb
M     10      5  plugins/rubygems/spock-trace/lib/spock/trace/trace.rb
M      1      1  plugins/rubygems/spock-trace/lib/spock/trace/version.rb
A     35      0  plugins/rubygems/spock-trace/test/drive_cache.rb
A    129      0  plugins/rubygems/spock-trace/test/drive_test.rb
M     36      2  plugins/rubygems/spock-trace/test/spock_trace_test.rb
```

</details>

## Kept safety check

Preserve exact search, checked evaluation, valid evidence and diagnostics when upstream takes a different path.

<details>
<summary>Cache identity, sizing, lint and witness quality (14)</summary>

```text
A     80      0  crates/spock/src/arms.rs
A    172      0  crates/spock/src/lint_arms.rs
M    265      9  crates/spock/src/lint_cmd.rs
A    170      0  crates/spock/src/lint_guard.rs
M     33      5  crates/spock/src/suite/assess.rs
M      4      2  crates/spock/src/suite/load.rs
A    140      0  crates/spock/tests/arms.rs
A     76      0  crates/spock/tests/fixtures/arms.spock
M    436      7  crates/spock/tests/lint.rs
M    147     30  crates/spock_check/src/lib.rs
M     58      0  crates/spock_check/tests/cache.rs
M      9      4  crates/spock_lint/src/arms.rs
M    113      6  crates/spock_lint/src/guard.rs
M    174     17  crates/spock_lint/src/lib.rs
```

</details>

<details>
<summary>Machine-closed fairness, inductiveness and valid symmetry (4)</summary>

```text
M      6      1  specs/inner_sequential.spock
M      7      0  specs/lock_hs.spock
M      4      1  specs/multi_paxos.spock
M      2      1  specs/simplified_paxos.spock
```

</details>

<details>
<summary>Proof, replay, nonempty initial states and limits (37)</summary>

```text
A    109      0  crates/spock/src/certificate.rs
M      1      1  crates/spock/src/prove.rs
A    422      0  crates/spock/src/trace/package/replay.rs
A    268      0  crates/spock/src/trace/package/replay/evidence.rs
A    761      0  crates/spock/src/trace/package/replay/tests.rs
A     53      0  crates/spock/tests/empty_init.rs
A     24      0  crates/spock/tests/fixtures/init_nonempty/c2.spock
A     35      0  crates/spock/tests/fixtures/init_nonempty/epr_empty.spock
A     36      0  crates/spock/tests/fixtures/init_nonempty/epr_guard.spock
A     19      0  crates/spock/tests/fixtures/init_nonempty/nv_some.spock
A    120      0  crates/spock/tests/fixtures/refine_spec_errs.spock
A     96      0  crates/spock/tests/fixtures/replay.py
A     32      0  crates/spock/tests/golden/budget_stop.json
A     43      0  crates/spock/tests/golden/error_limit.json
A     58      0  crates/spock/tests/golden/error_undefined.json
A     21      0  crates/spock/tests/golden/trace/error_flag.json
A    117      0  crates/spock/tests/init_nonempty.rs
M     89      1  crates/spock/tests/prove.rs
A    534      0  crates/spock/tests/replay.rs
M    130     15  crates/spock_smt/src/epr.rs
M      2      0  crates/spock_smt/src/evidence.rs
M      4      3  crates/spock_smt/src/lib.rs
M    500    171  crates/spock_smt/src/prove.rs
A    245      0  crates/spock_smt/src/prove/liveness.rs
A    316      0  crates/spock_smt/src/prove/nonvacuity.rs
M     57      3  crates/spock_smt/src/solver.rs
M      2      0  crates/spock_smt/src/symbolic.rs
M     32     25  crates/spock_smt/tests/audit_soundness_regressions.rs
A    224      0  crates/spock_smt/tests/constrained.rs
A    184      0  crates/spock_smt/tests/fixtures/bakery__two_procs__N.spock
A     86      0  crates/spock_smt/tests/fixtures/fifo__three_messages__Q_LEN.spock
A     82      0  crates/spock_smt/tests/fixtures/token_ring__six__N.spock
A    191      0  crates/spock_smt/tests/init_nonempty.rs
M     37      6  crates/spock_smt/tests/nat.rs
M      5      1  crates/spock_smt/tests/oracles.rs
M    102     41  crates/spock_smt/tests/prove_and_symbolic.rs
A    268      0  crates/spock_smt/tests/ranking.rs
```

</details>

<details>
<summary>Search, state identity and defined operations (44)</summary>

```text
M      7      2  crates/spock_engine/src/bitvec.rs
M      0      6  crates/spock_engine/src/branch.rs
A    543      0  crates/spock_engine/src/cert.rs
M      9      4  crates/spock_engine/src/hoist.rs
M     89     22  crates/spock_engine/src/layout.rs
M     90     14  crates/spock_engine/src/lib.rs
M    209      8  crates/spock_engine/src/live.rs
A    234      0  crates/spock_engine/src/live/sub_action.rs
A    639      0  crates/spock_engine/src/pack.rs
M     21      7  crates/spock_engine/src/por.rs
M    386     29  crates/spock_engine/src/properties.rs
M     77     24  crates/spock_engine/src/report.rs
M    399    500  crates/spock_engine/src/requires.rs
M   2386    453  crates/spock_engine/src/search.rs
M      8      5  crates/spock_engine/src/search/probability_check.rs
M   1021    423  crates/spock_engine/src/seen.rs
M    256     85  crates/spock_engine/src/store.rs
M      3      3  crates/spock_engine/tests/assumptions.rs
M      3      0  crates/spock_engine/tests/bitvec.rs
M     11      2  crates/spock_engine/tests/branching.rs
M     16      8  crates/spock_engine/tests/calls.rs
A    206      0  crates/spock_engine/tests/defined.rs
A    130      0  crates/spock_engine/tests/empty_init.rs
M      7      4  crates/spock_engine/tests/fair_reachability.rs
A    120      0  crates/spock_engine/tests/folds.rs
M      1      1  crates/spock_engine/tests/initial.rs
M     11      0  crates/spock_engine/tests/literals.rs
M     95      1  crates/spock_engine/tests/liveness.rs
M      3      0  crates/spock_engine/tests/nat.rs
M     11      2  crates/spock_engine/tests/reads.rs
A    100      0  crates/spock_engine/tests/seq_sum.rs
M     33      0  crates/spock_engine/tests/sets.rs
A    418      0  crates/spock_engine/tests/trace_final_closure.rs
M     46     19  crates/spock_ir/src/coi.rs
M     68      3  crates/spock_ir/src/validate.rs
M      2      0  crates/spock_ir/tests/nat.rs
M     16      0  crates/spock_ir/tests/validate.rs
M     33      0  crates/spock_types/src/lower/bitvec.rs
A    159      0  crates/spock_types/src/lower/dependencies.rs
A    685      0  crates/spock_types/src/lower/ranking.rs
M     78      7  crates/spock_types/src/lower/refine.rs
A    382      0  crates/spock_types/src/symmetry.rs
M     64      2  crates/spock_types/tests/bitvec.rs
A    210      0  crates/spock_types/tests/symmetry.rs
```

</details>

## Refusal or gate

Keep unsupported inputs explicit and make wider language support, reduced search and remote execution opt-in where required.

<details>
<summary>Command routing and check options (12)</summary>

```text
M     44     42  cloud/runner/server.mjs
M      2      0  cloud/src/protocol.ts
A     32      0  cloud/test/check-args.test.mjs
M     11      6  crates/spock/src/cloud_cmd.rs
M    268     52  crates/spock/src/daemon/mesh.rs
M     79    289  crates/spock/src/daemon/server.rs
M    906     38  crates/spock/src/main.rs
M     12    176  crates/spock/src/mcp_cmd.rs
M     34      7  crates/spock/src/suite/run.rs
M   1248      1  crates/spock/tests/check.rs
A    176      0  crates/spock/tests/check_one_memory.rs
M    152     90  crates/spock/tests/daemon_trace_mcp.rs
```

</details>

<details>
<summary>Experimental language selection (2)</summary>

```text
M      4      0  crates/spock_check/Cargo.toml
M      4      0  crates/spock_types/Cargo.toml
```

</details>

<details>
<summary>Experimental syntax, instantiation and opacity (27)</summary>

```text
A    260      0  crates/spock/tests/fixtures/pure_traits/garage.spock
M      2      0  crates/spock/tests/generics.rs
A    187      0  crates/spock/tests/pure_traits.rs
M      1      0  crates/spock/tests/traits.rs
M     63     19  crates/spock_check/tests/ergonomics.rs
M     19      4  crates/spock_check/tests/generics_hofs_rel.rs
M     45     27  crates/spock_check/tests/ghost.rs
M     17      2  crates/spock_check/tests/optimization_parity.rs
M    168     57  crates/spock_engine/tests/traits.rs
M   1397    255  crates/spock_types/src/lower.rs
M    135     27  crates/spock_types/src/lower/defunc.rs
M    218    126  crates/spock_types/src/lower/generics.rs
M     53    148  crates/spock_types/src/lower/ghost.rs
M     33      8  crates/spock_types/src/lower/hofs.rs
M    120      4  crates/spock_types/src/lower/make.rs
A    258      0  crates/spock_types/src/lower/pure_impls.rs
M   1105    474  crates/spock_types/src/lower/traits.rs
M     44      2  crates/spock_types/src/lower/try_op.rs
M    156      1  crates/spock_types/tests/generics.rs
M    149      0  crates/spock_types/tests/imports.rs
M    127      1  crates/spock_types/tests/lower.rs
A    259      0  crates/spock_types/tests/opt_in.rs
A      6      0  crates/spock_types/tests/opt_in/opted.spock
A      6      0  crates/spock_types/tests/opt_in/plain.spock
A    190      0  crates/spock_types/tests/parity.rs
A   2343      0  crates/spock_types/tests/range_traits.rs
M    140     76  crates/spock_types/tests/traits.rs
```

</details>

<details>
<summary>Local validation and credit for complete replies (7)</summary>

```text
M     45      5  plugins/npm/spock-trace/src/coverage.ts
M     16      4  plugins/npm/spock-trace/src/runner.ts
A     97      0  plugins/npm/spock-trace/tests/coverage-reports.test.mjs
M     14     19  plugins/npm/vitest-spock/src/node/runner.ts
M     52     23  plugins/pypi/spock-trace/src/spock_trace/runner.py
A    136      0  plugins/pypi/spock-trace/tests/test_coverage_reports.py
M     33     28  plugins/rubygems/spock-trace/lib/spock/trace/runner.rb
```

</details>

<details>
<summary>Trace eligibility, omitted actions and certificate values (18)</summary>

```text
M    781    289  crates/spock/src/trace.rs
A    416      0  crates/spock/src/trace/drive.rs
A     49      0  crates/spock/tests/fixtures/unchecked.spock
A     25      0  crates/spock/tests/fixtures/unchecked_refusals.spock
A     11      0  crates/spock/tests/fixtures/unchecked_stateless.spock
A     88      0  crates/spock/tests/golden/trace/unchecked_diverges.json
A     79      0  crates/spock/tests/golden/trace/unchecked_gate_failed.json
A     91      0  crates/spock/tests/golden/trace/unchecked_invariant.json
A     76      0  crates/spock/tests/golden/trace/unchecked_matches.json
A     93      0  crates/spock/tests/golden/trace/unchecked_strict_diverges.json
A     85      0  crates/spock/tests/golden/trace/unchecked_strict_inconclusive.json
M    263      7  crates/spock/tests/trace.rs
A    461      0  crates/spock/tests/trace_drive.rs
A    222      0  crates/spock/tests/trace_strict.rs
A    336      0  crates/spock/tests/trace_unchecked.rs
A    476      0  crates/spock_ir/src/value_bytes.rs
M    102     28  crates/spock_trace/src/check.rs
A     47      0  crates/spock_trace/tests/unchecked.rs
```

</details>

## Build and CI

Build and test the vendored workspace with Vrai’s dependencies, generated artifacts, differential checks and performance harnesses.

<details>
<summary>Benchmarks, lint, oracles and test harnesses (121)</summary>

```text
A     71      0  bench/effects/README.md
A    150      0  bench/effects/chang_roberts.spock
A    128      0  bench/effects/chang_roberts_inline.spock
A    250      0  bench/effects/echo.spock
A    219      0  bench/effects/huang.spock
A    183      0  bench/effects/lamport_mutex.spock
A     12      0  bench/effects/patch_typed_only.py
A     12      0  bench/effects/patch_walk_only.py
A    102      0  bench/effects/reduce.py
A    196      0  bench/effects/replicated_log.spock
A    192      0  bench/effects/results/2026-12-08.md
A     70      0  bench/effects/results/2026-12-10-reduce.md
A    241      0  bench/effects/rq1.py
A    226      0  bench/effects/rq2_mutants.py
A    131      0  bench/effects/symmetry/README.md
A    131      0  bench/effects/symmetry/replicas_disk_sym.spock
A    237      0  bench/effects/symmetry/two_phase_sym.spock
A    170      0  bench/effects/token_ring.spock
A    178      0  bench/effects/token_ring_inline.spock
A    133      0  bench/effects/two_phase.spock
A    109      0  bench/effects/two_phase_inline.spock
A     83      0  bench/effects/voucher_life_cycle.spock
A    306      0  bench/effects/voucher_transaction.spock
A      5      0  bench/perf/cover.txt
A     17      0  bench/perf/models.txt
A    457      0  bench/perf/perf.py
A     72      0  bench/perf/results/2026-12-06.md
A    169      0  bench/perf/results/2026-12-07-warpspec.md
A    109      0  bench/perf/test_perf.py
A    305      0  crates/spock/tests/fixtures/ewd998_trace/tlc/EWD998ChanTraceOrdered.tla
A      3      0  crates/spock/tests/fixtures/ewd998_trace/tlc/OrderDump.cfg
A      4      0  crates/spock/tests/fixtures/ewd998_trace/tlc/OrderDump.tla
A     52      0  crates/spock/tests/fixtures/ewd998_trace/tlc/compare-2026-12-06.txt
A     15      0  crates/spock/tests/fixtures/ewd998_trace/tlc/compare.sh
A     41      0  crates/spock/tests/fixtures/ewd998_trace/tlc/mutants.py
A    654      0  crates/spock/tests/fixtures/ewd998_trace/tlc/ordered.ndjson
M     11     12  crates/spock_engine/bench/ceilings.rs
M      6     11  crates/spock_engine/bench/lamport_native.rs
A     64      0  crates/spock_engine/bench/multilog_stats.rs
M      3      0  crates/spock_engine/bench/session_push.rs
M     17      3  crates/spock_engine/bench/trace_speed.rs
A    100      0  crates/spock_engine/examples/compose_tally.rs
A     73      0  crates/spock_engine/examples/compose_tally/compare.rs
A     96      0  crates/spock_engine/examples/compose_tally/fixtures.rs
A    144      0  crates/spock_engine/examples/compose_tally/graph.rs
A     31      0  crates/spock_engine/examples/compose_tally/justfile
A     91      0  crates/spock_engine/examples/compose_tally/regressions.rs
A    280      0  crates/spock_engine/examples/compose_tally/sync.spock
A    213      0  crates/spock_engine/examples/compose_tally/tally.rs
M    263     99  crates/spock_oracle/src/main.rs
A    129      0  crates/spock_oracle/src/recorded.rs
M     20      0  crates/spock_oracle/src/tlc.rs
M      8      8  crates/spock_smt/src/cdcl.rs
A     28      0  crates/spock_syntax/examples/fmt_stdin.rs
A    475      0  crates/spock_syntax/tests/roundtrip.rs
A    328      0  crates/spock_syntax/tests/roundtrip/generate.rs
A    739      0  crates/spock_syntax/tests/roundtrip/unparse.rs
A    163      0  crates/spock_types/examples/ast_dump.rs
A     46      0  crates/spock_types/examples/graph/mod.rs
A    163      0  crates/spock_types/examples/surface_ast_dump.rs
A      1      0  plugins/compare/quint-connect/.gitignore
A     30      0  plugins/compare/quint-connect/README.md
A     37      0  plugins/compare/quint-connect/cache.mjs
A     50      0  plugins/compare/quint-connect/cache.qnt
A    201      0  plugins/compare/quint-connect/compare.test.mjs
A     14      0  plugins/compare/quint-connect/package.json
A     93      0  plugins/crosscheck.py
M      2      2  plugins/npm/spock-trace/tests/cjs-smoke.test.cjs
M     17      5  redteam/README.md
A    135      0  redteam/codegen/compile_corpus.py
A     41      0  redteam/codegen/fixtures/awkward_names.spock
A    449      0  redteam/engine/cache_fuzz.py
A    195      0  redteam/engine/effects_reduce_diff.py
M      5      0  redteam/engine/expr_fuzz.py
A    451      0  redteam/engine/owes_diff.py
A    540      0  redteam/engine/rewrite_fuzz.py
A     28      0  redteam/engine/rewrite_slow.txt
A     43      0  redteam/engine/symmetry_corpus/c2_choose_ties.spock
A     40      0  redteam/engine/symmetry_corpus/c3_choose_ties.spock
A     40      0  redteam/engine/symmetry_corpus/c4_choose_ties.spock
A     30      0  redteam/engine/symmetry_corpus/pr55_partial_reads.spock
M    159     21  redteam/engine/symmetry_fuzz.py
A     70      0  redteam/engine/test_cache_fuzz.py
A    342      0  redteam/engine/test_rewrite_fuzz.py
A     53      0  redteam/oracles.sh
A     31      0  redteam/perf/fields/README.md
A    320      0  redteam/perf/fields/fields.py
A     40      0  redteam/perf/fields/results/default.jsonl
A     57      0  redteam/perf/multilog/MEASUREMENTS.md
A    110      0  redteam/perf/multilog/README.md
A     65      0  redteam/perf/multilog/b6.sh
A     25      0  redteam/perf/multilog/ewd_logs.py
A      5      0  redteam/perf/multilog/paxos_b6/ids/a1.jsonl
A      6      0  redteam/perf/multilog/paxos_b6/ids/a2.jsonl
A      6      0  redteam/perf/multilog/paxos_b6/ids/a3.jsonl
A      5      0  redteam/perf/multilog/paxos_b6/ids/a4.jsonl
A      4      0  redteam/perf/multilog/paxos_b6/ids/a5.jsonl
A     11      0  redteam/perf/multilog/paxos_b6/ids/leader.jsonl
A      5      0  redteam/perf/multilog/paxos_b6/seen/a1.jsonl
A      6      0  redteam/perf/multilog/paxos_b6/seen/a2.jsonl
A      6      0  redteam/perf/multilog/paxos_b6/seen/a3.jsonl
A      5      0  redteam/perf/multilog/paxos_b6/seen/a4.jsonl
A      4      0  redteam/perf/multilog/paxos_b6/seen/a5.jsonl
A     11      0  redteam/perf/multilog/paxos_b6/seen/leader.jsonl
A     58      0  redteam/perf/multilog/paxos_logs.py
A     45      0  redteam/perf/multilog/paxos_models.spock
A     25      0  redteam/perf/multilog/reject_log.py
A     21      0  redteam/perf/multilog/run.sh
A      4      0  redteam/perf/newer-than-baseline.txt
A     31      0  redteam/perf/test_verdict_diff.py
A    206      0  redteam/perf/verdict_diff.py
A   1313      0  redteam/rewrite.py
A    949      0  redteam/testgen/graph_fuzz.py
A     97      0  redteam/testgen/write_prune_diff.py
A    530      0  redteam/trace/rich_oracle.py
A    952      0  redteam/trace/trace_oracle.py
A    110      0  redteam/walks/batch_parity.py
A      8      0  redteam/walks/justfile
A    107      0  redteam/walks/test_walk_oracle.py
A    347      0  redteam/walks/walk_oracle.py
A   2902      0  specs/tlc_answers.json
```

</details>

<details>
<summary>Editor generation and acceptance (7)</summary>

```text
M     13      6  editors/scripts/generate.ts
M      1      1  editors/scripts/test-neovim.mjs
M      6      1  editors/tree-sitter-spock/scripts/acceptance.mjs
M   2243    646  editors/tree-sitter-spock/src/grammar.json
M    923     48  editors/tree-sitter-spock/src/node-types.json
M  36198  21067  editors/tree-sitter-spock/src/parser.c
M     14      3  editors/vscode-spock/syntaxes/spock.tmLanguage.json
```

</details>

<details>
<summary>Workspace, vendoring and workflows (26)</summary>

```text
A      5      0  .github/testbeds/multipaxos.expected
A      6      0  .github/testbeds/paxos.expected
A      3      0  .github/testbeds/raft.expected
D      0    310  .github/workflows/ci.yml
A     45      0  .github/workflows/codegen.yml
A    123      0  .github/workflows/compare.yml
A    150      0  .github/workflows/perf.yml
A     20      0  .github/workflows/scheduled.yml
A    615      0  .github/workflows/testbeds.yml
D      0    166  .github/workflows/verify-release.yml
M      3      2  AGENTS.md
M      6      0  Cargo.lock
M     13      2  Cargo.toml
A     78      0  MERGING.md
A    124      0  ci/gate.sh
A     59      0  ci/install-nightly.sh
A     71      0  ci/known-failures-no-z3.txt
A     32      0  ci/known-failures.txt
A    200      0  ci/nightly.sh
A     57      0  ci/test-known.sh
M      4      0  crates/spock/Cargo.toml
M     39      1  crates/spock/build.rs
M     17      0  crates/spock_engine/Cargo.toml
M      2      0  crates/spock_ir/Cargo.toml
M      4      1  crates/spock_report/Cargo.toml
M      1      0  crates/spock_syntax/Cargo.toml
```

</details>

## Our patch

Isolate fixes to solver cost, symmetry, measurement and recorder behavior for separate review or upstream submission.

<details>
<summary>Guarded map reads and checked evaluation (1)</summary>

```text
M    741    285  crates/spock_smt/src/encode.rs
```

</details>

<details>
<summary>Recorder admission, close and scoped logging (4)</summary>

```text
M     44      1  plugins/rubygems/spock-trace/lib/spock/trace/logger.rb
M     57      7  plugins/rubygems/spock-trace/lib/spock/trace/recorder.rb
A    106      0  plugins/rubygems/spock-trace/test/recorder_atomicity_test.rb
A     90      0  plugins/rubygems/spock-trace/test/recorder_delivery_test.rb
```

</details>

<details>
<summary>Skip identity permutations (2)</summary>

```text
M     68      9  crates/spock_engine/src/symmetry.rs
M    184     63  crates/spock_engine/tests/symmetry.rs
```

</details>

<details>
<summary>Session stack measurement and growth failure injection (1)</summary>

```text
M     20      5  crates/spock_engine/src/threads.rs
```

</details>
