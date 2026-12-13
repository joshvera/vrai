# Removal ledger

This ledger records work whose benefit remains unproven. It preserves the
question, a way to answer it and the source needed to repeat the experiment.
An entry is neither a commitment to resume work nor evidence that it failed.

Before removing an item from main, publish its archive tag and verify that
the tag resolves to the recorded commit. The tags below are proposed until
that happens. All target the reviewed snapshot
`22d2153f890944bc1a8c5cd2e0b9ac1be47b6e5d`.

To revisit an item, inspect its tag with `git show` or create a separate
checkout with `git worktree add --detach ../archive-test <tag>`. Run the
experiment against current main. Record the revisions, inputs, results and
decision here. Bring back only the parts that meet the threshold.

The thresholds below are proposed return criteria. They are not measured
results. No performance improvement excuses a weaker verdict, missing
evidence or an unsound check.

## Items

| What it was | Hypothesis | Cheapest experiment and return threshold | Archive tag and target | Source PR |
|---|---|---|---|---|
| Public `--contract-limit` flag | Users benefit from checking a bounded prefix before exhausting the byte domain. | Identify one real caller outside the regression suite that needs a prefix. On its workload, compare ten paired full and limited runs. Require at least 2x lower median wall time and a useful diagnostic before exhaustion. Every incomplete clean run must remain `unknown`, including one with a witness. Keep truncation controls internally regardless. | `archive/contract-limit-22d2153f` at `22d2153f` | [#251](https://github.com/joshvera/vrai/pull/251), [#262](https://github.com/joshvera/vrai/pull/262) |
| M2 replay recipes, host-specific setup and ignored control suite | Historical cross-binary replay catches defects that portable tests with fresh seals miss. | First port the nine ignored test groups and preserve their distinct failure cases. Run the portable suite and the historical comparison against the same seeded defects in checker identity, package identity and witness multiplicity. Require at least one genuine defect caught only by the historical comparison, reproducible from a clean checkout on two machines. Restore only that additional coverage. | `archive/replay-m2-22d2153f` at `22d2153f` | [#288](https://github.com/joshvera/vrai/pull/288) |
| Gate memo keys derived from path filters | Narrower keys save enough CI work to justify maintaining a second description of suite inputs. | Replay the last 30 merged changes using conservative and proposed keys with recorded job durations. Require at least 10% fewer runner-minutes for the affected suites. Independently enumerate their repository inputs and mutate each in turn. Require zero stale hits, including `ci/rank/sfr.spock`, workflow changes and root-level glob matches. | `archive/gate-filter-memo-22d2153f` at `22d2153f` | [#265](https://github.com/joshvera/vrai/pull/265) |
| README drift checker and `readme-check` recipe | Executing marked documentation examples catches user-visible drift that ordinary integration tests miss. | Run the retained README examples against the current binary. Seed a stale source excerpt, changed output, empty output block and unexpected exit status with matching text. Require four refusals, zero failures on unchanged examples and at least one defect missed by existing integration tests. Verify that README-only and JSONL-only changes schedule the check and invalidate its memo. | `archive/readme-check-22d2153f` at `22d2153f` | [#279](https://github.com/joshvera/vrai/pull/279) |
| Unbounded inference and liveness plans, learner experiments and generated certificates | Automated inference can discharge useful obligations that plain `spock prove` leaves open on models with unbounded data and fixed process counts. | Start with the archived `coffee_can` and `real_time_hour_clock` data-parametric cases. Generate fresh candidates and independently recheck them with current `spock prove`. Require both files to gain a checked proof, at least one obligation beyond well-definedness to close, no additional unchecked obligations and zero false proofs across the 11 U-R negative controls. This reopens the inference pilot only. Liveness additionally requires the archived `drain` proof for every `N` to pass Lean kernel checking. | `archive/unbounded-inference-22d2153f` at `22d2153f` | [#151](https://github.com/joshvera/vrai/pull/151) |
| `engine_hot.py` and the historical engine function inventory | A structural check can catch accidental changes to the explicit search loop before a performance benchmark detects them. | Regenerate the inventory on the proposed implementation base. Seed one edit each in the level loop, a worker, a transitively called evaluator and a function outside the search path. Require all three search edits to be flagged and the unrelated edit to pass. Demonstrate one flagged edit that the existing file-level policy would permit. Keep the ordinary performance gate. | `archive/engine-hot-22d2153f` at `22d2153f` | [#151](https://github.com/joshvera/vrai/pull/151) |

## Preservation requirements

- Keep the contract truncation and failure-precedence regression cases.
- Replace the M2 controls before deleting their historical runner. Keep
  exact checker identity, package identity and complete witness evidence.
  A Git tag alone does not preserve external binaries or fixture exports.
  Record how to obtain or regenerate those inputs before removal.
- Restore conservative memo keys and complete path coverage before
  retiring filtered memoization.
- Keep executable examples covered by integration tests.
- Keep the inference scope decisions and proof boundaries in a short
  decision record. A successful experiment does not establish a Lean
  guarantee or justify enabling inference by default.
- Regenerate any engine inventory against the implementation being tested.
  Historical line numbers cannot establish coverage of current code.
