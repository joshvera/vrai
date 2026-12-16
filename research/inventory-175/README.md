# Experimental request comparison for #175

[The differential](../../ci/props.py) already reconciles source requests with
the Rust exporter's inventory. Its [headline snapshot](../../ci/props_inventory.txt)
comes from [expected rows](../../ci/props_expected.txt). The loss check alone
accepts promoting an omitted row to checked when both files change together.
The full differential also compares live observations. Neither step joins
the two separately captured pilot runs below to those rows.

This comparison starts from each pilot's pinned request. It checks the source
bytes, binding fingerprint, qualified name and spans, then follows the Rust
CLI IR's selected function IDs or temporal entries. It checks the exact claim
set for that model, the process record and report, and the disposition in
both existing files. A mismatch exits 1 with `unknown`. Exit 0 means only that
the two comparisons matched.

* [#273](lost_update/request.json) selected `one_proc` with `Proc = {a}`.
  The [IR](lost_update/ir.json) selects `State::no_lost_update` and leaves
  `State::terminated` unselected. The [report](lost_update/report.json) says
  `ok` for the model. Both tiers omit the invariant from temporal comparison.
  The [two-process report](two_procs.json) names the same invariant under a
  different binding and serves only as a substitution control.
* [#177](clock/request.json) selected `mc` with one [temporal request](clock/ir.json).
  The [report](clock/report.json) names `State::error_temporal`. The ledger
  retains Lean's unsupported shape and Rust's `unknown:reported violation`.
  This separate observation cannot validate the historical run.

## Offline checks

Use Python 3.11+ and the local justfile. `just check` opts in with
`--experimental`. `just test` exercises both archives and corruptions in
memory. `just headline` runs the existing snapshot comparison against
`7ec8ff3e15a7bc481f47def366422fc67339653e` and needs that Git history.

The request files come from `a078f769a65a3d8e309edda547f5646da7961d73`
and `1ab9efaf875cc03596ffa9680ca33ae35f27b786`, respectively. The CLI IR
and stdout bytes match the local [#273 observation](lost_update/evidence.json)
and [#177 manifest](clock/manifest.json). The #273 collector receipt names
manifest SHA-256 `6a8716518825accdd77e39c0eae8a0cbca433886cf7d5399e22dae50098d3e5c`.
Both captures used the local CLI identified in the clock request. Its
revision comes from the build record because the executable reports
`spock 0.15.0 (unknown)`.

Trust the original collectors, their build records, the pinned bytes and
agreement between separate export and search processes. This offline subset
does not authenticate the tools, establish freshness, rerun search, prove
coverage or replay a witness. Other models, generalized request resolution,
fairness and operator semantics remain outside this experiment.
