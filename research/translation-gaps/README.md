# Experimental translation inventory for #248 and #249

The run and justfile use implementation base
`8fa28feb63178f2a4ad68dd500343afe10a7ba20`. Review fixes start at
`a59f3115a1e4d94a223de8d04908606ecbfd7f1e`.

153 Rust entries under spock/examples and spock/specs yielded 264 models. Rust refused
zero, Lean accepted all 264 and zero lacked IR. The gap appears inside accepted
models and in validating the lowering.

| Observation | Count |
|---|---:|
| Requested invariants / step properties / refinements / temporal | 327 / 42 / 37 / 151 |
| Temporal translated / unsupported | 110 / 41 |
| Models with at least one unsupported temporal request | 33 |
| Lean CLI ledger established / unknown / slow / unsupported | 55 / 6 / 25 / 65 |
| F0020 spike match / different / lift refused | 233 / 7 / 24 |
| Proved check passed / unproved | 188 / 76 |

The 65 unsupported CLI requests include the 41 translation failures plus 19
blocked by constraints and five by shape. CLI results come from the committed
property ledger. No search was rerun. Nine external testbed rows are outside
the corpus. Refinement-generated predicates do not count as new requests.

For [#248 and #249](../../docs/F0019-surface-semantics.md#translation-proof-commitments),
100 models declare fairness, including 23 with no temporal request and two
with no property request of any kind. None reported ignored fairness.
The three fair fields are declaration presence, Lean expansion count and IR
binder count. Different counts can result from quantification. This census
cannot show that every condition has the intended meaning, define the valid
input language independently or transfer counterexamples back to source.

45 spike matches lack a passing proved check. Across all 76 unproved models,
68 refused the proved lift and eight failed the proved comparison.
For six of those eight, the spike normalizer **succeeds** where the proved
comparison fails. [Check.lean](../../formal/Pipeline/Pipeline/Lowering/Check.lean#L77-L84)
labels these parts `normalisation`. Five involve init and three involve next,
overlapping on both keyed_log models. Only bosco.four and sliding_puzzles.klotski
retain structural differences in next after spike normalization.

Failure to validate leaves the relationship open. A passing
[proved check](../../docs/F0020-lowering-validation.md) supplies one premise
of a conditional safety theorem. It establishes neither IR safety nor any
temporal claim. These are binary observations, with no new theorem or audit.

## Recurring gaps

Rank by distinct affected models per diagnostic. A model can appear in several
groups. The first record of inventory.jsonl lists every group including
singletons. To pick small investigations, separate specific operations from
broad locations. The counts measure exposure, with no estimate of effort.

| Specific gap | Models per gap |
|---|---:|
| Spike next difference | 6 |
| Temporal once, spike random | 5 each |
| Temporal almost_surely and possibly, spike bit vectors, nested match patterns and match step on a non-variant | 4 each |
| Temporal positively_all and prev_distinct, spike nested match step patterns | 3 each |
| Temporal historically, inevitably and since, spike toNat | 2 each |

The other spike difference is in braf.braf. Its nine indexed stepProps
fields count as one affected model. The model rows retain each field.

The proved lift first stops at next in 28 models and init in 20. Inspect
those parts before assigning a shared cause. Other recurring sites include
State::type_ok (5), State::at_most_one (4), State::invariant (2) and declared
types (2). The generic temporal formula diagnostic covers 12 models. Constraints
block 17 models and CLI shape blocks five. Spike diagnostics describe a
different lift and cannot explain proved refusals on their own.

## Reproduce

Use this directory's justfile. Give prepare a fresh absolute directory under
/private/tmp and the absolute path of a trusted checkout with Lean caches.
It exports the pinned base without Git replacements, uses one private Rust
target directory and builds the pipeline once. Run pin, experimental-export,
experimental-capture, experimental-report and controls with that same directory.
The pin recipe records local SHA-256 hashes before execution. Compare with
pins.sha256 for byte identity to this run. Build paths can change hashes.
Export hashes every .spock file under examples and specs before and after
running both Rust exporters. All imports in this corpus are in that set.
The SHA-256 manifest in export.sha256.json binds the complete source paths
and bytes to the graphs, exporter records, pins and individual IR files.
Capture verifies this manifest before and after lowering. It records the
manifest digest alongside the pipeline, driver, census and result hashes in
capture.sha256.json. Reporting checks both stages and compares the generated
JSON Lines with the checked-in file. Use a trusted private directory with no
concurrent writers. Older captures need a fresh export.

Each subsequent record identifies an entry path and model, settings (including
binding digest where applicable), qualified requests, translation and lowering
outcomes. An empty request object records inventory only. Temporal error is
null on translation success for accepted models. The join uses the exact
entry and model, checks flattened filenames for collisions and uses CI's
property reconciliation for effective names, aliases and inline offsets.
Missing observations fail the comparison. F0020 is compared against both
committed ledgers. There is no assumption that an absent result matched.

Controls run with PYTHONOPTIMIZE=2. They check the clean report, then
exercise the same report executable on isolated copies with malformed
census fields, ignored fairness, missing records and stale evidence.
The source control removes the final one_change declaration from an isolated
lease_deadline.spock, keeping two_changes and all exported evidence intact.
Both capture and reporting must reject that file.
See [round 2 evidence](evidence.md#round-2) for the observed results.
