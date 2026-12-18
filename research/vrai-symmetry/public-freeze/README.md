# Public keep freeze after #526

[Hosted run 50234831944](https://github.com/vrai-lang/vrai/actions/runs/50234831944)
checked the [merged candidate](https://github.com/vrai-lang/vrai/commit/fe7348d005f4c8db5fe1cef3a6aa2bace1b0bb71)
using the M0 reference and the reviewed research driver. The
[provenance](provenance.json) records the three revisions and engine source tree.
The [79 public inputs](../FROZEN.sha256) include the contract, raw and projected
checks, clean reference, control scripts, toolchain record and three binaries.
The [scoring amendment](../SCORING-DRAFT.md) remains a draft. This freeze
does not bind a private panel or adopt a scoring change.

The [clean run](v2.json) matched 84 schedules, 12 obligations, 64 development
seeds and 100 matrix cells. [M1 through M3](dev1.json) and [M4 through M6](dev2.json)
reproduced their registered discrepancies. M4 and M5 produced Unmodelled at
step 4 with fields `prior.initial` and `witness.row` respectively. The raw checks
also rejected both. M2 and M6 matched in reverse order.

All [four historical groups](history.json) reproduced the expected loss of
errors. The #55 replay removes the symmetry guard while retaining the merged
compiler's exhaustive-action and refinement guards. The [default comparator](baseline.json)
was built and its complete 16-test inventory verified. This records its settings
without claiming a comparison on any held-out case.

For independent verification on Linux, use this branch's freeze commit with
the candidate at `candidate/` and the M0 reference at `candidate/reference/`.
Restore artifact `public-freeze-50234831944-1` from the run above into
`candidate/research/vrai-symmetry/results/`. The `check-public-freeze` recipe
in the controller's research justfile compares the committed manifest with
the artifact and verifies every entry. The JSON files here are copies of the
corresponding artifact records.
