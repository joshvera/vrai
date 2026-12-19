# F0019, #440. Checker proofs for the round 9 interface

Import [CheckerLemmas](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/CheckerLemmas.lean)
for three theorems about the same successful recording history.

* `callableCoverage` gives a visit position for every function or action
  signature in the final table. Formulas have no such signature.
* `declarationPreservation` relates every visited block to its final item,
  unit, kind, parameter types, receiver-inclusive arity and result.
* `resolvedInputStability` preserves units, model and plain substitutions.
  `recordingStartOfStable` then gives the original input for replay.

The first two use the declaration uniqueness already implied by successful
root selection. Input stability and recovery of the recording start require
no selection.

## Why the final table agrees with the visits

During setup, `declareCallables` writes the item before checking the
signature. Checking a type can register another method. `CheckerDistinct`
separates ordinary header keys from the final instance log, and
`Stage.register` in `CheckerBook` protects the item and the vacant callable
slot through that interval. `CheckerSetup` matches the source headers to
the actual ordinary visits, including each visit's unit and lookup.

`CheckerTrace` proves that each completed body's instance log and the log
after model lowering are suffixes of the final log. Its uniqueness rules
out a second registration of the same key even during a nested type check.
The mutual induction on checker depth accounts for all newly queued
methods. `CheckerSchedule` transfers pending declarations to visits at
each pop and proves that the second drain leaves no pending jobs.

The `experimental-whole-batch` gate audits 18 results, including the three
theorems above. The [generic initializer control](../../formal/Pipeline/scripts/WholeBodyLimitsTest.lean#L154)
selects `G<Int>::make` while it is pending. The second drain supplies
the visit. A Boolean in its Int field instead makes the check and
history fail at the same span.
