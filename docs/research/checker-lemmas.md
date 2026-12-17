# F0019, #440. Checker lemmas, checkpoint 1

[CheckerLemmas](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/CheckerLemmas.lean)
contains three **drafts**. Each still depends on the three private
admissions below. The first two use declaration uniqueness from existing
selection. All three refer to the same successful recording history.

* `callableCoverage` gives a visit position for every function or action
  signature in the final table. Formulas have no such signature.
* `declarationPreservation` relates every visited block to its final item,
  unit, kind, parameter types, receiver-inclusive arity and result.
* `resolvedInputStability` preserves units, model and plain substitutions.
  `recordingStartOfStable` then gives the original input for replay.
  Neither requires selection.

[CheckerSchedule](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/CheckerSchedule.lean)
proves the following reductions. It uses the unchanged `BodyHistory`
and `BodyVisits` modules from statement checkpoint 2.

| Checker phase | Proved | Open |
| --- | --- | --- |
| Declarations through `defineConsts` | Resolve the canonical input and recover the clean setup run. | `setupEffects` must match declared headers to ordinary jobs, account for pending instances and preserve the input. |
| Ordinary units and headers | Fold the actual jobs in order. Header enumeration and parameter installation preserve state. | `visitEffects` must preserve the input and earlier declarations through each ordinary or specialized body and account for new jobs. |
| First and second drains | Zero fuel fails. An empty queue finishes. Popping a job transfers its declaration to a visit. Continue with the queue left by its body. | Both use the same `visitEffects`. |
| Model lowering between drains | Compose earlier visits with new registrations and the second drain. | `loweringEffects` must preserve the input and declarations and account for instances added by model or spec references. |
| Recursion check and effects | The check preserves state. Updating effects preserves the lookups and input fields. | None. |

The `experimental-whole-batch` gate audits 15 proved schedule results.
The [generic initializer control](../../formal/Pipeline/scripts/WholeBodyLimitsTest.lean#L154)
selects `G<Int>::make` while it is pending. The second drain supplies
the visit. A Boolean in its Int field instead makes the check and
history fail at the same span. The prefix shows why the proof needs
the completed run. It gives no reason to strengthen selection.
