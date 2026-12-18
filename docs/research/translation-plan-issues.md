Drafts for [F0028](../F0028-translation-completeness-plan.md). None filed.
File after the design lands so the main links resolve. Each first line
is a title. Update assignments and base on pickup.

---

lean: checked record models lack a source-only completeness theorem

A translator that refuses everything still satisfies `accept_iff`. Recording can itself reject graphs that pass the plain checker. The #440 split starts after selection.

For each graph the plain checker accepts, prove it is in scope or has a unique witnessed first refusal. Prove the two outcomes disjoint. Derive recording, selection, coverage, typed acceptance and exact retention for named, inline and atom frames.

Use the indexed split only inline. Adapt named specs to keep the original reference and position, action definitions in their defining unit and predicates in the model unit. Audit the premises and axioms in CI.

Prove base membership and apply the theorem to the named lock, plain inline clock and both lost-update declarations. Swap init and next in the last pair. Require the plain check to pass and `Order` to identify the first displaced entry with its index, span, expected key and actual key. Save this input for step 7.

Test closed ranges, known endpoint faults with symbolic fallback, unknown sizes and mandatory enumeration. Add a fresh layout without new body proofs. Test conflicting spans under both modes, a non-Boolean predicate and a lost duplicate. An always-refusing translator and one consuming extra fuel at the boundary must both break completeness with the same valid source witness.

Notes:
Part of #248. Depends on #440. Supersedes the per-model strategy in #406. Retain #404 and #405 as regression targets. Project 8 atom candidates. The 47 named and 6 plain inline rows are record screens only. See [F0028 step 1](https://github.com/vrai-lang/vrai/blob/main/docs/F0028-translation-completeness-plan.md#1-prove-the-base-scope).

Owner, independent reviewer and branch unassigned. Planning base `3cfcc717`.

---

lean: constant reads through range bounds fall outside whole-model completeness

The constant frame rules out dependencies in recorded type bounds. Walking expression ranges misses the separate route through generated checks and type domains. Simply dropping the exclusion can lose a read in a helper.

Close when the base theorem extends to the reviewed inline values and both range endpoints. Match every binding to its declaration, including unused ones. Prove exhaustive, disjoint classification and selector agreement for constant helpers, initialized declarations and bound reads. Include the unused division initializer required by step 4a. Derive the ordered reads at fixed source budgets, restoring the defining unit and recording owner and preserving the exclusive adjustment.

Prove that sibling bindings change the initial field and domain. Exercise both Hanoi bounds, an initialized constant through a helper and a shadowing local. Reject stale provenance, cycles and omitted reads. Recount the two constant cohorts separately.

Notes:
Part of #248. Depends on step 1 and #440. Independent of #512. Of 119 candidates, project up to 6 of 44 without assumptions. Of the remaining 75, 23 clear request shape and 19 then stop at bounds. See [F0028 step 2](https://github.com/vrai-lang/vrai/blob/main/docs/F0028-translation-completeness-plan.md#2-add-constants-and-range-bounds).

Owner, independent reviewer and branch unassigned. Planning base `3cfcc717`.

---

lean: checked assumptions still require an empty range table

A valid model can use a constant both in a state bound and in a closed Boolean assumption. The existing assumption frame cannot admit that combination. An empty assumption list would change the global check.

Close when the same recording yields the base result plus one aligned declaration, read sequence and typed term per assumption occurrence. Prove exhaustive, disjoint classification and selector agreement for closed assumption blocks. Derive `ClosedSound` and `ValueCoverageA` using step 2's helper and bound-read rules. Recover the earlier result when assumptions are absent.

Exercise absent, empty, singleton and repeated requests. Translate true, false and faulting blocks with different sibling bindings. Reject a dropped or swapped occurrence even when the terms coincide. Pin the ordered keys and first refusals in the hosted census.

Notes:
Part of #248. Depends on step 2. Supplies the scope for step 4b of #249. Project up to 11 with constants and 1 with atoms alone, up to 26 including prior cohorts. See [F0028 step 3](https://github.com/vrai-lang/vrai/blob/main/docs/F0028-translation-completeness-plan.md#3-retain-closed-assumptions).

Owner, independent reviewer and branch unassigned. Planning base `3cfcc717`.

---

lean: observable source behavior lacks an independent specification

A source semantics that reads translated terms can reproduce the translator's mistakes. Define observations from original declarations, with no checker tables, translation or target evaluation.

Apply givens and overrides. Evaluate all constants once in dependency order before assumptions and init. An unused integer constant dividing by zero must fail before a false assumption. Repair the constant and require the assumption to fail first.

Close when the executable specification also covers checked arithmetic, ordered initial and successor candidates with errors, constraints, invariants and deadlock. Run only C4 guards and arm order against source alone. Step 9 covers fairness and vacuity. Distinguish disabled, enabled and faulting guards alongside a successful branch. A disabled matching arm must block the wildcard and a different constructor must reach it.

Reverse false and faulting assumptions and check the first failure. Require overflow for the negated minimum in #524 and a block returning it. Keep the graph-only positive literal separate.

Notes:
Extends #249 immediately, independent of #440 and #248. No projected admissions. See the [C4 cases](https://github.com/vrai-lang/vrai/issues/249#issuecomment-7660617212). See [F0028 step 4a](https://github.com/vrai-lang/vrai/blob/main/docs/F0028-translation-completeness-plan.md#4a-specify-source-observations-now).

Owner, independent reviewer and branch unassigned. Planning base `3cfcc717`.

---

lean: typed translation lacks a general source correspondence proof

A well-typed change from `<` to `<=` can add a transition. A successor relation alone can also lose an error when another branch succeeds.

Add a typed loader before the global check. Relate source values to typed layouts and match each constant or first error in dependency order. Require the unused fault before a false assumption. Record any deferred initializer as `ConstInit` with the declaration and unsupported source rule.

Prove bidirectional agreement on step 4a observations over step 3 at sufficient runtime fuel. For bounded evaluation, including loading, prove adequacy or report inconclusive. A terminating countdown using 100,000 unfoldings must succeed. One more must exhaust that budget and agree at higher fuel. Keep exhaustion distinct from an arithmetic error.

Keep a state-only entry and bind helper arguments at calls. Require the changed guard to disagree at equality and run the source controls against both sides in CI.

Keep #249 open for steps 5 and 9.

Notes:
Extends #249. Depends on steps 3 and 4a and resolution of #524 for the affected inputs. The runtime bound is in [Surface/Limits](https://github.com/vrai-lang/vrai/blob/3cfcc717/formal/Pipeline/Pipeline/Surface/Limits.lean#L12-L18). No projected admissions. See [F0028 step 4b](https://github.com/vrai-lang/vrai/blob/main/docs/F0028-translation-completeness-plan.md#4b-prove-source-correspondence).

Owner, independent reviewer and branch unassigned. Planning base `3cfcc717`.

---

lean: validated IR safety leaves source counterexamples unproved

F0020 needs both a successful comparison and IR safety. Failure of either premise supplies no source violation. A reported trace needs a separate proof.

Freeze the step 5 Boolean record grammar and its structural IR rules independently of validation. Construct a lowering for every source in the fragment. For every corresponding pair prove matching load outcomes, including the unused fault before assumptions, and successful validation whenever loading succeeds. Record exclusions by source rule.

Prove `IRSafe → SafeC` and `SafeC → SourceSafe` separately with the load and runtime obligations. Replay every finite IR violation from init through legal transitions to the same failure. Match load, global and initial failures directly. Exclude reductions until justified.

Apply the theorems to a true bit preserved by next and a flip violating that invariant. Reject an altered transition at unchanged state count. An unmatched IR error must stay inconclusive. Step 9 extends IR coverage to mixed requests.

Notes:
Extends #249 after step 4b. Depends on F0020 for safety and #516 for engine reductions. Binary execution remains under #273. No projected admissions. The historical 188 passing and 76 unproved comparisons count validation only. See [F0028 step 5](https://github.com/vrai-lang/vrai/blob/main/docs/F0028-translation-completeness-plan.md#5-transfer-verdicts-through-ir).

Owner, independent reviewer and branch unassigned. Planning base `3cfcc717`.

---

lean: compound constant values still need a general destination rule

A model binding can construct a map or nested set before any action runs. The initial value grammar stops there even when the body induction already handles its children.

Close when tuples, variants, nested sets, maps and comprehensions extend the same completeness theorem. Derive the destination, layout and complete read trace from each checked value. Keep earlier results unchanged. Count the wider cohort against the same identities.

Use a comprehension that shadows a constant and a nested value read by an assumption. Reject a changed capture, a missing read and a wrong atom index. Require the corresponding source evaluation cases before extending the preservation claim.

Notes:
Part of #248. Depends on step 3. Can run alongside steps 4b and 5. Project up to 42 in the same cohorts, replacing the estimate of 26. See [F0028 step 6](https://github.com/vrai-lang/vrai/blob/main/docs/F0028-translation-completeness-plan.md#6-widen-constant-values).

Owner, independent reviewer and branch unassigned. Planning base `3cfcc717`.

---

lean: mixed requests lack one complete translation on the original recording

Separate frames exclude each other's settings. Checking filtered copies can lose an assumption, a captured variable or even a failed fairness clause when there are no properties.

Close when one indexed split reconstructs the input and one assembly retains the base, bindings, assumptions, terminal, step constraints, step properties, temporal goals and fair expansions. Reuse helper and bound-read coverage from step 2 and closed assumptions from step 3. Complete the open body rules and exhaustive disjoint classification with selector agreement for temporal leaves, closures and fair actions. Prove exact stability and leads-to filters. Keep unsupported views explicit.

Remove the inline order restriction between keys. Admit step 1's init and next swap with original positions and within-list order intact. Repeat goals, change a captured binding and swap fairness strengths. Distinguish an empty expansion from a failed clause. Exercise each auxiliary filter and a non-Boolean step predicate. Recount the union by identity once step 6 lands.

Notes:
Part of #248. Depends on step 3 and #440. View support stays with #255. Counting effective settings including empty lists gives 150 of 264 models with overlapping groups. The 6 temporal and 9 mixed candidates come from separate screens. A combined projection needs a recount. See [F0028 step 7](https://github.com/vrai-lang/vrai/blob/main/docs/F0028-translation-completeness-plan.md#7-compose-temporal-and-fairness-requests).

Owner, independent reviewer and branch unassigned. Planning base `3cfcc717`.

---

lean: excluded requests lack a source refusal ledger

A first refusal per model can hide another unsupported request in the same input. Inventory every occurrence before selection and reconcile it with a retained result or a specific source refusal.

Close when CI accounts for the historical temporal diagnostics, including unnamed formula shapes and singleton operators. Distinguish inductive requests, symmetry, refinement, inheritance, stateless models and effects. Give each excluded family a reason, owner and exit test. Track deferred constant initializers by declaration and unsupported source rule. Keep translation, preservation, CLI and IR validation outcomes separate.

Drop a repeated occurrence and require reconciliation to fail. Run the full current corpus separately from the pinned inventory before promoting a new check.

Notes:
Part of #248. Start with step 1. Complements #175 and #176. No projected admissions. Reconcile the 41 unsupported temporal requests across 33 models in the pinned inventory. See [F0028 step 8](https://github.com/vrai-lang/vrai/blob/main/docs/F0028-translation-completeness-plan.md#8-track-remaining-gaps).

Owner, independent reviewer and branch unassigned. Planning base `3cfcc717`.

---

lean: the IR safety comparison leaves fair runs and property outcomes unchecked

Changing only a fairness strength can preserve the safety comparison while changing which runs count. The IR stores temporal properties as JSON.

Extend the independent source observations, typed correspondence and structural IR coverage from steps 4a through 5 to the remaining agreed scope, including compound constants and mixed requests. Prove decoding, load and validation coverage, agreement on enabled and counting steps, fair runs and per-property outcomes, and replay of counterexamples. Keep the runtime adequacy requirement.

Reject an IR-only weak-to-strong change with identical safety fields. Run C4 fairness and vacuity cases, including unsupported views with no properties, no fair extension, a genuine violation and a mix of supported and unsupported goals. Withhold dependent verdicts without the required evidence. Reconcile exclusions with step 8 before closing #249.

Notes:
Extends #249 after steps 5, 6 and 7. Depends on #255 for views and #163 for closure and trigger evidence. No projected admissions. See [F0028 step 9](https://github.com/vrai-lang/vrai/blob/main/docs/F0028-translation-completeness-plan.md#9-extend-preservation-to-fair-runs-and-property-outcomes).

Owner, independent reviewer and branch unassigned. Planning base `3cfcc717`.
