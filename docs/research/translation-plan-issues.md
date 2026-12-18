Drafts for [F0028](../F0028-translation-completeness-plan.md). None filed.
File after the design lands so the main links resolve. Each first line
is a title. Update assignments and base on pickup. Keep the applicable
#248 relationship once Josh decides.

---

lean: checked record models lack a source-only completeness theorem

A translator that refuses everything still satisfies `accept_iff`. Recording can itself reject graphs that pass the plain checker. The #440 split starts after selection.

For each graph the plain checker accepts, prove it is in scope or has a unique witnessed first refusal. Prove the two outcomes disjoint. Derive recording, selection, coverage, typed acceptance and exact retention for named, inline and atom frames. Audit the premises and axioms in CI.

Prove base membership and apply the theorem to both lost-update declarations. Add a fresh layout without new body proofs. Test conflicting spans under both modes, a non-Boolean predicate and a lost duplicate. An always-refusing translator and one consuming extra fuel at the boundary must both break completeness with the same valid source witness.

Notes:
Depends on #440. Closes #248 only if Josh chooses the base scope, otherwise extends it. Supersedes the per-model strategy in #406. Retain #404 and #405 as regression targets. Project 8 atom candidates. The 47 named and 6 plain inline rows are record screens only. See [F0028 step 1](https://github.com/vrai-lang/vrai/blob/main/docs/F0028-translation-completeness-plan.md#1-prove-the-base-scope).

Owner, independent reviewer and branch unassigned. Planning base `3cfcc717`.

---

lean: constant reads through range bounds fall outside whole-model completeness

The constant frame rules out dependencies in recorded type bounds. Walking expression ranges misses the separate route through generated checks and type domains. Simply dropping the exclusion can lose a read in a helper.

Close when the base theorem extends to the reviewed inline values and both range endpoints. Match every binding to its declaration, including unused ones. Derive the ordered reads at fixed source budgets, restoring the defining unit and recording owner and preserving the exclusive adjustment.

Prove that sibling bindings change the initial field and domain. Exercise both Hanoi bounds, an initialized constant through a helper and a shadowing local. Reject stale provenance, cycles and omitted reads. Recount the two constant cohorts separately.

Notes:
Depends on step 1 and #440. Extends #248 or follows its base closure. Independent of #512. Of 119 candidates, project up to 6 of 44 without assumptions. Of the remaining 75, 23 clear request shape and 19 then stop at bounds. See [F0028 step 2](https://github.com/vrai-lang/vrai/blob/main/docs/F0028-translation-completeness-plan.md#2-add-constants-and-range-bounds).

Owner, independent reviewer and branch unassigned. Planning base `3cfcc717`.

---

lean: checked assumptions still require an empty range table

A valid model can use a constant both in a state bound and in a closed Boolean assumption. The existing assumption frame cannot admit that combination. An empty assumption list would change the global check.

Close when the same recording yields the base result plus one aligned declaration, read sequence and typed term per assumption occurrence. Derive block coverage from the shared induction. Recover the earlier result when assumptions are absent.

Exercise absent, empty, singleton and repeated requests. Translate true, false and faulting blocks with different sibling bindings. Reject a dropped or swapped occurrence even when the terms coincide. Pin the ordered keys and first refusals in the hosted census.

Notes:
Depends on step 2. Extends #248 or follows its base closure. Supplies the scope for step 4b of #249. Project up to 11 with constants and 1 with atoms alone, up to 26 including prior cohorts. See [F0028 step 3](https://github.com/vrai-lang/vrai/blob/main/docs/F0028-translation-completeness-plan.md#3-retain-closed-assumptions).

Owner, independent reviewer and branch unassigned. Planning base `3cfcc717`.

---

lean: observable source behavior lacks an independent specification

A source semantics that reads translated terms can reproduce the translator's mistakes. Define observations from original declarations, with no checker tables, translation or target evaluation.

Close when the executable source specification covers ordered assumptions, checked arithmetic, initial and successor candidates with errors, constraints, invariants and deadlock. Run C4 against that specification alone. Distinguish disabled, enabled and faulting guards alongside a successful branch. A disabled matching arm must block the wildcard and a different constructor must reach it.

Reverse false and faulting assumptions and check the first failure. Require overflow for the negated minimum in #524 and a block returning it. Keep the graph-only positive literal separate.

Notes:
Extends #249 immediately, independent of #440 and #248. No projected admissions. See the [C4 cases](https://github.com/vrai-lang/vrai/issues/249#issuecomment-7660617212). See [F0028 step 4a](https://github.com/vrai-lang/vrai/blob/main/docs/F0028-translation-completeness-plan.md#4a-specify-source-observations-now).

Owner, independent reviewer and branch unassigned. Planning base `3cfcc717`.

---

lean: typed translation lacks a general source correspondence proof

A well-typed change from `<` to `<=` can add a transition. A successor relation alone can also lose an error when another branch succeeds.

Close this milestone when the step 4a observations agree in both directions with typed evaluation over the step 3 scope. Relate source values to typed layouts. Keep a state-only entry and bind helper arguments at calls. Require the changed guard to disagree at equality and run the source controls against both sides in CI.

Keep #249 open for IR transfer and extend correspondence to compound values after step 6 and fair runs and property outcomes after step 7. Check each new observation against the same independent source specification.

Notes:
Extends #249. Depends on steps 3 and 4a and resolution of #524 for the affected inputs. Closure and trigger evidence stay with #163. No projected admissions. See [F0028 step 4b](https://github.com/vrai-lang/vrai/blob/main/docs/F0028-translation-completeness-plan.md#4b-prove-source-correspondence).

Owner, independent reviewer and branch unassigned. Planning base `3cfcc717`.

---

lean: validated IR safety leaves source counterexamples unproved

F0020 needs both a successful comparison and IR safety. Failure of either premise supplies no source violation. A reported trace needs a separate proof.

Close when validated IR safety transfers through the typed model to source safety and each supported trace replays from an admitted source initial state to the same failing obligation. Match global and initialization failures directly. State the supported IR fragment, error direction and reduction premises. Prove coverage on the claimed scope and report every refused lift or comparison outside it.

Check a genuine violation, an altered transition, a wrong guard with unchanged state count and an unmatched IR error. Require the last case to stay inconclusive. Keep the historical lift diagnostics separate from current CI results.

Notes:
Extends #249 after step 4b. Depends on F0020 for safety and #516 for engine reductions. Binary execution remains under #273. No projected admissions. The historical 188 passing and 76 unproved comparisons count validation only. See [F0028 step 5](https://github.com/vrai-lang/vrai/blob/main/docs/F0028-translation-completeness-plan.md#5-transfer-verdicts-through-ir).

Owner, independent reviewer and branch unassigned. Planning base `3cfcc717`.

---

lean: compound constant values still need a general destination rule

A model binding can construct a map or nested set before any action runs. The initial value grammar stops there even when the body induction already handles its children.

Close when tuples, variants, nested sets, maps and comprehensions extend the same completeness theorem. Derive the destination, layout and complete read trace from each checked value. Keep earlier results unchanged. Count the wider cohort against the same identities.

Use a comprehension that shadows a constant and a nested value read by an assumption. Reject a changed capture, a missing read and a wrong atom index. Require the corresponding source evaluation cases before extending the preservation claim.

Notes:
Depends on step 3. Extends #248 or follows its base closure. Can run alongside steps 4b and 5. Project up to 42 in the same cohorts, replacing the estimate of 26. See [F0028 step 6](https://github.com/vrai-lang/vrai/blob/main/docs/F0028-translation-completeness-plan.md#6-widen-constant-values).

Owner, independent reviewer and branch unassigned. Planning base `3cfcc717`.

---

lean: mixed requests lack one complete translation on the original recording

Separate frames exclude each other's settings. Checking filtered copies can lose an assumption, a captured variable or even a failed fairness clause when there are no properties.

Close when one indexed split reconstructs the input and one assembly retains the base, bindings, assumptions, terminal, step constraints, step properties, temporal goals and fair expansions. Prove the open body instances, exhaustive classification for added roots and exact stability and leads-to filters. Keep unsupported views explicit.

Permute setting groups, repeat goals, change a captured binding and swap fairness strengths. Distinguish an empty expansion from a failed clause. Exercise each auxiliary filter and a non-Boolean step predicate. Recount the union by identity once step 6 lands.

Notes:
Depends on step 3 and #440. Extends #248 or follows its base closure. View support stays with #255. The 6 temporal and 9 mixed candidates come from separate screens. A combined projection needs a recount. See [F0028 step 7](https://github.com/vrai-lang/vrai/blob/main/docs/F0028-translation-completeness-plan.md#7-compose-temporal-and-fairness-requests).

Owner, independent reviewer and branch unassigned. Planning base `3cfcc717`.

---

lean: excluded requests lack a source refusal ledger

A first refusal per model can hide another unsupported request in the same input. Inventory every occurrence before selection and reconcile it with a retained result or a specific source refusal.

Close when CI accounts for the historical temporal diagnostics, including unnamed formula shapes and singleton operators. Distinguish inductive requests, symmetry, refinement, inheritance, stateless models and effects. Give each excluded family a reason, owner and exit test. Keep translation, CLI and IR validation outcomes separate.

Drop a repeated occurrence and require reconciliation to fail. Run the full current corpus separately from the pinned inventory before promoting a new check.

Notes:
Start with step 1. Extends #248 or tracks gaps after its base closure. Complements #175 and #176. No projected admissions. Reconcile the 41 unsupported temporal requests across 33 models in the pinned inventory. See [F0028 step 8](https://github.com/vrai-lang/vrai/blob/main/docs/F0028-translation-completeness-plan.md#8-track-remaining-gaps).

Owner, independent reviewer and branch unassigned. Planning base `3cfcc717`.
