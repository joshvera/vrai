# F0029 M0. What the replacement checker must supply

Use the linked parked snapshots as references. **Retain** the result or
contract. **Generalize** its proof over checked children. **Extract** a
decision or invariant into the producer. **Retire** only the historical
reconstruction, after identifying and removing its last reader. A table
read during compatibility still needs its old agreement proof. These
are dispositions by family, not assertions that the old terms typecheck
unchanged in B.

| Reference and last proof head | Retain | Generalize | Extract | Retire when unused |
|---|---|---|---|---|
| [whole-bodies](https://github.com/vrai-lang/vrai/blob/af584076f/docs/research/whole-bodies.md) · `6c17a694b` | Four `Records.Sound` obligations and named layout failures | `BodyLayout.selectedCases` and `families` over checked roots, deriving signatures, generated checks and endpoint bounds | Selected owner, unit, specialization, ordered requests, actual child vs discarded probe | `BodyEndpointDispatchWrite.declarationFirstWrite` and first-write search. Keep `BodyReached.checkedReached` in the frozen reference. |
| [induct-expr](https://github.com/vrai-lang/vrai/blob/e2c395894/docs/research/induct-expr.md) · `b99137748` | Row budget and suffix order of `BodyExpr.IfRows.translate` | Its row, terminal and assembly proofs over a single provider for callable and constant contexts | Chosen seed, skipped prefix, guard and leaf order, stripped wrappers, join type, per-site conversion or absence, resolved call target | `VisitPath.joinReads` vacancy and cache survival once `wantAtRec` and type lookups disappear |
| [induct-stmt](https://github.com/vrai-lang/vrai/blob/e8ece2df3/docs/research/induct-stmt.md) · `3444d35ea` | `letEnv` extension and `LocalBindings` lookup invariant | `BodyStmt.valueInduction`, `actionInduction` and `BodyStmtFamily.statementCases` over checked RHS, draw, invoke and fork children | Before and after scopes, operand order, selected keys and empty tail, action mode | `stamped`, `stampRead` and `closeWrites` for conditional RHS table reads |
| [induct-quant](https://github.com/vrai-lang/vrai/blob/4d5a8f26c/docs/research/induct-quant.md) · `affb52a04` | `quoteList`, `Literal.set`, `Column.length` and ordered distinct values | `Values.record`, `Values.domain` and `Quotable.inputs` over resolved declarations in field order | Each domain before its binder, type vs value domain, endpoint calculation, temporary probe scope | `BinderPath.Path.atDomain` prefix reconstruction and `PartSlice` history |
| [induct-records](https://github.com/vrai-lang/vrai/blob/f4d45856f/docs/research/induct-records.md) · `2fa906187` | `tuplePrefixBudget` charges and testing vs binding distinction | `tuplePrefixFrame` with ordered layouts, previous bindings and remaining fuel | Pattern role, constructor identity and payload, alternative exports, first matching arm | `PatternPath.tupleReplay` and `Visit.shortRole` sibling intervals for final role lookups |

**External contracts.** Keep [the signed C1/C4 register and review
gate](../F0029-evidence-producing-elaboration.md#review-and-compatibility-register)
and [all F0028 gates](../F0029-evidence-producing-elaboration.md#obligations-that-cannot-move-into-hypotheses).
Under #248 start with plain checking. Classify independently, preserve
the first indexed refusal, handle discipline and diagnostics, or prove
recording, translation, acceptance, typing and retention with no omissions.
#440 supplies layout, closed init, unary next and each Boolean predicate.
Keep duplicate occurrences, substitutions, conflicting sites, order,
deadlock and exact limits. Under #249 relate independent source loading,
faults, observations and transitions both ways. F0020 still requires
validation and replay. Preserve Rust behavior and opt-in certification.

**Unfinished dependencies.** `families` still takes `Remaining`, expressions
and remainder. Ten expression cases remain open, including method identity
and binders. Statement child providers, computed domains, nested record
and variant quotation, constructor payload agreement and sibling premises
are outstanding. Derive them as their constructs land. No parked sketch
or assumed callback is proof of production.

## Discriminating regressions to carry forward

1. Start M1 with real Surface literals, local paths, nested lets and
   conditionals. Shadow a name at another type, read the old binding
   in the RHS and after the block, reuse spans and corrupt the dead arm.
   Check both sides of the depth bound. Require raw correspondence and
   lookup agreement without caller-supplied matches.
2. For rows, reject a negative literal expected at Nat. Recover a later
   sequence seed, mix inferred and expected leaves, and mutate the root
   type, an absent fallback conversion and a specialized write. Change
   a method owner or leak a failed probe. Use both M2 callers.
3. At `B = 2^63`, [validate the exclusive upper bound before folding](../../formal/Pipeline/Pipeline/Surface/Tr/Cx.lean#L278-L284).
   Both `(B-1000)..<B` and `(B-1)..<B` overflow. Fallback must retain the
   failing initializer. In the [parked map-draw controls](https://github.com/vrai-lang/vrai/blob/af584076f/formal/Pipeline/scripts/WholeBodyLimitsTest.lean#L105-L136),
   `(B-1001)..<(B-1)` gives 1,000 keys then exhausts fuel, including the
   empty-tail charge. `(B-2)..<(B-1)` gives one key and succeeds.
4. Enumerate an optional set of Boolean and atom pairs with zero and
   three labels (2 and 65 values). Shadow the binder. Check the empty
   record at one and two steps. Reject a duplicate quotation.
5. Distinguish a wildcard let binding from a testing wildcard. Read a
   nested tuple component after an earlier binding, change a constructor
   payload and leak one alternative's local to the next.
6. Change a handle, alias a site incompatibly, swap init and next, omit
   a duplicate predicate or always refuse. Require both `lost_update`
   outcomes and reject a rewired edge even with equal state counts.

M0 inspected five pinned families, with four dispositions each and six
regression groups. These are test obligations, not fresh runs or a
declaration-by-declaration removal audit. No proofs, admissions, runtime
paths or corpus results changed. No compilation or memory measurement.
