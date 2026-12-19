# From checked bodies to typed translations ([#440](https://github.com/vrai-lang/vrai/issues/440#issuecomment-7782350144))

A new record shape, helper or combination of expressions should need no new
model proof. Derive all four [Records.Sound](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/Model.lean#L33)
obligations from successful recording checks, up to a closed list of limits.
The eight atom models below are tests of the theorem.

## Statement for review

[F0019 S4e](../F0019-surface-semantics.md#s4e-check-accepts--elab-is-well-typed-in-progress-dec-11)
chose a universal typing result. Its final [accept_iff](../../formal/Pipeline/Pipeline/Surface/Tr/Accept.lean#L35)
includes translation in acceptance. Here the starting fact is strictly earlier,
`Check.checkModel g m true = .ok st`. A model can pass that check and exceed
translation fuel. [Sound](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/Model.lean#L33)
requires success, so we need **both** of these theorems (proposed signatures).

```lean
theorem checkedCases (hc : Check.checkModel g m true = .ok st)
    (h : RequestFrame g m st roots)
    (selected : BodyLimits.roots st = .ok roots) :
    (∃ p, InputFor roots st p ∧ Covered checkedBodies p) ∨
    (∃ l, BodyLimit st roots l)

theorem checkedSound : Sound checkedBodies
```

`RequestFrame` comes from the model selection proof. It fixes the source state
declaration, initializer, successor and every ordered predicate occurrence
by checked identity. It says nothing about their internal syntax, layout
success or fuel. `InputFor` copies exactly those roots and the recording
state, deriving `p.S` from the checked field types. This split starts before
there is a typed input, so a recursive layout must get a diagnostic too.

[RequestRoots](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodySites.lean)
retains each predicate occurrence with a proof of `BooleanAt`, namely
`st.callables.get? r.key = some (.fn [state] .bool)`. Require this in the
frame for **both** constraints and invariants. The
[ordinary check](../../formal/Surface/Surface/Check/Model.lean#L1191)
checks only their parameters. The selection equation ties the list to
the actual entries, including duplicates. The existing `Records.Valid` stays
unchanged.

**Selection precedes the theorem.** The `selected` premise now entails
`BodyLimits.SpanInjective st` and `BodyLimits.Declaration.Distinct st` by
[`roots_spanInjective` and `roots_distinctDeclarations`](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodySites.lean).
`roots_coherence` additionally gives [fresh resolution](whole-cache-coherence.md)
for every semantic lookup. A failed comparison prevents selection with
`SiteConflict`. No proof of translation is needed for the comparison.
Before looking up a root, `roots` checks all source occurrences in the
checker's units. A repeated key fails selection with `SiteConflict` even
when the two observations agree or one writes nothing. A walk that exceeds
`Surface.checkDepth` fails with `OccurrenceDepth`. Neither can yield
`selected`. A missing callable, a non-Boolean predicate or conflicting
writes at a request path also prevent selection. `scan` forwards these
failures. Only after selection do the alternatives in `checkedCases`
apply, including conflicts between writes at one reached body occurrence.

The shared [`Reached` judgment](whole-cache-coherence.md#shared-reachability-judgment)
indexes the families by visits in one completed checker run.
`checkedReached` needs only `hc`. Linking visits to requests also needs
selection and the declaration correspondence. The [family proofs](whole-cache-coherence.md#family-signatures)
must tie the target scope, result layout and continuation to the same visit.

Define the grammar fields as the corresponding checked roots within the
limits. Each carries its checker provenance, signature and context. Layout
uses the state declaration. Init is a closed action returning that state.
Next consumes that state. Each requested test consumes it and returns Bool.
Include the shared type facts in each judgment since `Sound` invokes the four
projections separately. A predicate judgment is indexed by its actual reference.
Derive the judgments from the checker. Never require a hand-built expression
tree, a target term, `tr*` success, `accept`, or a translation error as evidence.

Define `BodyLimit` by independent rules on reachable checked sites. The
experimental scan reports the first problem it encounters. Prove
under `hc`, `h` and `selected` that the branches are disjoint and that the scan returns
an error exactly when a limit holds. In particular, any failed `First`,
`Later` or test obligation on selected checked input implies a named limit
by contraposition. The error carries the tag, unit, function key, span and
offending construct or budget.
A checker rejection keeps its checker diagnostic. The rules apply
uniformly across files, models, field names, spans and atom counts.

For [FromAtoms](https://github.com/vrai-lang/vrai/blob/a3fdc165/formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/AtomFrame.lean),
compose the success branch with `atomsComplete checkedSound`. This gives
`Front.run`, `trFull`, `accept`, the checked state type, `Model.Typed`,
`Retains` and `AtomDomains`. Use the same grammar with the other frames.
The existing [Valid](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/Requests.lean#L61)
selection and plain-context restrictions remain visible at assembly.
In particular, empty coercion tables in `Plain` cannot justify skipping the
general coercion cases in the body proof.

## From reached visits to the model translators

[BodyDispatch](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyDispatch.lean)
uses `checkedReached` at a selected key. Coverage locates a visit and
the committed projection identifies the start state for replay. Those
positions can differ. Declaration preservation supplies the home, item,
signature and arity. The parameter count rules out truncated zips before
`checkedRoot` installs the initial scope. Stability of the resolved input
licenses the state-only replay. Init starts closed, next and each Boolean
request take either a receiver or one named state parameter.

[BodyCases](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyCases.lean)
applies both statement inductions. The action suffix starts with 999 units
and a top continuation at the state layout. A predicate starts with 998
after the Boolean wrapper. Both reach their production entry points at
1000. [BodyLimits.scanRoom](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyLimits.lean)
derives the strict statement-count bound for each selected root. Every
statement spends at least one unit, and the scan must still enter the tail.
`Children` groups three value cases and six action cases for the
families. These cases range over reached suffixes, including
their checker equations and local environments.

[BodySound.checkedSoundOf](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodySound.lean)
proves `Sound (checkedBodies layout)` given recording at entry, a proved
layout rule and the child proofs. The grammar itself reads only the source frame,
the checked state, selection and scan. `InputFor` matches the entire list of
predicate occurrences by position, including each path span. The
`experimental-whole-batch` recipe translates a constraint and an invariant
that share one dispatch. It checks rejection of a moved or dropped occurrence
and audits the proofs.

`translationOrProblem` applies `Layout.sound` and `Records.complete` for
the existing mixed and counter layouts. It starts at a valid, selected
`Input` with the matching action signatures. It concludes either typed
translation with retained requests or an actual scanner diagnostic.

The [checker proofs](checker-lemmas.md) discharge callable coverage,
declaration preservation and resolved-input stability directly.
[BodySound.familySound](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyFamilySound.lean)
builds `Children` using the [expression induction](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyExprCases.lean).
Each predicate tail, ordinary action return, `require` condition and
`require let` scrutinee starts at a reached suffix. An action return uses
the state after the negative action probe. For expressions other than
calls and methods, `plainProbe` proves the state is unchanged. A successful
action dispatch still needs a separate step proof.

`Cases.translate` recurses on intrinsic checker depth. Its direct cases
include scalar literals, lexical and receiver reads, Boolean operators,
arithmetic chains, tuples, indexing, intervals and stored field reads.
For explicit struct fields, `orderedFields` derives declaration order and
inherited reads from the layout and the individual child results. A
computed spread checks those children under the temporary base binding.
The pattern proof handles wildcards and Boolean, integer and bitvector
literals at the corresponding layouts.

[BodySound.checkedModes](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtFamily.lean)
discharges `Modes`. The ordinary recording checker starts with `record = true`
and `staticOnly = false`. [Pass.modesAt](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/CheckerSetup.lean)
preserves both flags through declaration checking, ordinary visits, both
pending queues and parameter installation. `BodyStmt.headEffect` preserves
them across each successful statement, including all three checks of a
value binding. The gate tests a character literal after an annotated let.
Only the static checker accepts it. The integer control passes selection
and scanning under the ordinary checker.

[BodyLayout.casesOfScan](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyLayoutSound.lean)
recovers the state type from the selected recording on a successful scan.
It replaces only the target type in the input. The error branch retains
the exact scanner diagnostic and derives `StateCases` for it.
The [layout induction](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyLayoutBuild.lean)
follows the scanned fields, map keys and values, and variant payloads.
Its generated-check depth is a parameter until the production call at 400.
It preserves the state variable through nested binders and retains the
positions of constructors without payload checks.

[BodyLayout.construct](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyLayoutRange.lean)
derives `stateOf` and `typeOkOf`. For a range, recover each bound in its
recording unit, specialization and annotation scope. The proof handles
integer literals recorded as Int without coercion. Other endpoints still
need an expression proof at the scanned occurrence in each enclosing
target environment. `BodyLayout.families` uses this construction and
`checkedModes` to supply the first two arguments of `familySound`.
The [layout audit](../../formal/Pipeline/scripts/WholeBodyLayoutTest.lean)
specializes the result to literal endpoints. The executable test checks
both keys of a nested map and the exclusive upper bound of a variant
payload, including a one-unit change in the generated-check budget.

The result remains conditional. `Expressions` still needs lookup and fuel
facts, frame stability, call probes, coercions, field children and the
cases listed in `Pending`.
`Remainder` needs the let rules, pattern bindings and remaining step forms.
These are hypotheses of the composition theorem. The source grammar and
the scan do not ask for child translations.

[BodyLayout.selectedCases](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyLayoutSound.lean)
classifies every scan after a recording check, root selection and signature
checks for the two actions. Success recovers the selected state layout.
Failure keeps the exact diagnostic and a source witness for its tag,
owner, unit and span. This proof needs no effect restriction or record
frame. Given the record frame and input correspondence, `requestNamedCases`
also constructs the covered input. `requestCoverage` proves that such an
input exists exactly when the selected request has no `RequestLimit` witness.

These are internal results. The proposed public `checkedCases` statement
still needs dependency review under [#491](https://github.com/vrai-lang/vrai/pull/491).
Even the smaller `selectedCases` statement uses `BodyLimits.roots`,
`BodyLimits.scan` and `BodyLayout.Named`. The last definition retains
the source witness independently of the reported tag.

[BodyLayout.scanFailure](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyLayoutFailure.lean)
separates a failed state layout, a generated-check failure and a later
body error. For generated checks, `Path.failure` recovers a source path
to zero remaining depth, an absent bound key, or a failed visit to a
recorded endpoint. The visitor can itself return an error. To infer a
zero-depth path from the tag alone, `BoundFailure.depthPath` requires
the endpoint case to rule out that tag. The audit checks that an absent
lower bound with one unit left reports a missing record.

[BodyLayout.classify](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyLayoutDiagnosis.lean)
recovers the unit, specialization and span for a state limit. Its witness
uses only the source recording. A cycle requires a nominal ancestor, so
siblings may share a type. The diagnostic walk can succeed even when
layout fails because layout spends fuel on each list cell and on the
empty tail. In that case [exhaustedOfWalk](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyLayoutDepth.lean)
recovers a path to zero fuel. Conversely, `Exhausted.missing` proves
that any such path forces layout failure. The witnesses take layout depth,
generated-check depth and supported widths as parameters. The scanner
uses its existing production values.

`Outstanding` separates four cases before we use the recording proof.
[BodyLayout.checkedFailure](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyLayoutRecorded.lean)
rules out both a missing declaration and a missing range key. The
[checker induction](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/CheckerIndices.lean)
tracks the allocated row count and the earlier endpoint recordings
that survive in the current state. A nominal ID must be below the count.
A range carries a successful `tyAt` run whose post-state still has its
endpoint payloads and scopes preserved. These facts travel with the type
through aliases, generic substitutions, callable signatures and fields.
The final table includes fields filled after reserving a recursive row.

After a successful layout and generated check, `RootFailure` distinguishes
the initializer, successor and first failing predicate. For a predicate,
`FirstFailure.position` gives its list index and the successful scans of
every earlier occurrence. The executable control repeats a successful
predicate, swaps two failing predicates, then repairs one and finally both.

[BodyLayout.endpointWrite](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyLayoutBounds.lean)
recovers the check in a fresh constant body and its write. Rendering
the name preserves the checker state. Every successful write retains
earlier payloads, even for equal keys.

[BodyLayout.intervalPresent](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyLayoutRetention.lean)
proves that both keys exist when `tyAt` returns a checked interval.
The checker induction preserves every prior endpoint and its saved
scope through arbitrary expressions, including the upper endpoint.
`definitionFrame` recovers the definition pass from a successful model
check and transports its recordings to the final state. `visitFrame`
does the same from any completed visit. The executable control checks
a range annotation inside the upper expression, then reuses its keys
in another unit with a different substitution and receiver type.

A range in a callable signature can refer to an earlier header.
`intervalCalls` preserves the callable table entries from either
endpoint through the end of that range check. `headerCalls` uses
the registration order and the separation of ordinary and specialized
keys to carry those entries from a header suffix through both drains.
`Pass.firstBoundCall` recovers the first write from the successful
checker run and the distinct callable keys established by selection.
When two intervals share a key, `NewBounds.trans` keeps the earlier
writer and carries its saved scope, resolutions and signatures through
the later interval. `endpointCallSnapshot` and `ChildPath.endpointCalls`
expose these facts at the same expression exit for a failing scan.
The layout test checks that `lo()..=4` fails if `lo` is declared later
and that a specialized use of `lo()..=5` retains the first call site,
owner, resolution and signature.

For an action probe inside a computed bound, `ActionPredicate.probeRead`
connects the signature read before argument checking to the resolution
written afterward. Both survive the target visit of `steps_to` and
the predicate's own conversion. `guardSignature` recovers the committed
action declaration for an `enabled` or `steps_to` first guard from
checking, selection and the stored endpoint. `EndpointValue.predicatePath`
rules out value fallback and follows the inputs or the action body.
`EndpointRun.valueThrough` carries callable reads and type slots
from the same visit through nested predicates. Only a new bound
starts a separate visit.

For a generic method, `Index.monoHeader` isolates the state after
parameter and return type checks. Either can install the first bound.
`Index.monoWriteFrame` uses the absence check in `stampImplAt` and
the duplicate-free registration log to preserve reads from that
state across the insertion.

For ordinary headers, `Pass.declareWalk` retains the owner's type,
parameter and result visits and the field lookup for actions.
`Index.ordinaryHeaders` finds the first header that introduced a bound
and recovers the indexed state just before its signature was installed.
Distinct declarations exclude a specialization at the same key during
those visits. The callable reads survive the insertion and later units.
The layout test shares a lower bound between an action parameter and
a function result in both registration orders and checks the retained
occurrence and signature after a second unit.

`Index.WriteAt` now keeps the callable history alongside the type and
resolution histories. `firstExit` extracts all three for the same
expression exit, including at the cut before signature insertion.
`Index.HeaderLog` fixes ordinary keys using the declaration environment
from the recording's type pass. This lets the proof carry the separation
check backwards even to visits before all type names were available.
`endpointSnapshot` discharges it from the recorded run and root selection.

`EndpointRun.selectedValue` uses that exit for nested probes without
a separate callable preservation premise. A type domain inside a binder
can select another first writer. `EndpointValue.selectedBinderPath`
recovers its own scope while retaining the same final callable table.

For computed bounds, `EndpointRegion.nameRead` follows the resolution
written by the checker through the remaining visits. The callable history
excludes a missing signature for named and specialized functions, methods
and derived fields. `Index.GetterIndex` links each installed getter row to
the signature read at registration. `Index.ExitTrail` carries every
published constructor pair from the first endpoint exit to the completed
table. `Pass.Ready.published` covers earlier resolutions even if a later
declaration makes the name ambiguous.

Generic variants and Result can have no global constructor entry.
`EndpointRegion.localRow` follows the allocated row to the original
endpoint exit. `Pass.definitionFills` traces each ordinary declaration
write to a reservation that has no readable constructors. Lazy generic
instantiation fills its own freshly reserved slot. `Index.VariantRows`
therefore preserves every populated variant through both kinds of write.
`EndpointRegion.callGap` excludes a missing row for these local indices,
published constructors and options.

`EndpointRegion.namedGap` reduces an unwritten named call to the exact
visit of an inferred option. A rational call fails its type check in the
scanner first. For a range annotation on a value or action let,
`NamedDispatch.annotationBounds` carries an unwritten resolution through
both ends, the right-hand side and the remaining statements.
`ClearEndpoint.noMember` rules out missing method and field records at
the owner of that visit. `boundOrigin` checks the key after the expression
returns, so it also detects a nested write. For a fresh key,
`ClearEndpoint.absent` and `ClearEndpoint.memberAtWriter` use the saved
owner even when another specialization reads the bound. For a reused
key, `PriorEndpoint` preserves the earlier payload and scope. This
includes the upper endpoint when the two keys agree.

For bounds already stored at the declaration cut,
`NamedDispatch.declarationWriter` recovers the first check and excludes
specialized resolution entries at its entry and exit.
`NamedDispatch.declarationRead` reduces a later reader's lookup to the
ordinary table in the writer's unit. For a range annotation in a let
inside a constant assignment, `NamedDispatch.assignmentBounds` carries
unwritten names through both endpoints, the rest of the assignment and
subsequent visits.

For parameter and return types, `HeaderName.ofEndpoint` locates the
resolution occurrence in the checked signature. The file's occurrence
count separates it from sibling types, other callables, every body and
constant assignments. `HeaderName.Source.read` reduces the lookup at
any bound key to the ordinary table in the header's unit.
`HeaderName.Source.gap` identifies the ordinary function or constructor
entry a failure would require. `HeaderName.Segment.register` follows
receiver, parameter and result checks through ordinary registration.
`HeaderName.Source.preserve` carries an uncontested name through later
checks and distinguishes an inherited entry from the first type visit
that supplied it.

[`HeaderName.Nested.visit`](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyEndpointNested.lean)
recovers the checker interval for a nested argument of a tuple, builtin
or generic application. It transports an unwritten occurrence through
the earlier and later siblings and the final instantiation, including
a cache hit. `Nested.letBounds` and `Nested.assignmentBounds` apply this
to both endpoints inside callable bodies and constant assignments.
For parameters and results, `Nested.header` identifies the enclosing
signature. [`HeaderName.checked`](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyEndpointOnce.lean)
splits ordinary registration around the only signature that can use
that occurrence. Two distinct headers cannot share its resolution span,
and the same header cannot pass the fresh-key check twice, even across
lazy specializations.

[`HeaderName.Owner`](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyEndpointReuse.lean)
uses the checker's direct registration test to separate the header
from generic structs, both lazy impl registries, aliases, constant
types, model settings and imported givens. Even a derived method's
own struct fields are separate. The layout test instantiates a generic
struct through an alias and looks up its method twice. Giving that
method's return bound the derived method's name span silently fills
the ordinary slot on the first lookup. The cache retains the entry,
and the occurrence check rejects the overlap. Transport through the
intermediate checker states remains open.

[`HeaderName.registrationCases`](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyEndpointCut.lean)
classifies a retained bound before, during or after ordinary registration.
In the middle case the first writer, the installing slot and the
surrounding checks belong to the same run. A signature can force an
imported alias, so the slot's unit need not be the endpoint's unit.
The control reads an alias twice from the importing unit and checks
that a later direct spelling in the defining unit keeps the first
occurrence.

The declaration trace separates the three passes that can evaluate a
bound. Type definitions start with empty name and bound tables.
Callable registration can populate them, and constant definitions see
the same tables that registration left. The control follows a written
return call and an unwritten parameter builtin through these cuts.

A missing record local to field or method dispatch requires a function
name with no final signature. The proof locates the first interval with
that name separately from the first writer of the bound. The control
removes a signature while retaining the definition, then substitutes
an invalid constructor index that neither form should dereference.

During type definition, ordinary registration and constant checking,
each ordinary function resolution has a function or action signature.
The induction remembers the lookup across argument checks that can
install additional methods. A formula can only take a fresh key.
Consequently an uncontested member name whose final signature is
missing must have had an empty slot at the end of declarations.
The control checks a forward call in a field bound, an attempted
formula replacement and a constant calling an earlier function in
both source orders.

Ordinary visits and both queue drains preserve function signatures.
The late drain can inherit a formula name without a signature. The
proof requires such a name to occupy the same slot at entry, even
when a queued method checks a nested declaration in ordinary mode.
An uncontested member name with a missing signature must therefore
appear during model lowering.
The control checks a direct function and two specializations around
a formula lookup, then removes the callee to test both drains.

For an endpoint in an ordinary header, `Lookup.atModel` separates the
watched name from model entries, installed spec settings and registered
formula bodies. Even a formula in the same declaration has a separate
body occurrence. `Lookup.Guard` keeps a signature at the watched slot
when model settings resolve direct or generic callables, including
behavior and action lists. The control resolves fairness in an imported
spec at the same offsets as a header call, then moves it into the same
unit and checks both the resolution clash and the rejected occurrence.

The same model traversal now protects either an unwritten expression
site or the signature at a header site. It switches to the formula's
unit on each recursive call. For weak and strong fairness the positional
action argument supplies the recorded path, even when the call also
has a changes clause. `Lookup.headerSignature` composes this result
with the late drain. In particular `Lookup.noField` and `Lookup.noMethod`
exclude missing signature records at these header occurrences without
a premise about the entry in the final resolution table.

The two-file control checks a temporal property that calls a fairness
formula and a spec that checks fairness directly. The nested action and
the entry file's endpoint occupy the same offsets in different units.
Both names survive lowering and root selection. Changing the nested
action to a missing name fails at the action path in the imported file.

[Lookup.siteSignature](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyEndpointModel.lean)
also applies to non-header declarations. The
[separation proofs](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyEndpointSites.lean)
use the resolution occurrence in a constant type, type declaration,
struct field, imported type argument, impl argument or assigned value.
They separate fields from derived methods in the same struct and model
assignments from settings in the same model. The controls check the
first writer in a constant type and in an annotation inside a model
assignment, then reject aliases in both kinds of shared item.

[ChildPath.memberBound](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyEndpointMember.lean)
follows the original endpoint writer into a field or method. If the
path stops at the member, the checker left the name unwritten and
the site cannot be separate from model lowering. For a member on
either side of a range in a struct field or callable header, the
occurrence count rules this out through tuple and type arguments.
The remaining path starts at a checked operand or a callee block and
has strictly smaller depth. The nested field controls distinguish
an untyped receiver at intrinsic dispatch from a conflicting record
at an element of the receiver.

[ChildPath.callBound](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyEndpointNamed.lean)
follows a call at the bound writer to a checked argument or callee
body at smaller depth. The checker expects Int at the writer, which
excludes both inferred options and implicit Rational results. A
nested call can have a different expectation. For such a call,
`EndpointValue.nestedCall` keeps the checker interval for an unwritten
name and the lookup that failed. The control puts conflicts on both
the argument and the callee body and checks that the argument wins.

[ChildPath.boundOperandNames](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyEndpointOperand.lean)
carries an unwritten callee name through operand and collection
checks to the original bound writer. It follows the checker's operand
order, including membership shortcuts. At a different enclosing form
it preserves the remaining path and a way to lift the name from there.
The control projects the integer from a tuple containing an inferred
`Some` and a resolved call in both orders. Injecting a stale function
resolution fails at the `Some` path in each order.

[ChildPath.boundBranchNames](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyEndpointBranch.lean)
extends that lift through conditionals and scoped value blocks. It
identifies the same guard, initializer or tail in each successful
checker visit even when inference reorders the branches. A nested
conditional exercises a guard, a branch let, a scoped block and the
tail of an empty final block. Each injected resolution fails at its
own callee span while the sibling calls retain their targets.

[ChildPath.boundMatchNames](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyEndpointMatchNames.lean)
extends the same argument to match scrutinees and arm bodies. It tracks
each arm by source membership through the checker's inference order and
pattern scope. Two controls infer the result from different arms. Both
check that resolved calls retain their targets and that a stale entry
at each inferred `Some` fails at its own span.

[ChildPath.boundRecordNames](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyEndpointRecordNames.lean)
follows explicit fields and the final spread through the same descent.
A shorthand writes its own resolution between these visits. The
projected-record control puts an inferred `Some` in the first field
and another in the spread. It checks each stale name separately, then
both together to verify that the first field fails before the spread.

[ChildPath.boundReceiverNames](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyEndpointReceiverNames.lean)
lifts a name through field receivers, method receivers and actual
arguments, including both endpoints visited by range length. Entering
a getter or method body instead yields a strictly smaller path under
that callable's own recording context. The controls check a projected
field inside a sequence, a push followed by length, and range length.
A stale entry in the body of `Cell::extra` is attributed to that
declaration under both field and method syntax.

`AfterReceivers` identifies the seven forms passed to the final part
of this lift. A plain or generic path can enter a constant initializer.
A call can visit arguments, an action probe or a callee. Set, sequence
and map comprehensions and quantifiers can enter binder domains,
including a different stored range. The proof retains the exact
remaining edge in each case.

[NameSource.call](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyEndpointCallNames.lean)
uses the original checker visit and the effects up to the enclosing
exit. A specialized argument can follow a type instantiation. An
action probe has no value slot of its own, so the proof lifts its
receiver and arguments directly into the enclosing predicate. For
`steps_to` it also lifts the target and carries the action signature
past the target's writes. The controls inject stale resolutions in a
nested argument and a target field, both separately and together.

[ChildPath.boundNames](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyEndpointNameDescent.lean)
covers all expression forms for a nested ordinary call in the same
endpoint context. Either the original checker visit left the name
unwritten and the scanner read a resolution, or the path entered a
callee, a constant initializer or another stored bound. Each transition
retains the path to the failure at strictly smaller depth. Ruling out
an inherited resolution at the original writer and following the new
writer are separate obligations.

The controls cover comprehension domains, projections and filters,
quantifier statements and tails, and a constant beside a generic
constructor. A typed quantifier also stores its own lower bound.
Changing the resolution of `shift` there makes the outer scan report
the inner name span.

[RangeProtection](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyEndpointInheritance.lean)
tracks the first writer of each bound in a callable or constant block's
let annotation. At a fresh writer, a missing dispatch record must come
from a different source, such as a callee, a constant or a nested bound.
A reused key points back to an earlier writer whose history is still
needed. The control gives both endpoints the same key. Injecting a stale
name at the upper endpoint leaves the scan unchanged. Injecting it at
the lower endpoint reports the original inferred `Some` span.

[ChildPath.declaredDispatch](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyEndpointDeclarationDispatch.lean)
uses a declaration containing the stored endpoint to rule out an
inherited function with no signature, including in nested operands.
[ConstructorHistory.resolvedRow](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyEndpointTagSchedule.lean)
proves that the constructor index has a row for both specialized and
ordinary lookups, including ordinary fallback. The checker can publish
an index before filling its type, or find a local row before checking
arguments that allocate more types. The proof follows both through
model lowering and the two queue drains. `ChildPath.declarationBoundary`
therefore rules out a local dispatch failure in a declaration bound.
Controls inject a dangling index at an inferred `Some` in an alias and
both variant payload forms. Another allocates `Tag<Bool>` while checking
the argument to `Tag<Int>::Full`, then deletes the original row and
checks the diagnostic at the call span.

[requestResidual](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyLayoutSound.lean)
keeps the first failing request and the path to its diagnostic. The
saved outer slot supplies the binder recording mode even for a repeated
receiver. This excludes local binder failures in comprehensions, maps,
quantifiers and action choices. A committed lookup would have to read
an ordinary call or member with no executable signature. For a stored
bound, [ChildPath.dispatchFailure](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyEndpointResidual.lean)
traces a dispatch in the writer's scope to a smaller path across a
source boundary or to an inherited name. The latter requires a vacant
slot at the writer and cannot arise in a separated declaration.

[requestRoutes](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyLayoutSound.lean)
follows the same diagnostic even when the final job is an action in
another scope. [RecursiveSite.route](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyEndpointRoute.lean)
recurs at a smaller depth through callee blocks, nested range writers
and constant assignments with a committed caller. Four cases remain
for a missing record. A committed call can lack a signature, a range
writer can inherit a name, a nested record in a bound can
lack a lookup, or a constant can be read without a committed caller
at the writer's key.

For a binder in a computed endpoint, [EndpointValue.patternEntry](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyEndpointPattern.lean)
uses the binder loop up to the writer's exit. Later declarations keep
both ordinary and specialized pattern slots occupied. This proves
presence even if replay selects a different type. The layout and
range checks use the selected type, and exact readback still requires
the original conflict and shadowing checks.

A separate control makes a sibling call share the name span of a nested
builtin. This leaves an ordinary entry without
a clash, and the occurrence check rejects the shared span.

`Path.origin` follows the initializer result through the final rows to
recover the range check. `Path.recorded` applies `intervalRecorded` to
either key, including equal keys. The audit excludes a dangling nominal
reference, either missing endpoint under a variant payload, and a
flipped lower adjustment on a map key. All three contradict a successful
recording check.

The scanner reads the first writer of a shared endpoint key. That
writer can be in a different unit or specialization from the range
that caused the lookup. `endpointSource` recovers the expression check
in a fresh constant body, the previously empty slot and the scope
saved at insertion. `EndpointSource.computed` gives the check of the
exact stored expression for nonliterals. An exclusive integer literal
can instead store its predecessor at the original span. The audit
rejects an orphaned payload and checks a block endpoint. The executable
control checks that folding a fresh upper bound clears the adjustment.

[siteRefused](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodySiteFailure.lean)
characterizes the check at one expression site in both directions. The
witness uses effective recording owners, a source layout diagnosis or
a path through unequal types at conversion depth 64. Tuple descent uses
the same index on both sides. The recording proof covers both ordinary
and specialized expression types, so a dangling nominal is impossible.
`Diagnosis.missing` rules out layout success even for cycles by proving
failure at smaller budgets before descending into the nominal's fields.
`siteFailure` retains the exact diagnostic location and tag. The witness
at one site alone says nothing about whether the scan reaches it.

[visitFailure](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyVisitFailure.lean)
connects site evidence to the request. A bound must have a path through
the selected state and a payload at that key. A root has a position in
the ordered request, counting duplicate predicates separately. Each
earlier root succeeded. Inside the first failing root, removing a
successful statement prefix leaves the exact budget for the suffix.
A failed statement fails for every continuation. A Boolean tail at a
fresh span distinguishes that case even when the tail has no fuel.

[requestNamedCases](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyLayoutSound.lean)
keeps the covered input on success. On failure, `Named` pairs the reported
owner, unit, span and tag with a source witness. `RequestLimit.rejects`
rules out a successful scan using that witness alone after selection.
This covers state limits, the initial site and value budget of a range
endpoint or direct tail, terminal syntax, and an empty action budget.

For `require`, the witness accounts for the expected-type budget and
the direct bitvector literal path. For `requireLet`, the scrutinee and
[pattern](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyPatternFailure.lean)
are separate visits. A pattern witness follows constructor fields and
tuple children by position, charging for earlier children and the
final empty list. A failed lookup of a positional constructor stays a
missing record. Only a named limit can justify a refusal.

[RootAt.recordedGuard](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyGuardRecorded.lean)
uses the selected declaration and its committed visit, including for a
failed scan. The ordered prefix identifies the checker state at the
guard and the slot just after checking the scrutinee. Since that check
has no expected type, its surviving type equals the one used in the
pattern check. [orderedFacts](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtOrdered.lean)
follows the actual checker states between siblings. It recovers the
constructor fields for positional and named patterns, and distinguishes
a struct row from an absent constructor. Together these rule out both
an untyped guard scrutinee and a missing constructor anywhere along
the pattern failure path, at any scan budget.

For a `let`, `bindingCases` checks the source form before visiting the
operands. In an action, a draw requires a simple binder. Other calls
check collisions at the path or method span under the effective
recording owner, including a resolution inherited by an intrinsic.
The annotation must agree with its declaration type under replay.
Only an ordinary value can recover a bare struct `Self`. A choice or
bound action rejects a matching annotation that mentions `Nat`.
`BindingIssue.rejects` rules out every successful continuation at
any budget. The [visit controls](../../formal/Pipeline/scripts/WholeBodyVisitTest.lean)
check the refusal order and a successful integer draw.

`operandsRun` separates the binding from its continuation once the
annotation agrees. `operandFailure` distinguishes a plain value, a
destination conversion, a draw domain and an action result. A plain
binding checks its pattern against the recorded type after visiting
the value. A bound action uses the callable result and checks the
pattern first. Both preserve the budget and span of the failing child.
The controls distinguish a failure in the operand at three units
from a failure in the action tail at four and success at five.

For a draw over `maps`, `picksFailure` checks both sets, then separates
an unknown enumeration from a supported fallback. A closed domain
charges once per key. A nonempty one revisits the value set with the
remaining budget. Ten keys at eleven units fail at the key set. At
twelve units the failure moves to the value set.

`RootAt.knownLet` recovers the checker visit at the failed binding,
including the earlier statements. A nested tuple can only visit its
checked components. A positional constructor fails let checking and
a named field pattern reaches the struct limit before any lookup.
This rules out missing constructor records for ordinary and bound-action
lets even if the recorded type precedes a coercion.

`RootAt.typedOrProbe` locates the post-coercion slot of a value
binding in the committed run. In an action, a failed action probe
can change the state before the RHS is checked. A successful probe
bypasses that RHS check. `ProbeAt.signature` follows the signature read
between receiver setup and argument checking through the remaining
writes and the rest of the committed visit. It recovers the final
action signature even if scanning this statement fails. The tuple
action control checks ordinary and specialized dispatch at the path
span, with a different owner and a pure signature as negative controls.

[dispatchFailure](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyActionFailure.lean)
handles a call in the action tail or on the right of an action binding.
A resolution collision belongs to the path or member. Inlining charges
the whole function call or just the method name. Selection supplies
the matching declaration. All nominal types in the signature are
allocated, so layout failure gives a named limit. Receiver shape, a
Nat result and a repeated active key give separate limits. The proof
keeps any earlier receiver failure ahead of a cycle.

[DispatchRest.child](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyActionChild.lean)
locates a failing receiver, indexed argument, callee block or fallback
value. `DispatchChild.passes` proves the converse needed to rule out a
successful parent when that child must fail. In the two-argument control,
five and six units fail at successive actuals in the caller. Seven units
reach the callee tail and eight cover it.

[childFailure](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyRecursive.lean)
follows calls in both root tails and bound actions. A path through an
argument accounts for destination conversion, the expected-type budget
and immediate bitvector literals. A path through a callee enters its
own recording scope and subtracts the actual statement prefix before
descending into the tail. `ChildLimit.rejects` propagates a local limit
up this path without assuming a failed scan. Two nested calls need six
levels and ten fuel units in the control. One less of either reports
the inner tail in its own scope.

[controlFailure](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyActionControl.lean)
extends the path through action blocks, both branches of a conditional,
the domain and value block of a random draw, and each choice arm.
The scanner visits both branches regardless of the condition. In the
conditional control, two, three and four fuel units fail respectively
at the test, the positive branch and the alternative's first arm.
Five cover all three. An empty choice still needs one unit after its
binders, even when there is no child to visit.

[inputFailure](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyChoiceInput.lean)
recovers the binder and its index before inspecting its domain. A
simple map binder and a map draw in a let share `pickCases`. In the
two-binder control, the first domain has no keys. At fourteen units
the second binder exhausts at its ten keys. At fifteen the last pick
exhausts at its value set. Both diagnostics name the second binder's
own subexpressions. Twenty units cover the whole choice.

[setFailed](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodySetInput.lean)
splits an ordinary choice binder at its own span, the effective
pattern slot, the layout of that type and the binding pattern. A missing
slot or nested constructor stays a missing record. An expression domain
becomes a value child at the indexed budget minus two. The wildcard
control distinguishes exhaustion at the binder, the pattern and the set.
A specialization with a clean pattern slot ignores a clash at the
ordinary slot, as the checker lookup does.

[Sizing.accounts](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyDomainSize.lean)
relates a typed binder's recorded type to its finite size and the range
endpoints it needs. It follows the alternating domain and value steps
through products, maps and variants. A nested set of Booleans needs
nine units including the choice and binder. A product of twelve Booleans
fits the 4,096-value cutoff and thirteen exceed it. Local limits name
the binder. A failing endpoint becomes a value child with its saved
unit, recording owner, scope and remaining budget. An absent endpoint
record stays distinct from a recorded bound with no known value.

[ArmPlan.matchRun](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyArmPlan.lean)
recovers the scrutinee and the pattern tests and arm bodies the scanner
visits. A flat match can visit the first constructor's action before
a nested constructor test forces a retry from the first pattern.
The control distinguishes that earlier action from the ordered retry
at four units. At twenty units, `Some(None)` leaves the final wildcard
reachable while `Some(_)` covers the remaining constructor.
`ControlRest.missingRecord` restricts every remaining action failure
to a missing checker record.

[branchFailure](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyValueBranch.lean)
uses the same plan for value matches. Each selected expression now
passes through its expected-type check. The control needs four units
without a conversion and five with a recorded conversion. The proof
also follows a value block, a conditional's test and alternative, and
the positive block at its lower budget. A generated range check now
uses the same child paths as root tails. The endpoint control follows
a block to a rejected Result expression at its own span in the saved
recording scope.

[CollectionLiteral.failure](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyCollection.lean)
follows tuple items directly and checks sequence items, set items, map
keys and map values at their expected types. A key and its value share
the same index budget. The final list check still needs one unit.
An empty sequence or set with no recorded type stays open. A recorded
but incompatible layout gives `emptyLiteralType`. The controls include
a map value whose second sequence item fails at its own span.

[ValueOperands.Form.run](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyValueOperands.lean)
separates terminal integer negation from the recursive bitvector and
expected-type checks. It also follows projections, indexing, ranges
and binary operands other than membership. With three units, equality
fails on the right of two ordinary Boolean values. Giving the right
operand a bitvector layout moves the failure to the left operand.

[MemberVisit.failure](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyMembership.lean)
checks the left operand at its expected type and visits both range
endpoints directly. A nonempty bitvector set uses the collection
entry proof at the reduced budget. An empty set still takes the
ordinary expected-type path and requires its type record.

[PathVisit.failure](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyPathVisit.lean)
uses the name span for resolution and the expression span for the
destination type. A constant value runs in its assignment unit with
the key on the active stack. Missing declarations, assignments and
type records remain separate from resolution conflicts and cycles.

[RecordVisit.failure](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyRecordVisit.lean)
distinguishes direct record declarations from recorded variant
constructors. It follows an explicit field through its destination
type and a spread through its expected type. A shorthand field uses
the identifier's resolution and, for a local with nested Nat, the
recorded source type. At four units the explicit field in the control
exhausts its budget. At five the failure moves to the spread base.

[remainingValue](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyRemaining.lean)
exhausts the expression syntax. After the common site and budget
checks, seven forms used outside their value context give a missing
record. The other cases all have rules for their local failures and
recursive visits.

[Requirements](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyRequirements.lean)
describes possible local results, reasons for refusal and required
children using the source and its recordings. A child can be required
without running it. [valueAccounts](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyCompound.lean)
proves that a successful scan excludes every local issue and visits
each required child successfully. A failure identifies a local issue
or a child with the same error and the same checked state.

Fields, calls and methods follow resolution at the name span. A first
recursive call still needs the body, while an installed signature
checks the packed argument and result layouts. Set, sequence and map
comprehensions and quantifiers share the binder traversal. Its type
probes retain range endpoint owners. An empty sequence stops the
fold before the next binder, projection or filter.

[stopAccounts](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStatementVisit.lean)
isolates the first failed statement in a nested block at any recursion
depth. The prefix determines the budget. A guard uses its expected
type, while a pattern guard reads the scrutinee before testing the
pattern. An ordinary binding, a draw and a bound action select
different children. `ChildRest.missingRecord` proves that the only
remaining recursive failures are missing records.

[GuardRest.follow](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyVisitFailure.lean)
connects a selected root's first failing statement to the same child
paths. It preserves the expected-type wrapper on a guard, the destination
on a converted RHS and the final pick on a closed map draw. For 997 keys
at the first statement of the successor, the final pick has one unit for
the wrapper and none for the value.

[requestFailure](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyLayoutSound.lean)
proves that on a selected, checked request each reported limit has an
independent source witness. The remaining `OpenVisit` cases are exactly
the missing-record errors. Each keeps the failed child or a `DispatchGap`
at the recorded path or method span. The latter requires a conflict-free
final lookup that disagrees with the checker's resolution write despite
the surviving action signature.

[BoundDispatch.impossible](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyBoundSignature.lean)
closes the last missing-record case. An unsigned name read by a stored
endpoint would have to come from a direct model or formula reference.
The first writer of the bound locates the endpoint inside a checker
operand. The occurrence budget separates that operand from all direct
references, even in repeated visits to one formula. The same lowering
traversal then preserves signatures at that slot, including through
generic instantiation and imported fairness bodies. Ordinary expression
visits can still write a function name there. Its signature survives
the final queue, contradicting the missing signature.

[recordedCall](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyCallRecorded.lean)
recovers the committed suffix of a callee from its declaration, unit and
signature. It uses the same guard and RHS proofs as a selected root,
even when the callee takes several parameters. For a missing record
local to a statement in that block, `actionFrontier` requires an action
probe whose final lookup disagrees with its write. In a pure function,
`pureFrontier` requires a nominal result and a propagating let, the
case where the checker runs its separate Result loop.

[noPureFrontier](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyResultRecorded.lean)
rules out that last local failure in a pure callable. The Result loop
checks the inner operand of a propagating let, which always binds a
single name. A destructuring let therefore checks its full RHS. The
recording survives the remaining statements and scope exit, even if
another let propagates. Failures within operands and nested blocks still
require their own checker visits.

[OpenVisit.pending](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyCallPath.lean)
starts at a bound, a selected statement operand or a root tail. Each
recursive step preserves the checked state. The last edge into a block
distinguishes a nested source block from a call through a field, method,
function or action. A call recovers the declaration, unit and signature
even on recursive retry. This excludes local failures in pure callees
and leaves only a destructuring probe in action callees. The selected
root can also stop at its own probe. `requestPending` gives this
classification for the exact missing-record diagnostic.

[ArmPlan.traced](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyArmSource.lean)
locates an expression selected by either match strategy in the source
arm list. A missing pattern record belongs to a possibly nested
alternative of a source arm. [MatchGap.checked](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyArmRecorded.lean)
rules it out given the scrutinee recording and each arm's checker visit.
Later alternatives run in temporary scopes. Replaying a successful
alternative without its extra name test preserves the entire checker
state. This lets each child use the constructor tables at its own visit.
[ActionArms.checked](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyActionArms.lean)
recovers those visits from the action checker. A local failure then
requires a lost or changed scrutinee recording. A selected action child
has its own checked branch visit, even on a flat probe before retry.

[ValueArms.checked](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyValueArms.lean)
uses the checker's inference order. With an expected type the checker
visits the arms in source order. Otherwise it may move a later arm to
the front to infer a type for its siblings. Each source index occurs
once. The selected expression retains its actual expected type and
checker state.

[RecordedSuffix.returned](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyTailSlot.lean)
recovers the return check, its type bounds and its later tables from
the same committed visit. It lifts a recording inside the return
expression through scope exit and the rest of the schedule.
[RootAt.matchDescent](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyMatchSlot.lean)
applies this to a match at the tail of a selected action or predicate.
The scrutinee consumes the one occurrence allowed at its span. Neither
the arms nor the enclosing match can overwrite that slot. A remaining
missing-record path must descend to the scrutinee or a source arm.
The proof still needs to follow those children through nested expressions.

`experimental-whole-batch` audits [the composition proofs](../../formal/Pipeline/scripts/WholeBodyFamiliesTest.lean)
and evaluates a guarded record update at fields 1, 2 and 3. Switching the
Boolean pattern switches the enabled input from 1 to 2. The outer guard
disables both at 3. These observations check the executable example.
The theorem makes no new model admission or semantic preservation claim.

### Constructor lookups at committed guards (ICR #5)

[BodyHistory.committedConstructorTables](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtCommitted.lean)
starts at the selected action visit. It follows the preceding statements,
the scrutinee and the pattern check in order. Within tuples and named
fields, each child starts in the state left by its preceding siblings.

The declaration pass establishes the registry. Later checker calls preserve
units, names, generic declarations and global constructor keys. An
[allocation bound](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/CheckerIndexVisits.lean)
puts every nominal ID used by a probe below the current table size, so
appending rows cannot change its payload or generic owner. The alias
premise covers only a probe the checker made at that path and depth.
Its cached type survives to the final state, where the translator can
replay the lookup at its fixed depth.

Both statement compositions derive `ConstructorFacts` from selection and
the reached visit. ICR #6 supplies the exact scrutinee type.
The `experimental-whole-batch` recipe checks the changed registry in [the original counterexample](induct-stmt.md)
and exercises a selected guard with an imported alias, shorthand and a
later allocation. It tests changes to owner, index, ambiguity, payload,
generic origin and alias target.

### Expression slots at committed statements (ICR #6)

[BodyHistory.committedExpressionSlot](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodySlotCommitted.lean)
derives the effective type lookup from the selected visit. A nonnegative
integer literal can narrow to Nat during its own check. The proof saves
the slot **after** `expectedV`, before checking the pattern or suffix.
[SlotInBlock](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodySlot.lean)
selects an ordinary let RHS, an action let RHS after a negative probe,
a matching scrutinee or a predicate tail. It follows the ordered checker
equations without assuming a final lookup.

The [occurrence count](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodySlotCharge.lean)
separates later visits by unit, both span endpoints and recording owner.
The [history proof](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodySlotChain.lean)
carries the saved value through both pending queues and model lowering.
For an ordinary write it also excludes a specialized entry that could
shadow the fallback. Both statement compositions now derive the three
[storage facts](induct-stmt.md) from the same selected checker run.
The expression induction still needs its own facts for nested visits.

### Ordered bindings and tests (ICR #7, #509)

For an ordinary destructuring let, a destructured domain binder or a
destructuring let inside a Result block, [matchBinding](../../formal/Pipeline/Pipeline/Surface/Tr/Pattern.lean)
uses `false`. Bound action results use `true`. The ordered writes preserve
`_`, each preorder `(tuple)` slot and the leading `(step)` slot for a
non-path action result. A nested `Wrap` shadows its previous binding.
Guards and arms use `matchPat .testing` through payloads and alternatives,
so a subsequent constructor test still tests `Wrap`. Struct destructuring
recurses in source field order when enabled. Ordinary recording derives
`structLets = false` at the visit and carries that fact to each binding.

#### Companion amendment for Result and guarded matches

[BlockTrace](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyProvenance.lean)
follows the loop chosen by `Check.fnBlock`. The ordinary trace retains its
depth and ordered suffixes. For a Result function with `let x = e?`,
[ResultSuffixes](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyResultTrace.lean)
checks the operand at `checkDepth`, identifies the same error type as the
enclosing return type, binds the success type to `x` and continues from
that post-state. The wrapper has no expression write. The checker allocates
`$Result` as a nominal type with two arguments in its recording.
`checkedReached` still follows from the successful checker run alone.
Selected actions and Boolean predicates recover the ordinary trace.

`BodyExpr.guardedMatchRun` recovers the value context and the actual
scrutinee check. The scan excludes guarded matches, struct patterns and
propagation at their own spans. These are limits of the current proof.
`experimental-whole-batch` checks recording, selection, the precise
refusals and successful translation, plus a mismatched error type.
`result-patterns-test` and `match-guards-test` cover the binary behavior.

## Recover typing and induct on it

1. Invert the successful [checker run](../../formal/Surface/Surface/Check/Model.lean#L1285),
   including declaration checking, `defineCallable`, `defineMono`, pending
   instances and model lowering. Induct mutually on the decreasing depth of
   [exprAt](../../formal/Surface/Surface/Check/Expr.lean#L627), block, pattern,
   binder, step and helper checks, with a list or loop remainder for their
   folds. Retain the before/after checker states and scoped environments.
   Prove that each successful branch supplies a typing derivation for its
   children and that later writes preserve the relevant observations.
   Account for rolled-back probes, synthetic bodies and overloaded instances.
   Read `tyAt`, `resAt`, `patTy` and `wantAt` by unit and span, with the actual
   [instance-key overrides](../../formal/Pipeline/Pipeline/Surface/Tr/Cx.lean#L86).
   Separate conflicting writes to one key from ordinary lexical shadowing.
   Invert flattened operator chains into source children without assuming a
   table entry at every intermediate node.
2. Prove translation by mutual structural induction on these derivations.
   Generalize over the target function and variable environments, unit,
   instance, active calls and constants, receiver, expected type, fresh names
   and continuation. Relate every visible source binding to its target
   variable and layout. The value conclusion constructs a term at that
   layout and proves the translation equation. Derive the expected-type and
   destination equations, including checked conversions, from it. The action
   conclusion works for any typed continuation stable under fresh extensions,
   so a bound action can resume the caller. Instantiate it for actions and
   for the predicate interpretation of `enabled` and `steps_to`.
3. Use an outer induction on remaining translation fuel when following a
   non-child edge (callee, constant, bound, recursive retry). Within one
   budget descend by derivation height, then helper phase and list remainder.
   For a fresh 1000-unit bound check under `tyOk`, finish the separate
   expression lemma first and apply it inside the type induction. Measure
   alternative patterns by their pending expansion tree, so replacing one
   arm with several smaller alternatives decreases the measure. Flat walks
   decrease the remaining constructors. On first recursive re-entry,
   [charge for rebuilding the body](whole-body-rules.md#calls-and-methods)
   under its typed `letRec` signature. Further calls under that signature
   check the packed arguments. Track the active key for cycles.
   Nested continuations use the induction hypothesis for the source suffix
   under an extended environment. The checker and translator budgets are
   independent. Compute the required budget from the actual rule costs,
   including failed probes, without summing sibling depths. Use
   [trBlock_mono and trBlockA_mono](../../formal/Pipeline/Pipeline/Surface/Tr/Fuel.lean#L379)
   at 1000 for actions and 999 under the predicate's `trBlockAt 1000`.

## Cases and reusable lemmas

The [rule inventory](whole-body-rules.md) is part of this statement. It maps
the checker branches to the following induction cases, specific limits or
checker rejections. It also enumerates the intrinsic signatures. A new
successful checker rule creates a new proof obligation.

| Checked case | Induction step |
| --- | --- |
| State and generated checks | Induct on type declarations and field lists. Build layouts for scalars, atoms, tuples, nested records, variants, options, sets, sequences and maps. Derive `stateOf` and the actual `typeOkOf`, including range checks in fields, keys and values. |
| Values and operations | Cover literals, locals, `self`, constants, constructors, paths and specialized paths, unary and binary operators, casts, ranges, indexing, projections, blocks and conditionals. Use the Boolean family for disjunction and implication. Preserve bit widths and recorded Nat conversions. |
| Records | Convert child hypotheses into explicit, shorthand-local, constructor and inherited slots. Build [Row](../../formal/Pipeline/Pipeline/Surface/Tr/Families/Records.lean#L32) in field order. Apply `fields`, `construct`, `update` or `computed`. Extend the simple local slot for Nat conversion. Bind a computed base once. |
| Collections and binders | Induct on tuple, set, map and sequence elements, entries, comprehensions and filters. Treat expression and type domains, including both range bounds. Extend the environment for each binder of `all`, `exists`, `choose` and `sum`. Prove the closed enumeration and symbolic alternatives separately. |
| Patterns and matches | Handle wildcard, name, literal, tuple, positional, named and alternative patterns. Prove projections in binding order. Feed child results to [Bound.sound, Ordered.sound and sequential](../../formal/Pipeline/Pipeline/Surface/Tr/Families/Match.lean#L20) and [flatArms, flat and retry](../../formal/Pipeline/Pipeline/Surface/Tr/Families/Flat.lean#L67). Preserve first match and distinguish retry from exhaustion. Prove the corresponding action cases for `trMatchA` and `trArmsSeqA`. |
| Calls | Resolve functions, derived fields, built-ins, methods and actions using the recorded key, unit, declaration and signature. Type actuals in caller scope. Bind receiver and parameters in order under a fresh scope reserving live names. Handle tail and bound calls, recursive functions and return conversions. |
| Statements and steps | Induct on empty block and head/tail for annotated or destructuring `let`, action `let`, `one_of`, `require` and `require let`. Extend scope only on a match. Cover returns, branch blocks, `if`, match, `random`, and `any` with binders, a block or ordered arms. Preserve guards, branch order and multiplicity. |

[ChoiceBridge.receiver_bind_block and stepActOf_receiver_block](../../formal/Pipeline/Pipeline/Surface/Tr/Preservation/ChoiceBridge.lean#L203)
discharge receiver entry after deriving `checkedState`. Generalize the list
and guard arguments of `Arms.render` and `gate_arm` beyond the scalar
instance. Existing lemmas that require translated children are used **inside**
the induction, where the child hypotheses prove those equations. Finish
`First`, `Later` and `statePredFn` at their actual wrappers. Reuse `aligned`
for each list, including repeated references.

## Closed limits

Each tag below needs a source-side predicate and a negative control. Check
only reached sites and applicable strategies. A failed optimization with a
working fallback stays in scope. The scan cannot classify by error strings.
For closed domains, use a source evaluation judgment with the same checked
integer mode, recursion bound and quotable values as [closedElems](../../formal/Pipeline/Pipeline/Surface/Tr/Cx.lean#L304).
Prove agreement for these domains. Testing whether the translated child
succeeds would reintroduce the premise we need to prove.

| Proposed tags | Witness |
| --- | --- |
| `SiteConflict` | Incompatible observations share an effective key at a reached site. Occurrence aliases, duplicate declaration keys and conflicts at request paths already fail selection. |
| `RecursiveLayout`, `StaticScalar`, `OpaqueLayout`, `BitWidth` | A cycle in a by-value type, a static-only rational, float, character or string, an unrepresented abstract type, or a width outside 8, 16, 32, 64. |
| `LayoutDepth`, `TypeCheckDepth`, `NatDepth`, `BodyFuel` | A path exhausting layout depth 1000, generated-check depth 400, nested Nat comparison depth [64](../../formal/Pipeline/Pipeline/Surface/Tr/Cx.lean#L448) or the local translation budget, with the path and remaining allowance. |
| `UnenumerableType`, `OpenEnumeration`, `ProductSize` | A type binder lacks a finite domain rule, a required enumeration lacks known quotable values or a cardinality needed for a strategy is unknown, or a tuple, record or constructor product exceeds [4096](../../formal/Pipeline/Pipeline/Surface/Limits.lean#L29). Above eight elements a powerset can stay symbolic. |
| `MapKey` | The key and binders are neither one matching simple name nor an ordered tuple of at least two names matching one simple name per binder. This includes destructured binders and zero or one element tuples. |
| `SequenceBinder`, `SequenceDomain` | A sequence comprehension binder is not a simple name, or its expression domain has sequence type but is not a literal sequence. A set domain uses the closed enumeration rule. |
| `QuantifierBinder`, `SequenceSum` | A choice or sum lacks exactly one simple name binder, or a sum ranges over a sequence. |
| `EmptySetOf`, `EmptyLiteralType` | A set comprehension has zero binders, or an empty sequence or set literal has an incompatible checked layout as defined below. |
| `OptionStruct` | The node is `.struct` and its recorded type is `.option _`. This includes an empty field list. Paths and calls have separate rules. |
| `LiteralFields` | A struct or named constructor literal without a spread omits a field of the final recorded declaration. After the supplied inputs pass, report the first missing name in declaration order at the literal span. |
| `ConstantShorthand`, `AtomShorthand`, `NestedNatShorthand` | An omitted field value resolves to a constant or model atom, or resolves to a local at a nested Nat destination. For the last case `valueOf` checks a synthesized path directly, so the field name gets resolution but no expression-type write. Exclude an independent effective type write at that site. |
| `BitPattern`, `NestedAlternative` | Explicit bit-vector pattern or an or-pattern outside arm expansion. A constructor spelling in an ordinary binding is a local. |
| `GuardedMatch`, `ResultTry`, `StructPattern` | Guarded value match, propagating Result let, or struct destructuring. A named variant payload still uses constructor resolution. |
| `BitDigits`, `BitNot`, `InferredQualifiedSome` | Invalid digits, separators, suffix or out-of-range operand or result at a fixed width, logical negation on a fixed-width operand, or the inference branch for `Option::Some` with no expected option. |
| `UnclassifiedIntrinsic` | A call lacks both a declaration and a recognized intrinsic rule. For methods check receiver type, name and arity. This guards against drift in the checker. |
| `ReceiverForm`, `ForeignMethod` | Call syntax supplies a receiver to a static declaration or omits a declared receiver, or a cross-unit pure receiver function takes arguments or has a result layout other than Bool or Int. |
| `ChoiceName`, `AnnotationScope` | A choice binds a path other than a single identifier, or a let annotation needs a substitution or `Self` binding unavailable in the final unit-only context. Compare source resolution under both contexts. A plain value let at bare `Self` with a recorded struct owner recovers the owner and stays covered. |
| `PatternReplay` | A match pattern lacks its original decision or replays differently at the scrutinee or payload type. Report the first offending pattern span, including a shorthand field, before flat dispatch or ordered matching. |
| `CallArity` | An ordinary pure call supplies a different number of arguments than the signature lists after dropping the receiver. A derived field supplies zero arguments. Report the mismatch at the caller’s name span before visiting arguments or entering the body. |
| `ConstantCycle`, `ActionCycle`, `RecursiveSignature` | A constant or action re-enters its active stack, or a recursive call changes its packed signature. Ordinary typed pure recursion stays in scope. |
| `NatChoice`, `NatActionResult`, `NatRecursion` | A Nat-containing annotation on a choice or bound step (through tuple, option, set, sequence or map), an action returning Nat, or a recursive pure function with a top-level Nat parameter or result. |

### Executable scan and controls

[BodyLimits.scanModel](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyLimits.lean)
runs the recording checker and preserves its diagnostic. Given a checked
state, `scan` selects the behavior in the spec's unit (unit zero for inline
actions), and the requested predicates in unit zero. It checks state layout
and bounds, init, next and predicates in entry order. A call follows the
recorded key to its definition. Actuals stay in the caller's scope. The
callee uses its own unit and instance overrides. The walk never calls
`trModel` or classifies a translation error.

Each problem identifies the unit and detail, with the span and callable
key when available. After selection,
`.limit tag` identifies a body limit. A `.missingRecord` on valid input is
a defect to investigate.
The scanner assumes the remaining frame obligations, including source
identity and exclusion of unrelated settings.

[WholeBodyLimitsTest](../../formal/Pipeline/scripts/WholeBodyLimitsTest.lean)
runs in `experimental-whole-batch`. It compares 53 scanner and translator
outcomes. Of these, 37 translate and 16 have a specific limit and
translator diagnostic. Separate controls exercise a checker rejection,
two Boolean signature failures, conservative limits, resolution writes
and the target evaluator. The controls include 496 versus
497 lets at production fuel, four versus ten closed map keys after 494 lets,
and open, closed and unquotable domains. A literal sequence may read a local
even when a set containing the same local cannot be enumerated. A read
skipped by a false conjunction does not open the domain. Division by zero
in a called function does prevent enumeration.

| Review case | Control and expected result |
| --- | --- |
| [Specialized action](../../formal/Surface/Surface/Check/Expr.lean#L2663) | `G::<Int>::make()` records `.fn "G<Int>::make"` at the base path and translates. An incompatible empty literal in that body reports the specialization key. An unused function with the same limit is skipped. |
| `OptionStruct` | The checker accepts both `None {}` and `None` at Option(Int). Only the brace form incurs the limit. |
| [Subset hygiene](../../formal/Pipeline/Pipeline/Surface/Tr/Expr.lean#L568) | `let __s = 1` followed by `{__s} <= {1}` translates just like the `abc` control. The generated set and element use distinct `$` temporaries. Descend one level under the set binding. |
| Predicate signature | For each request kind the Boolean function translates. Changing the result and body to Int passes the checker and fails the frame at the reference span. |

The original eleven controls cover these four additional boundaries.

| Source predicate on a reached site | Rejected graph | Translating control |
| --- | --- | --- |
| `SequenceSum` at [sum](../../formal/Surface/Surface/Check/Expr.lean#L930) uses the checked type of the expression domain, before iterating it. | One name over `[1]` with domain type `Seq<Int>`, summing the name. | Same name and summand over `{1}` with type `Set<Int>`. Converting the sequence to a set would lose repetitions. |
| `ConstantShorthand` requires [an omitted value](../../formal/Surface/Surface/Check/Expr.lean#L1213) and resolution `.const k` at the field name. | `State { x }` with constant `x = 7` and no local. | `State { x: x }` resolves the same constant at the value. A local or nullary constructor takes its own rule. |
| `EmptyLiteralType` checks the outer constructor of the independently derived layout of the [recorded literal type](../../formal/Surface/Surface/Check/Expr.lean#L820). An empty sequence needs sequence layout. An empty set needs set or map layout. | `[]` and `{}` each in an `Int` field, both recorded as `Int`. | `[]` at `Seq<Int>`, `{}` at `Set<Int>` and at `Map<Int,Int>`. The separate empty map node already requires a map type. |
| `EmptySetOf` is [`.setOf value [] filter`](../../formal/Surface/Surface/Check/Expr.lean#L845) for either filter option. No parser premise. | Constant projection `1`, no binders, no filter, recorded as `Set<Int>`. | Same projection and type with one unused name over `{1}`. Zero binders in `.seqOf` instead reach the append case. |

### Name and resolution controls

Every generated variable goes through [generated](../../formal/Pipeline/Pipeline/Surface/Tr/Base.lean#L29).
It escapes periods and percent signs and prefixes a dollar.
[`generated_not_identifier`](../../formal/Pipeline/Pipeline/Surface/Tr/FragmentComplete.lean#L72)
rules out every source identifier accepted by the fragment. Source locals
always include a period between their scope and identifier.
`generated_ne_source` and `generated_ne_state` prove disjointness even
for arbitrary graph strings and the reserved names `self` and `next`.
The test places each of 45 roles over five live names at the same type
and checks that the evaluator reads 7 from the outer binding. A separate
graph reads a Boolean `__base` under a computed record spread. Plain and
tuple lets read `_` as the checker binds it. Match wildcards remain tests
that introduce no name.

[Check.noteRes](../../formal/Surface/Surface/Check/Base.lean#L402) compares
each write with its previous value before the ordinary overwrite or
instance insertion. A disagreement persists through later writes. The scan
checks the effective table at each reached resolution span, including
request roots and paths distinct from their expression spans. Tests cover
equal writes, restoration, distinct units and owners, and both synthetic
and specialized bodies. A separate mutation removes a function resolution
to test `UnclassifiedIntrinsic`.

### Occurrence identity

The [parser](../../spock/crates/spock_syntax/src/parser.rs#L1672) gives a
plain path and its expression the same byte range. Parentheses widen only
the expression. A block can also share its wrapper's range. These are
different roles. In 56 checked-in parser exports (89 file instances),
all 28,377 occurrence keys were distinct within their file and role.
This observation motivates the checked premise. It gives no universal
parser guarantee. Synthesized Rust IR nodes can reuse ranges, and
[copied law bodies](../../formal/Surface/Surface/Pure.lean#L596) can retain
the original spans after rewriting.

[`BodySpans`](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodySpans.lean)
enumerates expression spans for raw types and coercions, resolution spans
for paths, methods and fields, and pattern spans. A shorthand field
reserves both implicit path and expression keys. The walk includes type
bounds, givens, requests and unused declarations. It visits a declaration
once per unit regardless of how many times it is called. Instance lookup
can fall back to the ordinary table, so an instance name never separates
two occurrences. A shared range in different units is safe.
`checkSpans_iff` proves the hash-set check equivalent to a complete walk
with `List.Nodup` keys per unit. `whole-model-refusals` checks the raw
exports and the resolved checker units separately for the inventory.

The controls alias an inferred `Some` or `Option::Some` with a function in
either order, a negative integer with a Nat conversion, and the receiver
of `1.to_nat()` with a literal narrowed to Nat. They cover ordinary,
specialized and fallback reads, including an unused declaration that
writes into the ordinary table. Each alias fails at selection after a
successful recording check. Distinct keys preserve the qualified
constructor limit and let the other cases translate.

### Range bound identity

[`recordBound`](../../formal/Surface/Surface/Check/Base.lean) compares
typed identities on every string hit. It rejects a mismatch even on a
graph with an identifier spelled `1`. The first display name is retained.

| Endpoint | Evidence for reuse |
| --- | --- |
| Integer literal | Same effective value. Fold a safe exclusive predecessor before storing the expression. At the minimum integer keep the adjustment for `exclBounds`. |
| Constant path, possibly in empty blocks | Same resolved declaration unit, qualified name and adjustment, including through import aliases. |
| Other expression | Same [span-free syntax](../../formal/Surface/Surface/Check/BoundSyntax.lean), scoped names, referenced type arguments and adjustment. Exhausting the syntax walk refuses interning. |

[`BodyKeys`](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyKeys.lean)
proves the literal equation, characterizes the three identities and proves
`recordBound_preserves` for each successful insertion or reuse.
`recordBound_lower` justifies discarding the lower flag in the generated
invariant and binder domain. The graph controls evaluate both outputs and
compare them with `boundValue` in eleven cases. They cover both orders of
`0..2` and `1..=1`, equal literal and indexed bounds, indexed bounds with
one start and different ends, a computed exclusive upper bound and matching
offsets in different units. `boundNames` also records the retained
expression's original owner and type bindings. `trBound`, `bounds` and
`boundValue` read its recordings in that owner and unit, including when a
different specialization refers to the same constant. A separate control
checks that repeated computed ranges share one nominal instance while a
changed operand makes the two instances incompatible.

### Constructor replay in computed bounds

At `43946c6c6`, [defineTypes](../../formal/Surface/Surface/Check/Model.lean)
checks field ranges while it is still filling nominal rows and appending
global constructor candidates. A later declaration can change a pattern
decision in either direction. The committed guard theorem applies after
declarations. Its table hypothesis in
[EndpointPatternGap.excludes](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyEndpointMatchPath.lean)
does not follow for this interval. [EndpointValue.matchDescent](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyEndpointMatchPath.lean)
instead uses [successful pattern replay](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyReplayKnown.lean)
at the recorded scrutinee type. It follows the selected child even when
a later declaration changed the table or a literal narrowed to Nat.

[WholeBodyLimitsTest](../../formal/Pipeline/scripts/WholeBodyLimitsTest.lean)
checks ten graphs. The following failures pass recording and root selection,
have empty effects and coercion tables, and use ordinary `State::init` and
`State::next` with no predicates.

* **Constructor becomes ambiguous.** The entry variant has a single identifier
  spelled `leaf::A`. A range upper endpoint matches that value with the two
  segments `leaf`, `A`. The expected type has no fieldless constructor named
  `A`, so the checker uses the global singleton `[(0,0)]`. Defining the
  imported variant adds `(2,0)` to that key. The positional pattern
  reports `PatternReplay` at unit 0, span 520..529. The bare pattern
  reports it at 520..527. Both still fail in `typeOkOf` and `trModel`
  with `pattern: unknown constructor`. Restoring only the singleton fixes
  translation. Renaming the imported constructor to `B` or using one segment
  in the pattern passes throughout. This tests graph identifiers directly.
* **Binder becomes a constructor.** In one file, `K: Tag = B` precedes a state
  field with upper endpoint `match K { A => if A == A { 2 } else { 1 } }`.
  The declaration `Tag = A | B` comes last. The empty forward row makes
  `A` a binder and both reads record a local. The final
  row makes `A` a constructor, so the generated invariant and model fail
  with `no local A`. Renaming the binder to `y` passes. Moving the variant
  before the field gives a checker error for the uncovered `B`.
  With the forward declaration, the scanner reports `PatternReplay`
  at unit 0, span 520..521 whether the binder is read or unused.
  The unused variant `match K { A => 2 }` translates successfully,
  despite the change in meaning.

`Check.patternAt` records the checked type and binding or constructor
decision, including the constructor owner and index. The key contains
the recording owner, source unit and both ends of the pattern span.
A shared bound keeps its first payload, so `St.observePattern` also keeps
the first decision. The scanner compares every arm in source order,
including tuple children, alternatives and shorthand fields. A mismatch
stops the match before either dispatch strategy. `ArmPlan.replayIssue`
classifies the limit and `ArmPlan.replaySource` locates the source arm.
The checker still accepts the same graphs. Translation and the frozen
judgments are unchanged.

### Literal fields in computed bounds

`Check.declareTypes` reserves an empty struct row. While checking
`State.x: 0..=(Later {}, 2).1` before `struct Later { y: Int }`,
`Check.structExprAt` sees that row and accepts the empty literal.
`Check.defineTypes` then fills the row. The projection selects 2, but
translation visits both tuple elements. At `abdedf62a` the full scan
passed and both `typeOkOf` and `trModel` failed with
`translator: no value for the field y`.

`LiteralFields` uses the final recorded type and, for a named payload,
the recorded constructor owner and index. After checking supplied inputs,
the scanner compares declaration names against explicit and shorthand
identifier text. A spread goes through the usual base check instead.
`RecordVisit.Issue.incomplete` requires absence of the actual base.
`RecordVisit.fieldCoverage` proves that a successful visit without a base
supplies every declared field. Independently, `EndpointValue.recordMissing`
rules out a lost declaration during the scan. A struct reservation remains
a struct even when its field list grows.

[WholeBodyLimitsTest](../../formal/Pipeline/scripts/WholeBodyLimitsTest.lean)
checks the forward omission at unit 0, empty owner, span 510..524 with
detail `y`, and retains both translation failures. Moving `Later` first
makes the checker reject the omission. Supplying `y` on the completed row,
leaving the final row empty, or spreading a complete constant into the
forward literal each passes scanning and translation.

### Checker write coverage

Use the differential control for this milestone. A new write can bypass a
recording helper. [CheckerWritesTest](../../formal/Pipeline/scripts/CheckerWritesTest.lean)
parses every `Surface/Check/*.lean` file in `experimental-whole-batch`. It
checks the key type of every map and set in `Check.St`. New fields require
classification. Twelve tables contain only occurrence records. The other
19 must appear in the inventory used by `Cache.coherence`. The four groups
also have the following checks.

| Tables | Check |
| --- | --- |
| 12 span maps and conflict sets | `SpanInjective` and the effective ordinary or specialized lookup. |
| 2 bound maps | Typed identity and the bound laws above. |
| 12 declaration indexes and caches | `Declaration.check_iff` establishes uniqueness from unit declarations, constant order, specialized method history and instance allocations. Keys include the owner for fields. Resolve each cached alias and constant signature again in its own declaration scope. |
| 5 ordered multimaps | `append_preserves` retains all entries in order. The gate checks the read and insert use the same map and key for atoms, constructors, generic implementations, references and steps. |

The gate inventories 18 declaration updates including the list indexes
and five ordered appends. It checks the key used at each declaration map
insert and distinguishes two test initializers. For spans and bounds,
19 record updates and 25 calls to `noteRes`, `notePat`, `expectedV` and
`recordBound` have paired controls. They include the type log and the
constructor owner and index at each variant literal's path span.
The test identifies a call by module, definition,
helper and ordinal. Each fixture runs the corresponding checker rule with
a clean input and a conflict. For membership, `true in {1}` reaches
`expectedV` with a Boolean probe. Seeding its raw type would fail earlier
in `exprInner`. The test checks the effective lookup or the exact diagnostic.
The gate rejects stale registrations, an unregistered write or table,
a constant replacement for a declaration key, a destructive list update
and either missing control at a paired site. This is a source inventory
and executable check. A theorem about every evaluator read remains open.

Each table selects its own instance or ordinary key. Pattern conflicts
survive both overwrite and first-write retention. A literal can narrow
from its own inferred type to Nat. An implicit selection can have no
positive write at all, so check the intrinsic signature and field owner
before following a recorded declaration. The graph tests give
`self.len()` and `[1].len()` one method span in either order, and give
integer and Boolean binders one pattern span. The distinct-span partners
translate. A constant reads its resolution at the path and its type at the
enclosing expression. A path named `self` uses the receiver after lexical
lookup. Both cases are tested without parser assumptions.

### Proof boundary

The scanner is experimental. A clean scan supplies no translation premise.
[BodyDomains](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyDomains.lean)
computes cardinalities for finite type products and integer ranges.
[BodyValues](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyValues.lean)
tracks checked integer arithmetic, constants, free reads, simple lets,
nonrecursive calls, short-circuiting and unquotable elements. Apply recorded
conversions before discarding a let value or counting elements. A function
returning a local initialized to `-1` at Nat makes a mandatory domain fail
with `OpenEnumeration`. The same function returning `1` succeeds. If only
a cardinality is available, a nested conversion may be unknown. Unknowns propagate
through every evaluated argument and let value. They yield `OpenEnumeration`
when the scan needs an enumeration or a map strategy. A known failure can
still select symbolic maps. The scanner distinguishes `{[1][0]}` from
`{[1][1]}`. It conservatively limits a translatable tuple projection,
including one in an unused let. Full agreement on closed domains, conflicting
writes, recursive retries and the costs of all fallback paths remains
part of translation soundness. Classifying the scanner's refusals does
not prove that every successful scan translates.
The controls sample the tags and do not establish exhaustiveness.

ICR #9 keeps the [observed receiver](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyValues.lean)
separate from lexical bindings. A method installs the receiver, blocks
and branches preserve it, and constants, range bounds and free functions
start without one. A receiver node reads only that slot. A path named
`self` looks up a local first. In the map draw controls the two large
ranges have 1,000 keys and reach `BodyFuel` with either local name.
The small range has 46 keys, while reading the shadowing local gives one.
The controls compare the observed counts with translated closed sets.

For an unreachable tag, prove impossibility from the ordinary checker.
Effect operations, handler discipline, stateless models and unsupported
requests belong to the outer frame. Missing required checker writes,
broken lookup or capture, and unexpected translator failures are proof defects.
There is no catch-all limit.

## Projected census

The [hosted atom run](https://github.com/vrai-lang/vrai/actions/runs/49870988657)
found eight record candidates. All eight have accepted translations in the
[existing inventory](../../research/translation-gaps/README.md). Expect **8/8**
with the general body rule. This includes `asynch_interface.three_data` and
`channel.three_data` (range initialization), `key_value_store.small` and
`kvstore.three_keys` (nested collections and matches), `lost_update.one_proc`
and `lost_update.two_procs` (different atom domains), `tcommit.three_rms`
and `two_phase.three_rms` (guarded calls, sets and variants). Translation observations
motivate this estimate and supply no proof premise.

Estimate **up to 18 more** with the [reviewed constant fragment](https://github.com/vrai-lang/vrai/blob/7cd231d8/docs/research/whole-constants-frame.md)
and assumptions, or **up to 34 more** with general checked constant values
and assumptions. This is a static projection from the 153 previously
exported graphs matched to the 264 inventory identities. Keep the existing
entry order after removing bindings and the assumptions list. Require one
init, one next, path references, no base and no extra requests.

| Disjoint inline group | Candidates | Reviewed values | General values |
| --- | ---: | ---: | ---: |
| Constants first, including after atoms, without assumptions | 44 | 6 | 10 |
| Constants then assumptions | 75 | 11 | 23 |
| Atoms then assumptions without constants | 3 | 1 | 1 |

Of the 119 constant candidates, 82 still have another request and four have
invariants before constraints. Two of the three atom models with assumptions
and no constants also request properties. The narrower column retains integer
literals and sets of atom labels here. General values also cover maps,
comprehensions, nested sets, tuples and variant constructors. The totals
including the eight are **26 or 42**, before recording, frame or limit losses.
They exclude the named and plain-inline groups.

Use the same value induction for declarations. Follow both [Hanoi bounds](../../spock/specs/hanoi.spock#L6)
through `boundExprs` at their defining units with locals and receiver cleared,
preserving the exclusive upper flag, or refuse the bound explicitly. Check
assumptions as closed Boolean blocks and retain their ordered terms in an
extended result. Today's `Records.result` fixes assumptions to the empty list.

Verify on hosted `whole-model-refusals` only. Report each identity once, the
first named limit or frame refusal and the union with prior admissions.
Exercise changed initializer values, stale sites, dropped guards, swapped
arms and lost predicates against the real statements. Include both sides of
each budget boundary and the recursive variant in `ci/tr_refused_cases.txt`.
Run the theorem and axiom audit under `lean-full`.

## First writes in receivers

For an ordinary type slot empty at entry and occupied at exit (`Written u t b z`),
both a value method body at depth `d+2` and a successful action probe at
`d+1` need the same split. The receiver writes it (`ChildWrite`), or the
slot is still empty when argument dispatch begins (`AfterReceiver`).
The latter retains the inferred value, its index bound, progress and the
argument interval. Dispatch may check implementation headers before arguments.
Neither case assumes a translated environment.

The search at `a875f065c` found both schedules in the records proof directory.
`BodyArgumentOrder.Arguments.methodAt` and `BodyProbeInputs.ActionPredicate.methodTrace`
give an actual `exprAt d x none` followed by `Arguments.TraceAt f.span args`
from a valid checker entry. `BodyNameArgument` now exposes that receiver's
`NameSlice` to name preservation and first-write localization. The
`BodyNameField` slice likewise serves both clients. The type proof uses only
the slice's interval. A getter may write a resolution, while its type table
stays unchanged.

The adjacent results have different conclusions. At expr `fd2011adf`,
`BodyQuantMethods.methodReceiver` gives the receiver run alone. At stmt
`61a0f0755`, `BodyStmtSilent.ensure` preserves `monoRes`, which does not
exclude type writes. At records `f4d45856f`, `BodyRecordNegative.actionReceiverVisit`
requires an already successful scan. None supplies the first type writer.
In `BodyEndpointReceiverWrite`, adding the successful action case after the
value case required one application of the existing action schedule, zero
edits to the value proof and no second receiver traversal. The layout gate
exercises both, including a failed probe before a value retry.

At `12045fea2`, the negative probe exposed only a receiver and a frame
at an existential depth. That frame allows implementation registration.
`BodyProbeInputs.ActionPredicate.methodSchedule` now gives both probe
outcomes at the actual depth, including the optional `ensureMonoAt`
interval. `methodSetup` transports the slot frame and index bounds.
The existing positive and negative clients share those two proofs.
Neither needs first-write evidence or translation.

`Written.actionMethod` in `BodyEndpointReceiverWrite` consumes that schedule.
Given a valid entry, a first ordinary write and a successful checker run,
it isolates a receiver, an actual implementation registration, or a value
argument of a selected action. A negative probe excludes the last case.
The extension left `Written.methodReceiver` and `Written.actionReceiver`
unchanged. The new proof obligation was distinguishing lazy registration
from the read-only lookups around it. The layout control erases an endpoint
slot after registration and checks that a cached probe does not recreate it.
Ordinary value dispatch still needs the corresponding distinction for
`pureMethodAt`, which can search implementations on built-in types.

### First writes before and inside call arguments

The two clients need the same ordered argument interval. A method
can first write an ordinary type during implementation registration.
A named call can first write one while resolving a qualified constructor
through an alias. Both need the exact entry and exit of the writing
visit, including when the source span is shared.

The closest existing results in `Whole/Records` have different conclusions.

* At expr `97073a854`, `BodyExprRecording.Below.pureMethod` and
  `Below.selfCall` give `Walks pol k` from the smaller-depth induction,
  `Passive` and `ValueRules`. They do not isolate the writing interval.
* At stmt `08668cd28`, `BodyStmtRoleMethod.methodSteps` uses `Bounds`,
  `Tables` and child `SiteWalk` proofs at three depths to preserve
  pattern observations. It does not distinguish lazy type writes.
* At records `f4d45856f`, `BodyRecordDispatch.ValueDispatch.selfCall`
  gives progress and the final `noteRes` under callable uniqueness,
  a competing action signature and a later checker interval. Neither
  signature assumption is available during an earlier declaration fill.

At `67e396f55`, `BodyArgumentOrder.Arguments.methodAt` gave a receiver
and a `TraceAt`. Its frames permit registration. The strengthened
`methodSchedule` and `namedSchedule` at `d1175f5c9` retain the setup runs,
the ordered arguments and equality of the ordinary type table after
the arguments. The input state needs valid indices. Named calls also
need a valid expected type and exclude the two action predicates.
References and resolutions can still change. The existing trace
clients project from this one traversal.

`BodyEndpointReceiverWrite.Written.arguments` cuts that schedule at
the first occupied slot. `Written.methodInputs` reuses the action
argument proof and keeps the actual `ensureMonoAt` or `pureMethodAt`
run for later descent. With that proof fixed, adding
`BodyEndpointCallWrite.Written.namedInputs` changed zero existing
proofs. It required one new child-window proof for the path head and
no new dispatch cases. The layout controls distinguish cold and cached
extension calls and imported aliases, including the skipped arithmetic
prefix in each unit. Generic calls still need the earlier type argument
and instantiation interval that `PreparedAt` hides.

### Generic call instantiation

At `24ccf86d2`, the common `PreparedAt` result let a client protect
a slot outside the type arguments. It hid the state between qualification
and instantiation. A cache hit still visits every type argument before
looking up the instance.

The neighboring proof modules give useful but different facts.

* At expr `97073a854`, `BodyExprRecording.Below.genericAt` gives
  `Walks pol k (Check.instGenericAt d key ts pos)` under the shallower
  induction, passive and value rules, and `Good k ts`. A first write
  can be inside those type arguments.
* At stmt `08668cd28`, `BodyStmtApartAction.genericParts` gives a clear
  occurrence for each type argument from a clear generic head. The
  existing `Slots` projection in `BodyGenericCall.entered` already
  supplies that implication for protecting a value argument.
* At records `f4d45856f`, `BodyRecordDispatch.ValueDispatch.generic`
  bounds resolution writes under callable uniqueness and an action
  signature. A negative probe can register a value method before
  any resolution is written.

`BodyArgumentOrder.GenericSchedule` keeps the two runs in
`Instantiated` and the subsequent `Schedule`. The value checker and
`BodyProbeInputs.specializedSchedule` supply it from the checker run
and valid entry indices. A probe without a generic struct can also
return immediately with the type table unchanged. A failed lookup
after instantiation has no value visits.

`BodyEndpointCallWrite.Written.genericSchedule` uses the existing
`Written.generic` on instantiation, `Written.arguments` on dispatch and
the same `Written.callArgument` as a named call. Adding the probe client
required one proof covering a missing struct, a non-definition result,
a missing action and a successful dispatch. It required zero edits to
the value client or the shared first-write
proof. The layout gate checks fresh and cached calls with separate
chains in the type argument, declaration field, signature and value
argument. It also checks a variant probe followed by a constructor call.

Next, use the same argument window for direct action calls and lift
the three probe forms through `enabled` and `steps_to`.

### Direct action probes and predicate targets

At whole-bodies `1a4bbc7f2`, the two clients need the same first
write in `Check.actionCallAt`. For `enabled` only the reference
update follows the probe. For `steps_to` the target runs between them
and may revisit an argument slot.

* `BodyStmtProbe.Calls.probeWrite` gives a `CallSite`, signature
  and final resolution write for a successful probe. Reuse its
  direct, generic and method cases.
* On induct-expr `aba407d7e`, `BodyExprRecording.Below.probe` gives
  `Walks pol k (Check.actionCallAt d e)` under the smaller-depth,
  passive, value and source hypotheses. It does not locate a first
  write. On induct-stmt `2eddf32c4`, `BodyStmtApartAction.action`
  gives `Safe r (Check.actionCallAt d e)` given `Values r d` and
  `Clear r.sp (.expr e)`. Here the slot can be inside the probe.
* On induct-records `f4d45856f`, the private
  `BodyRecordDispatch.probeRoot` derives `Saved sc z e.sp` from
  a negative probe and a successful value check in a marked region.
  Neither predicate retries the probe as a value.

`BodyProbeInputs.ActionPredicate.directSchedule` takes valid entry
indices and a completed direct probe. A miss preserves `tyAt`.
A hit supplies `Schedule .direct`, excluding pre-argument writes.
`BodyActionPredicate.enabledWindow` and `stepsWindows` retain the
checker states at the probe exit and the target exit for the existing
occurrence proofs and the new first-write proofs. Reference updates
can change `refs` while preserving `tyAt`.

`BodyEndpointProbeWrite.Written.probeUnder` lifts a write in the
actual probe slice to `ProbeWrite` in the predicate. Adding
`stepsInputs` required no edits to `enabledInputs` or the three
dispatch cases. It cuts at the probe exit and uses the target run
with expected type `some call.state` for a later write. The layout
gate checks a fresh target slot and a target revisiting the probe's
slot. It also rejects an Int target for a Bool
action and checks a negative lookup skips the arguments.

Next, locate first writes in comprehension and quantifier binders.

### First writes in binder scopes

At whole-bodies `3593bb8ea`, a comprehension needs the first write
among domains, filter and result, even though the result comes first
in the source walk. A quantifier needs the same cut with a block in
place of the filter and result. Both use `BinderVisit.Schedule`.

* On induct-quant `4d5a8f26c`, `BodyQuantBinderPath.Path.atDomain`
  recovers a checked prefix, a value-domain run and a `PartSlice`
  for a given binder position. Here the table change must identify
  that position and can occur in a type domain instead.
* On induct-stmt `2eddf32c4`, `BodyStmtOrdinaryStmt.advance_bindersAt`
  gives `Safe k (Check.bindersAt (n+1) a b)` from `Step n` and
  `Good k a`. On induct-expr `aba407d7e`, `BodyExprCache.Safe.binders`
  gives `Retains (Check.binders a b)` for a cached type. Neither
  selects the writing child.
* On induct-records `f4d45856f`, `BodyRecordingDomains.Walks.bindersAt`
  derives `Walks policy k (Check.bindersAt (d+1) bs seq)` from
  passivity, source coverage and domain and pattern walks. It needs
  separate evidence to exclude writes between domain visits.

`BodyBinderOrder.Passage.unchanged` proves equality of ordinary
expression type tables between visits. A protected slot alone cannot
supply that equality. Scope, pattern and local bindings can change.
The shared binding proofs now live in `BodyArgumentEffects`, where
the effect tactic finds `Safe.letPatternAt` by the checker name.
`Step.type` retains valid entry indices for later type descent.
The random outcome and binder prefix proofs supply the stronger
passage from their original runs.

In `BodyEndpointBinderWrite`, `Written.binderSchedule` takes a
`Written u t b z` and a `Schedule b z root xs` to
`BinderInput u t b z root`. It gives either an ordinary child or
annotation via `InputWrite`, or the exact type run with its prefix,
valid entry and occurrence in the walk. The finiteness query cannot
supply a write. The collection and quantifier clients each apply
this proof once. Adding the map client changed neither client nor
the common proof. Its only split is the existing single versus tuple
key schedule. The layout gate checks that only a tuple key receives
a value stamp, filter order, block lets, type and value domains,
and refusal of a sequence domain by a universal quantifier.

Next, locate first writes in tuple, set, sequence and map literals.

### First writes in collection literals

At whole-bodies `65d4b553f`, the existing endpoint proof starts with
an element in the source list. First-write localization instead starts
with an empty slot before the parent check and an occupied slot after
it. Both need the actual checker order, including a set or sequence
whose first item needs context.

* On induct-expr `aba407d7e`, `BodyExprCoverage.Anchored.elements`
  yields `Enclosed rs c d a xs[j]! t` from a position, child run and
  schedule. On induct-records `f4d45856f`,
  `BodyRecordValueSlot.ValueSlot.element` lifts a given tuple child
  slot through its checked prefix. Both already know the child.
* On induct-stmt `1aab549bc`,
  `BodyStmtOrdinaryNodes.advance_sameTypeAt` gives
  `Safe k (Check.sameTypeAt (n+1) a b)` from `Step n` and `Good k a`.
  A protected address does not identify the writing interval.
* On induct-quant `4d5a8f26c`, `BodyQuantCases.LiteralTree.collection`
  yields `Ready (n+1) Φ Γ c e τ` for reached, scanned literal trees.
  A checker-only first write can precede both judgments.

`BodyCollectionSlots.Operand.Elements.order` takes the literal shape,
valid entry indices, a valid expectation and a successful body check.
It gives `∃ ys, xs.Perm ys ∧ Order b ys z`. Context search preserves
the entire state by `BodyExpr.contextState`. The seed itself runs
once and can write. Tuple and map checks reuse `Tuple.order` and
`Map.order`. Empty inputs admit no writing visit.

`EndpointValue.element` now uses that order for all four forms.
`BodyEndpointCollectionWrite.Written.literalInputs` uses the same
order with `Written.ordered` and `StatementSlot.Slice.item` to find
a child with a first write. Adding the map pair conclusion needed
only membership in the flattened row list, with zero changes to the
shared proof. A repeated expression may belong to more than one row.
The layout gate compares inferred and supplied expectations, checks
key and value alternation with a repeated span, and rejects a wrong
second value at its own span.

Next, locate first writes in tuple projections, unary operands,
indices and expression ranges.

### First writes in projections, unary operands, indices and ranges

At whole-bodies `8bde67a04`, a successful body check can record an
operand even when the scanner treats the expression as a literal.
The first-write proof needs the checker exit, while name descent
needs an actual child visit when a scanner edge exists.

* On induct-expr `aba407d7e`, the local import `BodyExprProjection`
  already supplies `componentRun` (base visit through the body exit)
  and `indexRun` (base, domain and key visit through that exit).
  `BodyExprOperands.negativeRun` gives `Negative d b x v`, which
  forgets the exit state.
* On induct-stmt `1aab549bc`, `BodyStmtDefinitionSites.DefinitionSites.single`
  gives `DefinitionSites c b mid x` given a parent visit and body.
  On induct-records `f4d45856f`, `BodyRecordValueSlot.ValueSlot.component`
  lifts an existing operand slot into a projection. Neither locates
  the first writer.
* On induct-quant `4d5a8f26c`, `BodyQuant.rangeValue` proves a range
  translation given both translated endpoints. Here neither endpoint
  has a translation yet.

`BodySingleSlots.Operand.Single.schedule` gives a full operand visit
ending at the body exit or an unchanged state for a negated literal.
`Single.visit` excludes that alternative by syntax. The new
`Written.singleInput` excludes it by the changed slot alone.
`BodyReplaySlice.Slice.single` supplies the same interval for that
proof and `ChildVisit.single`.

`BodyOperandSlots.Operand.rangeVisits` recovers two consecutive Int
visits from the body run alone. It replaces five local inversions.
`BodyEndpointChainWrite.Written.joined` now takes a `Pair l r e`
instead of fixing a binary operator. Given valid indices, good
expectations and a first write, it returns `ChildWrite` for one
side. After applying it to indices, adding both range forms needed
only the endpoint visits and Int validity, with no edits to the
index proof or the shared cut. The layout controls check recording
order, skipped prefixes, the Boolean map key and the i8 lower bound.

Next, locate first writes in logical chains and membership checks.

### First writes in logical chains and membership

At whole-bodies `3804edd67`, pair inference and membership can
check the right operand first. Membership can also keep just the
intrinsic check of a fixed-width element. Neither case requires a
translated environment.

* On induct-expr `aba407d7e`, `BodyExprCoverage.MemberOrder.stages`
  recovers the two orders and the intrinsic probe from a member
  trace. The local `BodyReplayMember.MemberOrder.checked` already
  gives `MemberOrder l r b z` from valid entry indices and a body
  run, with good expectations at each actual entry.
* On induct-quant `4d5a8f26c`, `BodyQuantProbe.ProbeOrder` indexes
  the literal probe and inferred and known domains by both values
  and the domain expectation. First writes need only the intervals.
* On induct-stmt `8abf55e1e`, `BodyStmtDefinitionSites.DefinitionSites.logical`
  gives two Bool visits for implication or an unflattened left side.
  The local `BodyExprOperands.logicRun` also covers flattened chains.
  On induct-records `f4d45856f`, no matching membership or logical
  schedule occurs in the record modules.

`BodyEndpointChainWrite.Written.orderedPair` takes a source pair
in either order, two consecutive `ValueRun` intervals with good
expectations, valid indices and a first write. It returns a
`ChildWrite` in one interval. The shared checker state between the
visits determines the side. After converting ordinary pair inference,
membership needed no changes to that cut. The context query leaves
the state unchanged by `BodyExpr.contextState`. The literal case
uses the intrinsic visit directly when the checker keeps it.

`Written.logical` uses `BodyReplaySpine.Spine.logical` and the same
`Written.spine` as arithmetic, with zero edits to either proof.
The position permits a skipped left prefix only for conjunction
and disjunction. Layout controls check both subtrees, all three
logical operators, both membership orders, Int and u8 literal sets,
and rejection at the first out-of-range literal.

Next, combine the operator cases into exhaustive binary descent.

### Exhaustive binary descent

At whole-bodies `13f01a1b7`, the first-write proofs cover individual
operator families. The expression induction needs a smaller child at
the actual checker exit. A declaration may supply just the body
run, while an operand supplies a full or intrinsic `ValueRun`.

* On induct-stmt `4c86c0085`, `BodyStmtDefinition.ProductDefinition.binary`
  builds the parent from definitions of both operands. Here the
  parent check supplies the evidence for one operand.
* On induct-expr `aba407d7e`, `BodyExprConstantArithmetic.ConstantNumber.binary`
  gives both numeric children from a constant layout and arithmetic
  operator. On induct-quant `4d5a8f26c`, `BodyQuantArithmetic.ChainInputs`
  indexes an arithmetic spine by its accumulator and translated
  environment. Neither is available at the first type write.
* On induct-records `f4d45856f`, `BodyRecordModel.temporalBinary`
  preserves `ModelInputs` across a temporal check. Ordinary expression
  checking also has reverse visits and intrinsic probes.

`BodyEndpointChainWrite.Written.binary` uses the existing
`BodyValueDescent.ValueRecording.Paired.binary` classification after
separating membership. Given a successful body check, valid entry
indices, a good expectation and an empty-to-occupied slot, it yields
`∃ x, Position (Flattens op) op l r x ∧ ChildWrite u t b z e x`.
Adding membership and direct comparisons required no changes to
the chain proofs or the classification. `BodyReplaySpine.Position.smaller`
proves strict source size decrease even across a left fold that
keeps its checker depth.

`Written.binaryValue` applies that result at both full and intrinsic
exits. It returns the wrapper's actual `RootWrite` or a smaller
operand with the slice extended through the wrapper by
`ChildWrite.finish`. The layout gate checks all 21 operators at
all three exits and rejects xor on Int operands.

Next, distinguish scalar leaves from ordinary and generic path
lookups that can enter declaration types.

### Scalar leaves and standalone paths

At whole-bodies `1125d745a`, shorthand fields already used
`Written.pathLookup` and record headers used `Written.generic`.
A standalone path also has a wrapper that records its own type.

* On induct-expr `aba407d7e`, `BodyExprPaths.pathRun` and
  `genericRun` expose the lookup and instantiation runs. The latter
  starts with a present member. Here the path may have no member
  and the proof needs the first change of an ordinary type slot.
* On induct-records `f4d45856f`, `BodyRecordNullary.genericRun`
  keeps the constructor resolution in `NullaryRun` and drops the
  instantiation interval. On induct-stmt `4c86c0085`,
  `BodyStmtSubst.genericRun` starts with a type expression.
* On induct-quant `4d5a8f26c`, `BodyQuantCases.LiteralReturn.receiver`
  identifies the receiver type. The scalar case needs equality of
  the entry and exit tables even when the receiver type is unknown.

In `BodyEndpointRecordWrite`, `Written.pathInputs` reuses both
lookup proofs for `PathVisit.Form`. A body write at depth `d+1`
gives `Source u t r d`. Both forms use the same frame for
`noteRes`. For seven scalar forms `ScalarLeaf.unchanged` gives
`z.tyAt = b.tyAt`, so `Written.scalar` locates any first write
in the full or intrinsic check at the wrapper.

The layout controls separate the path and wrapper spans, check
cold and cached constant and variant paths, and reject a bare
constructor that requires a payload. The generic cache hit checks
the argument again and skips the declaration. All seven scalar
forms leave the body table empty and record one wrapper type.

Next, exclude the non-value forms from successful expression
checks and assemble the expression dispatch.

### F0029 pause and #440 resume point

The proof head on `codex/whole-bodies` is `6c17a694b`. The commit
containing this note is the parked head and changes only this log.
The last READY milestone was `adc383abd` for `selectedCases`.
The 32 subsequent proof commits through the dispatch are unreviewed.
Resume only after the F0029 architecture decision.

`BodyEndpointDispatchWrite.declarationFirstWrite` takes the checker
phases, selected roots and an occupied ordinary type slot after
declarations. It gives a real full expression check at depth `d+3`
with valid entry indices, a valid expectation and `FirstWrite`.
`Written.firstWrite` also accepts intrinsic probes. `Written.bodyWrite`
dispatches every expression constructor before the wrapper stamp.
It preserves the distinction between operand visits, type visits,
lazy registration, fallback lookup and final conditional stamps.
A guarded match can be checked in an earlier declaration even though
the scanner refuses it as a selected value. `Written.guardedInputs`
keeps the actual guard or result check, scrutinee or pattern alias.
It does not yet supply a full sibling-preservation slice.

The shared providers are `BodyValueArms.loop` and
`BodyArmSlots.ValueArms.inferRun` for plain and guarded matches,
and `BodyValueDescent.ValueRecording.callBodyForm` for full and
body-only calls. The latter requires a successful body check and
exclusion of the two action predicates. The former proves that
inference leaves state unchanged and returns an index from the input.
On induct-expr `aba407d7e`, induct-stmt `97898726c`, induct-quant
`4d5a8f26c` and induct-records `f4d45856f`,
`BodyExprRecording.guardedMatchOperands` proves a preservation
judgment given an induction hypothesis and recording policy.
It does not expose the visit at which an empty slot was filled.

The remaining inputs to `BodyLayout.families` on this branch are

1. `BodyLayout.Remaining` for computed range endpoints. If continuing
   this proof, next descend recursively from `declarationFirstWrite`
   to a source occurrence. Close lazy registration and fallback
   writes, lift nested visits and exclude earlier writes to skipped
   arithmetic prefixes by occurrence uniqueness. Connect that
   absence to `IntegerVisit.chain`, then finish the other computed
   endpoints. The dispatch alone does not prove their translation.
2. `BodySound.Expressions` for reached expression cases and negative
   action probes, including the expression, record and quantified
   child proofs from the family lanes.
3. `BodySound.Remainder` via `BodyStmt.remainder`, which needs
   `LetLookups`, `RhsChildren`, `ActionLetChildren` and
   `PendingChildren`. The guard composition already uses Expressions.
   Assemble `checkedSound` and its completeness corollary only after
   those providers are connected. Public statement review is separate.

If elaboration emits typed evidence, retain checked root selection,
the source witnesses for limits, layout construction, the scope and
continuation invariants of Reached, and the translation lemmas for
each construct. Have the checker supply the declaration owner and
substitution, occurrence, original and expected types, conversions,
resolution, pattern decision and ordered child evidence. Mark folded
operands and unwritten prefixes explicitly. Reuse the first-write
controls to check correspondence with the old checker. Direct evidence
could replace the inverse search through checker state and repeated
slot-survival proofs, provided it accounts for declaration visits and
the translator consumes the same observations.

Focused Lean 4.37 checks passed through the lane runner for the
changed modules and both scripts. The layout script matched 75
markers and 1,451 axiom reports. The visit script matched 83 markers
and 1,043 reports. No full build or new review was requested.
