# Quantifiers and sets, #440

## Parked after checkpoint 247, #538

The review range for boola3 starts after `e30862917` and includes
cp246 (`9fd716f04`) and cp247 (`affb52a04`). The focused Lean checks
verified 228 integration axiom reports at cp247.

Resume with cp248 in `BodyQuantFinite.lean`. Add a record case to
`Listed.Quotable` carrying the final struct declaration and a
recursive proof for each field type in declaration order. In
`Quotable.enumeration`, use `Values.record` for the column and
`Values.domain (.record same decl)` for the domain. In
`Quotable.inputs`, use `nominalInputs` with the recorded declaration.
Exercise this through `typedShadowChildren` in
`WholeBodyQuantSoundTest.lean` with an unannotated first let over
`Option<Set<Row>>`. The existing Boolean and optional Boolean fields
give six rows, so expect 65 alternatives including the absent option.

Open obligations include this record integration, closed quotation
and distinctness for variant payloads and tags, and `Listed.Endpoint`
for computed bounds. `Values.domain` still needs the corresponding
`Values` proof for a variant. The general `soundOfChildren` proof
still requires `BodyLayout.Remaining`, `ExpressionInputs`,
`BodyStmt.RhsChildren`, `BindingInputs` and `ActionInputs`.

## Checkpoint 247, turn the recorded declaration into a closed domain

`Listed.Values.domain` uses the same one-step dispatch for tuples,
options and checked nominal records or variants. Nominal dispatch
requires the declaration observed by both the scan and translation.
The empty record exhausts at one step and contributes one value at
two. The integration audit verified 228 reports.

## Checkpoint 246, reuse the tuple column for a nominal record

`Listed.recordAsTuple` establishes the shared layout, scan and
translation at the declaration in the final state. The existing
count proof and `Listed.Values.record` both use this equality. The
controls check the unit record and all six alternatives of a Boolean
and optional Boolean record. The integration audit verified 226
reports. Incorporating records as closed collection elements remains
open.

## Checkpoint 245, use tuple domains inside closed collections

`Listed.Values.structuralDomain` handles both tuple and option
dispatch. A `Quotable.tuple` now supplies direct and listed inputs
beneath collections. The selected first-let control shadows the
binder after enumerating an optional set of Boolean and atom pairs.
It checks two alternatives for no labels and 65 for three labels.
The integration audit verified 223 reports.

Open inputs include `Listed.Endpoint` for computed bounds, closed
nominal record and variant quotation inside collections and the
`soundOfChildren` premises `BodyLayout.Remaining`, `ExpressionInputs`,
`BodyStmt.RhsChildren`, `BindingInputs` and `ActionInputs`.

## Checkpoint 244, derive tuple columns from the checked product scan

`Listed.ProductColumns.ofScan` recovers each child column in
translator order with its own endpoint visits. `Listed.Values.tuple`
uses the existing size guard and shares `Listed.tupleTerms` with the
count proof. Controls cover the unit term, an arbitrary singleton
and the six distinct Boolean and optional Boolean pairs at fuel five.
The same pair reports `bodyFuel` at four. The integration audit
verified 221 reports.

## Checkpoint 243, prove that packed rows form a closed column

`Listed.ProductColumns.pack` turns the checked field columns into
the exact output of the tuple row traversal. It preserves evaluation,
distinctness and quotation. The control distinguishes the one unit
tuple from a product whose final field is empty, independently of
the first column's length. The integration audit verified 215 reports.

## Checkpoint 242, pack product rows in the translator’s field order

`Listed.singleRows` keeps the field itself. `Listed.prependRows`
adds a field to each nonempty tail with the first column outermost,
without asking for a size check on the tail. A three-field control
checks the exact order and association of four terms at Boolean,
integer and atom layouts. The integration audit verified 213 reports.

## Checkpoint 241, preserve evaluation and distinctness in product order

`Listed.Column.pair` combines columns with the first field as the
outer loop. A control uses the actual Boolean and optional Boolean
translations, produces six distinct pairs and counts 64 subsets.
The integration audit verified 210 reports. Connecting the product
to the rows of `tyVals` for arbitrary tuples remains open.

## Checkpoint 240, derive closed domains with optional elements and keys

`Listed.Quotable.enumeration` proves the domain and the column
together. Collections use child domains, and options use child
columns. The selected, shadowed map initializer now includes an
optional Boolean key inside an optional map, with 28 alternatives.
The analogous set of optional atoms inside an option has three
alternatives at zero labels and 17 at three labels. The integration
audit verified 207 reports.

Open inputs include `Listed.Endpoint` for computed bounds, closed
product and nominal sum quotation as collection elements and the
general `soundOfChildren` premises `BodyLayout.Remaining`,
`ExpressionInputs`, `BodyStmt.RhsChildren`, `BindingInputs` and
`ActionInputs`.

## Checkpoint 239, recover the option child scan and product bound

`Listed.optionScan` extracts the two dispatches, child scan,
product guard and capped sum. Both `ListedValues.option` and the
stronger `Listed.Values.option` consume it. The controls reject an
oversized child and show that a doubly optional Boolean column
retains four distinct values after canonicalization. The integration
audit verified 204 reports.

## Checkpoint 238, identify the two translated option branches

`Listed.optionTerms` proves the absent term and all present terms
in constructor order from the actual child translation and the
single-column product bound. The controls check exact outputs for
an empty atom declaration and for both Boolean payloads. The
integration audit verified 200 reports.

## Checkpoint 237, keep the column emitted by tyVals

For Boolean, atom, range, set and map types, `Listed.Domain.values`
connects the successful scan and domain to the exact terms returned
by `tyVals`. `Values.listed` recovers the existing size result.
`emptyAtomColumn` checks that a zero-label declaration returns no
terms. The integration audit verified 197 reports.

## Checkpoint 236, preserve optional values when taking subsets

`Listed.Column` tracks evaluation, distinct results and quotation
before set canonicalization. Adding the absent constructor and
tagging the payloads preserves these properties. `optionalSubsets`
counts the resulting powerset for any closed element domain,
including the empty one. Connecting these columns to the option
branches emitted by `tyVals` remains open. The integration audit
verified 193 reports.

## Checkpoint 235, check nested projections through a shadowing binder

The predicate's first unannotated let now exercises an optional
Boolean map with range values, followed by a Boolean binder of the
same name. The executable control checks the saved plain integers
1 and 7 for the range ending before 8 and counts 65 alternatives.
`rangeMapUnionChildren` derives the checked union at that shape from
selection, layout and the recorded slots. The integration audit
verified 189 reports.

Open inputs include `Listed.Endpoint` for computed bounds and
closed quotation for listed products or nominal sums used as
collection elements. The general result still assumes
`BodyLayout.Remaining`, `ExpressionInputs`, `BodyStmt.RhsChildren`,
`BindingInputs` and `ActionInputs`.

## Checkpoint 234, integrate nested domain proofs into projection fields

Moved `ListedField` and its induction to `BodyQuantFinite` so the
new `quotable` case can use the domain lemmas. The existing names
and theorem signatures are unchanged. Import `BodyQuantFinite` or
`BodyQuantSound` for this induction. `ProjectionType.inputs` now
accepts these fields under tuples, options, records and variants.
The controls build a domain from one scan of a collection product
and discharge the projection premise for a variant carrying a map
between atoms. The integration audit verified 187 reports.

## Checkpoint 233, carry quotable domains through sets and maps

A `Listed.Quotable` proof uses the final atom declarations and
recorded literal bounds. Induction gives both listed values and
direct typed inputs for the same shape, including the extra
translation beneath each generated key variable. `rangeMapInputs`
uses this for set keys and range values. The integration audit
verified 185 reports.

## Checkpoint 232, reuse saved integer bounds at a projection

`Listed.LiteralBound` records an actual integer payload and its plain
annotation at the bound owner and unit. In another binder scope the
same final state reproduces those reads. This gives both the ordinary
`EndpointInput` and the `Listed.Endpoint` used for closed enumeration.
The upper adjustment cannot be used on the lower side. The integration
audit verified 181 reports, including both uses beneath a key variable.

## Checkpoint 231, reuse atom domains under generated key variables

`Listed.Domain.atoms` lifts the declaration's label count and final
atom base into an ordered, quotable domain. The direct and nested
proofs share `atomLayout` and `Listed.orderedAtoms`. The selected
optional map from Hue to Hue has two alternatives with zero labels
and 65 with three labels. The integration audit verified 177 reports.

## Checkpoint 230, derive listed ranges from the two bound visits

`Listed.Domain.range` extracts both targets with their own fuel and
uses the upper adjustment only on the high side. `Endpoint.literal`
recovers three dispatches, checked width and the raw integer from the
visit and successful observation at a plain recorded literal.
`nestedLiteralRange` uses these facts inside an option. A selected
predicate with the exclusive end 8 enumerates eight alternatives,
including the absent option. The integration audit verified 175
reports.

Computed bounds still need `Listed.Endpoint`, including evaluation
agreement. General field recursion needs closed element proofs for
the remaining shapes. `soundOfChildren` retains `BodyLayout.Remaining`,
`ExpressionInputs`, `BodyStmt.RhsChildren`, `BindingInputs` and
`ActionInputs`.

## Checkpoint 229, quote closed intervals at signed integer limits

`Listed.Integer.range` proves every generated element stays in the
checked integer range. `Listed.Integer.exclusive` covers literal
folding, subtraction and the empty interval emitted when the raw
upper bound is the least signed 64-bit integer. `belowMinimum`
checks that quotation at this boundary returns the empty list for
any checked lower bound. The integration audit verified 172 reports.

## Checkpoint 228, derive listed maps at the scanner budget

The domain lemma uses the key and value scans at their exact
remaining fuel. It reuses the value scan in the key-set scope and
applies the capped power law to that evaluation. A selected predicate
enumerates all 26 alternatives of an optional Boolean map to Boolean
sets. `nestedBooleanMap` derives the corresponding listed input
without hypotheses on the translations. The integration audit
verified 167 reports.

## Checkpoint 227, evaluate the partial-map union

The comprehension over the powerset evaluates a total-map set for
each sublist. `Listed.Enumerates.maps` proves that flattening and
canonicalizing these sets produces precisely `Listed.partialMaps`.
Only the value expression inside the generated scope supplies the
values. `listedSetMaps` counts the resulting quoted maps when the
value domain is itself a powerset. The integration audit verified
165 reports.

## Checkpoint 226, quote partial maps without losing entries

The evaluator updates the quoted tail at a strictly smaller key.
The filter drops no entries and sorting preserves their order.
`Listed.quotePartialMap` therefore needs only the ordered key
domain and the two child quotation proofs. `repeatedSetValue`
re-evaluates two Boolean keys carrying the same set in an extended
environment. The integration audit verified 163 reports.

## Checkpoint 225, count partial maps by their exact domain

Each sublist of the ordered keys selects a disjoint group of
`mapRows`. The row entries recover that sublist, so canonicalization
keeps all the rows. `Listed.partialMapsCount` gives the exact count
before saturation. The controls exclude reversed Boolean keys and
show that an empty value type leaves just the empty map. Relating
this enumeration to the evaluated union and quoting its rows remain
open. The integration audit verified 161 reports.

## Checkpoint 224, derive listed sets from the element domain

The two dispatches in `Listed.Domain.set` leave exactly the element
scan. Literal subsets and the symbolic powerset yield the same
quotable values and capped count. `nestedBooleanSets` applies the
result twice inside an option. A selected predicate enumerates the
17 alternatives and translates under a shadowing second binder.
The integration audit verified 157 reports.

## Checkpoint 223, equate literal and symbolic powerset evaluation

The translator materializes sublists in a different order from the
evaluator. `Listed.canonicalSubsets` relates them by membership and
`Listed.powerCount` uses uniqueness to obtain the exact count.
Both strategies now preserve evaluation and quotation of every subset.
`twiceListed` composes them and counts the quoted sets of sets.
The integration audit verified 155 reports against the cached checker.

## Checkpoint 222, reuse closed domain evaluation inside listed fields

The new `BodyQuantFinite` module tracks ordered values, the result of
evaluating a domain and the ability to quote and re-evaluate each
element under a new environment. `Listed.Domain.listed` uses the equal
dispatch costs for a set, map or range field to derive `ListedValues`
from that evidence. Its domain premise is still to be proved for
these constructors. The Boolean base and a quoted set after a variable
extension exercise the invariant. The integration audit verified 151
reports.

## Checkpoint 221, preserve saturated powers for set and map fields

`Listed.capPower` derives the scanner's bounded power from equality
of the capped child sizes. Once the base is at least two, every
exponent from thirteen onward exceeds the product limit. The zero
and one bases retain the untruncated exponent, including the empty
key case. Controls check the length of the translator's sublist
enumeration and the partial-map count with an extra choice to omit
each key. The integration audit verified 147 reports. Evaluating
and quoting these collection fields remains open.

## Checkpoint 220, check atom probes under the union temporary

`atomOuterCount` transfers the exact label count into the quote
environment of an outer probe. An empty atom type already succeeds
at fuel one. The selected predicate checks now quote under the
`mapDomain` temporary and run the full translation with a shadowing
literal binder. With zero and three atom labels the direct probe
returns zero and three values. The optional pair has one and seven
values. Both pattern recordings are checked. The integration audit
verified 144 reports.

The public `ResumingReads` and `firstLetReads` in `BodyQuantDomainWant`
are available to the statement family. Their signatures are unchanged.

Open work includes `ListedValues` for ranges and nested set and map
fields, general computed `EndpointInput`, the remaining
`ProjectionInputs.body` cases and the general `ExpressionInputs`,
`BindingInputs` and `ActionInputs` of `soundOfChildren`. Pattern replay
across declarations awaits the shared #440 change.

## Checkpoint 219, supply projection inputs from recorded atom types

The local shape judgments now cover Boolean and atom leaves. They
are named `ListedField` and `ProjectionType` (formerly `BooleanField`
and `BooleanCollection`). The same declaration supplies `atomInputs`
at a direct leaf and `ListedValues.atoms` under a product or sum.
The map control now derives its key and both value inputs from the
shape proof. A second control reads the pattern type of an optional
Boolean and atom pair. The integration audit verified 142 reports.

## Checkpoint 218, count nested atom fields at their scanned allowance

`ListedValues.atoms` joins the final atom declaration to the scanner's
count and the translator's quoted values. Direct and nested binders now
share the atom layout proof. The controls place an atom inside an
optional pair and establish that with only one dispatch both scan and
translation fail for lack of fuel. The integration audit verified 141
reports.

## Checkpoint 217, preserve atom indices through closed enumeration

`Listed.closedAtoms` uses `IR.canonSet_inc` at each set insertion.
Strictly increasing atom indices survive both evaluation and quotation
at an arbitrary base, including an empty list. `twoAtomValues` runs
both translator dispatches at the minimum allowance of two and
recovers the exact two indices in order. The integration audit
verified 138 reports.

## Checkpoint 216, supply direct atom domain inputs

A successful size scan rules out both insufficient dispatch budgets.
`atomInputs` uses the final atom declaration and layout to produce
the direct domain at any remaining allowance. The proof needs no
comparison of constructor tables. `scannedAtomMap` exercises the
rule at a map key and in both value contexts. The integration audit
verified 134 reports. A listed atom field still needs the closed-set
evaluation and quotation count.

## Checkpoint 215, use checked nominal fields in selected binders

Each nominal edge in `BooleanField` now uses the declaration at its
type ID in the final checked state. `BooleanField.inputs` composes
records and variants with options and tuples. The selected projection
proofs recover the common checker state and absence of opaque types
from the reached path. They do not transport a constructor name lookup
across declarations.

The selected first-let controls check the recorded row and tag payloads
and a later literal binder shadowing the typed one. The probe declines
both nominal types without exhaustion. Listed enumeration produces six
rows and seven tagged values, and both models translate. The integration
audit verified 132 reports.

Open work includes `ListedValues` for atoms, ranges and nested set
and map fields, general computed `EndpointInput`, the remaining
`ProjectionInputs.body` cases and the general `ExpressionInputs`,
`BindingInputs` and `ActionInputs` needed by `soundOfChildren`.

## Checkpoint 214, dispatch a scanned nominal binder to listed values

`nominalInputs` relates the type-domain dispatches through the
declaration in the shared checker state. It spends one unit before
the listed-value call and passes on the scan's count and visits.
`scannedNominalVariant` uses this rule to translate a variant of a
record with different scanner and caller contexts. The integration
audit verified 130 reports.

## Checkpoint 213, translate nominal variant values from the checked layout

`ListedValues.variant` uses the shared payload layout theorem to
recover all constructor indices and field layouts from the final
declaration. The scanner's two dispatches pay for the corresponding
calls to `tyVals` and `variantVals`. The control composes a nullary
tag with a second tag carrying a nominal Boolean and optional Boolean
record. The integration audit verified 128 reports.

## Checkpoint 212, enumerate constructor suffixes at their original indices

`Listed.branches` walks the constructor list in the scanner's order,
using the field product and payload injection of each constructor.
The index advances by one and the count by the field product.
`variantSuffix` starts after a Boolean constructor. With index one
and two values already counted, a nullary constructor and a pair of
Booleans contribute five more values. This control supplies the
scan directly and has no assumptions about translated fields.
The integration audit verified 126 reports.

## Checkpoint 211, reuse tuple enumeration for nominal records

`ListedValues.record` reads one struct declaration in the shared
checker state. Both the scan and the translator use its field types
in declaration order. The proof reduces their computations to the
tuple case and keeps every nested endpoint allowance. The control
uses a Boolean field followed by an optional Boolean field and
derives the absence of opaque types from the model check. The
integration audit verified 124 reports.

## Checkpoint 210, translate option payloads in selected projections

`Listed.branchValues` reuses the record lane's payload and injection
proofs at a constructor index. `ListedValues.option` accounts for both
the empty constructor and its singleton-field sibling. `BooleanField`
allows arbitrary nesting of Boolean, tuple and option fields. The
checked layout now flows into `BooleanCollection.inputs` for these
fields, including the nested value under a map key temporary.

`listedUnionChildren` uses an option of Boolean pairs and a shadowing
literal binder. The selected predicate controls checked 3 values for
an option of Booleans, 5 for an option of pairs and 8 for a nested
tuple. All three translated after direct probe refusal. The integration
audit verified 122 reports.

Still open are nominal struct and variant enumeration, closed
enumeration of other field types, `EndpointInput` beyond the paired
trees (including coercion reads), and the general body translation
in `ProjectionInputs.body`.

## Checkpoint 209, translate listed tuples from counted fields

`Counted.next` splits successful sizing and endpoint visits for
each field. `Listed.rows` checks the exact translator product
against the saturated scan, including a zero column after an
oversized prefix. `ListedValues.tuple` then builds the record terms
at the checked layout. `listedTupleDomain` translates a nested
Boolean tuple directly from the scan. The corresponding selected
predicate translated even though its separate enumeration probe
refused the listed type. The integration audit verified 118 reports.

## Checkpoint 208, translate computed arithmetic trees at scan fuel

`ArithmeticTree.value` translates arbitrary nesting of addition,
multiplication, division and remainder when the checker uses pairs.
`arithmeticInput` supplies `EndpointInput` from the stored root and
the coercion reads. The selected first-let control checks a typed
range from 1 through 1 + 2 * 3 followed by a shadowing binder. It
recovers both generated keys, checks the two bounds and enumerates
seven integers. Flattened prefixes, subtraction and other computed
expressions still have separate obligations. The audits verified
714 quantifier reports, 53 markers and 110 integration reports.

## Checkpoint 207, keep integer evidence in pair inference order

`integerPair` matches the scalar proof to the actual exit of
`pairAt`. The second operand inherits the first operand's indices
and the first operand retains the second operand's type trail.
`EndpointInteger.widths` uses the two expected-site checks before
recovering the value scans. `deferredOperandVisits` exercises a
literal on the left and a product on the right. The quantifier
audit verified 711 reports and 53 markers.

## Checkpoint 206, read computed integer endpoints from the saved interval

`computedInput` uses #440's `endpointRun` to match the stored
expression with its original integer check. `EndpointInteger.ordinary`
applies `EndpointRegion.agreement` at a clean site. Both an unchanged
type and narrowing to Nat give the integer layout. `storedNegative`
therefore needs only the hit, the checked model, the shared state and
the outer coercion read. Folded exclusive literals are outside this
inverse. The quantifier audit verified 707 reports and 53 markers.

## Checkpoint 205, use both probes in selected predicate initializers

`checkedProjectionInputs` now handles named binders mixing literal
sets with typed domains built from Booleans, sets and maps.
`BinderScan.recorded` identifies the checked pattern type in the
scanner's context. `BooleanCollection.inputs` supplies the recursive
`TypedInputs` for that type, including a map's value under the
temporary for its keys. `UnionScan.probeAt` discharges the probe
from the first translation for a typed binder and from the scan
for a closed expression binder. Only the latter can need a free
mapDomain slot.

`mixedUnionChildren` uses a recorded map type followed by a
shadowing Boolean binder. It recovers the completed binder prefix
without assuming a probe budget. In the executable controls the
outer probes produced two Booleans and 25 partial maps from
Booleans to sets of Booleans. A listed option refused enumeration
without exhausting fuel and the whole model translated. That last
control exercises the fallback only. General listed-value translation,
computed endpoints and `ProjectionInputs.body` remain open.
The integration audit verified 110 reports.

## Checkpoint 204, combine both probe paths at a union prefix

`UnionScan.probeAt` fills the budget and preservation part
of `UnionInputs`. It requests a free mapDomain slot only after
a nonfinal expression binder successfully enumerates its closed
element type. `refusedUnionProbe` uses a failed enumeration to
discharge this condition and proves that the failure was not
exhaustion. The integration audit verified 107 reports after the
first-let correction.

## Checkpoint 203, read the typed probe from binderDom

`typedBinderProbe` extracts the actual `typeDom` call
from the translated binder. Its budget suffices for the later
probe. The union leaves the environment unchanged for every
suffix. `typedOuterStep` runs the outer binder with only the
ordinary extended environment at its continuation, without
a temporary freshness or fuel premise. The quantifier audit
verified 702 reports and all 53 gate markers.

## Checkpoint 202, derive typed probe fuel from the original domain

`typedProbeBudget` starts with a successful `typeDom`.
For an unlisted type the inner `tyDom` has two fewer steps
than the probe, so `Fuel.domain` applies. Options, tuples
and nominal definitions dispatch directly at the probe.
`raisedRangeProbe` needs only the original two endpoint
visits. `listedProbeFallback` checks that the translator
selects the symbolic union for a tuple. The quantifier audit
verified 700 reports and all 53 gate markers.

## Checkpoint 201, lift completed domain probes to larger budgets

`Fuel.domain` projects the existing adjacent-budget induction
for `tyDom`. Only a completed call can be lifted. A refusal stays
the same refusal, so a retry can still choose the symbolic union.
`raisedProbe` checks both a nested powerset and an option at
larger budgets. The quantifier audit verified 697 reports and
all 53 gate markers.

## Review correction for checkpoints 191 through 200

The old set-comprehension controls asked the checker for a Boolean
or nominal state result. A set cannot satisfy either expectation.
The axiom audits at those checkpoints checked dependencies only.

`checkedProjectionInputs` starts with a requested predicate, its
state binding, and a first unannotated let. `firstLetOccurrence`
recovers the committed initializer at `checkDepth-1` with expectation
`none`. The recording proof protects both destination lookups
through the rest of that block. The block scan clears locals and
the receiver, so the proof transfers the literal domain scan and
keeps the actual scope for pattern reads and binding writes.

The theorem supplies `UnionInputs` and `UnionChildren` at the
initializer's budget. It follows the successful binder run to a
`UnionPrefix` with no binders left. The controls start from
`BodySound.Selected`, predicate membership, the state layout and
the first statement's syntax. One projects `x` over a singleton
Boolean set. The other binds `x` again at a second source location.

The two executable controls in `WholeBodyQuantSoundTest` passed
request selection, the limit scan and translation of both the
initializer and the whole model. Both rejected the two former
expectations and inferred a Boolean set without a hint. The
integration audit verified 105 reports. Filter and projection
translation in `ProjectionInputs.body` remains open.

## Checkpoint 200, supply named literal inputs throughout a set comprehension

`namedProjectionInputs` supplies `UnionInputs` for all named
literal sets in the first unannotated predicate let. It recovers the domain,
pattern and probe obligations at each prefix from the reached
expression and union scan. It still asks for mapDomain freshness
at the root if the list can have a nonfinal step. The filter and
projection themselves remain separate translation obligations.
`shadowingUnionChildren` uses the result with a second occurrence
of the same name. The integration audit verified 99 reports.

## Checkpoint 199, transport a free slot through named union binders

`UnionPrefix.namedSpace` follows the actual translator steps.
Named binders install source variables and preserve the temporary
depth, even when they shadow earlier names. `middleUnionSpace`
applies this fact to `unionPreserves` in the middle of three
identical binders. The only freshness input is at the root of
the prefix. The integration audit verified 97 reports.

## Checkpoint 198, pay for expression probes from the translated prefix

`UnionScan.expressionProbe` matches the type from `binderDom`
to the size scan by the actual `UnionPrefix`. Changes to locals
and temporary depth preserve this lookup and closedness. It
supplies `ProbeBudget` for a nonfinal expression binder, including
after an arbitrary prefix. `paidUnionStep` derives nonexhaustion
in that scope. The integration audit verified 95 reports.

## Checkpoint 197, recover the nonfinal probe at its exact index

The private domain scan induction now retains the extra `.tyDom`
size result alongside the existing `BinderScan`. The public
`unionSizeAtPrefix` projects it for a nonfinal, closed expression
domain. `middleProbeExhausted` repeats the same binder twice
before the final binder. The first probe would have five units
but the second has only four. That precludes a successful scan.
The quantifier audit verified 695 reports and all 53 gate markers.

## Checkpoint 196, bound the extra union probe from the size scan

`scannedClosedCost` follows the direct `.tyDom` size scan.
A powerset spends an additional dispatch before recursion on
its element. This bound is independent of the computed count.
`nestedProbeScan` excludes every count at fuel four for a set
of sets of Booleans. At five it derives nonexhaustion from the
successful scan with count sixteen. The quantifier audit verified
693 reports and all 53 gate markers.

## Checkpoint 195, discharge the final named union step

`singleProjectionInputs` recovers the selected suffix from the
singleton binder list. The tail is empty, so `unionBase` keeps
the incoming environment and there is no enumeration charge.
`singleUnionChildren` now exercises that case through the selected
predicate initializer. The original integration audit verified
93 reports. Nonfinal steps still need the probe
budget and preservation of live names when installing mapDomain.

## Checkpoint 194, recover both records at a union prefix

`projectionBinderInputs` derives `PatternHistory` and `DomainIH`
from an unhinted predicate initializer, using
the same checker suffix and `UnionPrefix`. A tuple still requires
target separation and a fresh binder temporary. `projectedBinder`
checks the unfiltered case at any named Boolean-set binder, without
either tuple premise. The integration audit verified 91 reports.

## Checkpoint 193, protect literal domains through filtered projections

The shared `binderDomainPlain` uses the actual binder visit to
charge each descendant to its parent. `collectionWant` splits the
remaining source allowance between the other binders, the optional
filter and the projection. It handles both sequence settings.
`collectionDomainPlain` specializes the shared proof. A filtered
set comprehension with a map inside a literal domain exercises
the unannotated initializer in `filteredDomain` via
`firstLetDomainPlain`. The original integration audit verified
89 reports.

## Checkpoint 192, supply named literal children to the parent induction

`literalBinderInputs` obtains `PatternHistory` and `DomainIH`
at the same checked prefix. For a tuple it still asks for target
separation and freshness of the binder temporary at that prefix.

`namedLiteralChildren` proves `QuantChildren` for all and exists
with named binders over literal sets at Boolean statement sites.
The caller only classifies the binders by syntax. `twoNamedChildren`
passes two Boolean-set binders through `scannedChildren` to obtain
the parent induction's `BinderChildren` input, including the second
binder after the first scope change. The integration audit verified
85 reports.

## Checkpoint 191, recover pattern history at a checked binder prefix

`binderRecording` uses the expression lane's `VisitPath.anchored`
and `VisitPath.afterExit`. They identify the active owner at the
enclosing statement and the committed interval after the expression
body, including an operand checked only through its intrinsic exit.

`historyAtPrefix` matches the checker prefix and the domain run
to #440's `BinderPath.Loop.afterDomain`. It supplies `PatternHistory`
for value and listed domains in non-sequence binder loops. The
translation must preserve the source unit. The checked suffix
supplies the final state and key. `listedAtPrefix` uses a listed
domain under a quantified predicate. The integration audit verified
82 reports.

## Checkpoint 190, supply single-binder translations at expected sites

`expectedSingleDomain` supplies `DomainIH` under an arbitrary
function environment and a target with the same caller. The
literal shape is enough at an expected statement site, including
when the translator revisits a sum domain in a deeper scope.
`expectedNamedDomain` instantiates the named choice and sum input.
`guardedChoiceDomain` uses a singleton Boolean set.

After the slot-role update, `takeBinder_mk` returns a pattern
reservation together with domain evidence. The frame traversal
projects the latter for each expression or listed domain, including
the first binder of a map. The checker and selection are unchanged.

The focused checks verified 691 quantifier and 79 integration
reports and both collection dispatch controls. Nested expressions
and unhinted bindings still need destination proofs. Other open
inputs include nested entry indices, pattern history, general
child and domain translations, tuple keys, fresh temporaries and
picks. The full `checkedSound` assembly remains conditional.

## Checkpoint 189, frame expected values at ordinary action returns

`returnOccurrence` identifies the actual result type after the
statement prefix. `returnDestinationAt` matches the final step to
the checked value after a state-preserving probe. The protected
descendant pays for the prefix and the same block's scope exit.

`statementReads` handles an expected predicate, guard or ordinary
return. Only the last branch asks for a state-preserving probe.
`choiceReturnReads` supplies that proof for a state-valued choice.
A probe that changes state still requires its own interval. The
integration audit verified 76 reports.

## Checkpoint 188, recover the guard from the action form

`actionValuePath` distinguishes a guard from a return by retaining
the ordinary-form check and the state before the return probe.
`nonReturnReads` rules that return out for expressions with dedicated
action syntax. `statementLiteralDomain` now derives the destination
and entry indices for both Boolean quantifiers at statement depth.

The Boolean-state regression `booleanGuardDomain` no longer takes a
guard path. The existing guard proof for non-Boolean states uses the
same classification. The focused checks verified 691 quantifier and
71 integration reports.

## Checkpoint 187, retain pattern reservations through nested visits

The shared `Saved` now includes `PatternFree`. `nestedMode` uses
the committed lift to recover the recording mode of the enclosing
statement. `nestedTables` follows that statement back to its actual
selected entry, including the probe on an action return, to exclude
specialized pattern records for an ordinary visit.

`savedInRuns` feeds this guarantee into `Saved.ofCommitted`.
`nestedProbe` now checks pattern freedom for a call inside two
membership probes, whether or not inference succeeds. The integration
audit verified 68 reports and both dispatch controls passed.

## Checkpoint 186, derive literal destination absence in action guards

`guardWindow` retains the occurrence budget at the end of a
committed statement prefix. `guardPlainAt` uses it to frame an
arbitrary guard descendant. Membership and quantified domains use
the same rule, including guards after other statements.

`quantifiedDomainPlain` and `framedLiteralDomain` share the predicate
and guard proofs below the statement boundary. `guardLiteralDomain`
takes the actual guard path. `booleanGuardDomain` checks a nested map
when the action itself returns Bool. The focused integration audit
verified 66 reports. Action returns and nested expressions remain.

## Checkpoint 185, derive literal destination absence at quantified predicate tails

`predicateDestinationAt` exposes the charged tail's active mode
and remaining occurrence count. `predicatePlainAt` supplies that
context from the reached path, including the preceding lets. The
earlier membership proof uses the same rule.

`predicateDomainPlain` takes the expression run from the selected
binder and follows every literal descendant through the actual
parent. `predicateLiteralDomain` now supplies `DomainIH` for an all
or exists predicate with just the literal shape, scope entry,
checked suffix, translation prefix and domain run. `existsMapDomain`
uses a set containing a map, with no destination or index premise.

The focused lane checks verified 691 quantifier and 58 integration
reports, plus both collection dispatch controls. Action and nested
destination reads, nested entry indices, general child translations,
pattern lookup, tuple keys, temporary freshness and picks remain.

## Checkpoint 184, separate the other binders and quantified body

`Walks.bindersAtBy` accepts a proof per domain occurrence. The
previous all-disjoint rule follows by projection. `literalBinders`
uses the literal proof only at the selected binder and the existing
checker induction for arbitrary siblings, including listed types.

`domainApart` places the charge at a descendant of the domain and
separates the parent stamp, other binders and remaining visits using
the binder path's source order. `quantifiedWant` covers the whole
quantifier check, with the sequence setting taken from its constructor.
`duplicateDestination` rules out paying for a parent and a descendant
at the same span. The integration audit verified 53 reports.

## Checkpoint 183, retain the recording context through a selected literal

A type stamp at the selected literal prevents treating the entire
domain as disjoint. `Walks.exprAtBy` separates the active registry
from the interval proof. `LiteralTree.walks` uses the existing
two-table neutrality theorem for the full visit and carries the
mode and declaration sources through set pivots and map entries.
`Walks.exprAtClear` only asks for separation at a parent's own stamp.

`nestedDestination` protects a Boolean map value inside a set at
the value's own address. It assumes neither a fresh slot nor
separation inside the tree. The integration audit verified 48
reports. Other binders and the containing block still need framing.

## Checkpoint 182, derive binder entry indices at statement depth

`statementBoundary` projects the original check from the expression
family's `VisitPath.location`. `statementIndices` applies the shared
`Boundary.indices` to that check. Literal named domains,
Boolean quantifiers and set comprehensions now need index evidence
only below the statement levels. The action rule covers a guard and
a return even when the model state is Boolean.

`predicateDomain` proves the later-domain translation without an
index premise. `actionDomainIndices` checks both indices at action
depth. The focused integration audit verified 44 reports. Nested
indices, destination reads and general child obligations remain.

## Checkpoint 181, read literal domains after quantifier shadowing

`literalSource` projects the checker state, unit and recording key.
`literalReads` proves that the recorded type, bit width and destination
depend only on these fields. The literal tree induction now uses this
projection throughout, including guarded map values. The old caller
equality still supplies it at existing call sites.

`literalBooleanDomain` recovers this projection from the reached
parent, `LocalBinders` and `QuantPrefix.unit`. `shadowDomain` proves
the old caller equality impossible when a live name forces a fresh
prefix, and still obtains the domain translation. `changedKey`
rejects a different recording owner. The focused checks verified
691 quantifier reports and 40 integration reports. Entry indices
and destination absence are still inputs.

## Checkpoint 180, translate literal domains from the reached parent

`literalNamedDomain` supplies the named-domain obligation for a
plain literal set in choose or sum. `sumFromParent` checks both the
ordinary and recursive sum translations with no separate child
visit. `literalProjectionDomain` combines the checked prefix in
`LocalBinders` and the caller proof from `UnionPrefix` for any set
comprehension suffix. These results keep the entry index, applicable
destination validity and the literal tree's plain reads explicit.

The focused checks verified 691 quantifier reports, 53 expected
output lines, 34 integration reports and both method controls.
A later Boolean quantifier binder can change the function name.
`literalAtPrefix` still requires caller equality there. The general
nonliteral translations, pattern history, tuple targets, temporary
freshness, picks and final soundness assembly remain open.

## Checkpoint 179, follow domain writes past distinct parent exits

`savedInRuns` protects one snapshot through the intrinsic and full
visits separately. The original `savedAtExit` follows when both visits
end in the same state. `sliceWrites` completes a checked slice at each
exit, including an expected-type write on the parent. The public
`quantifiedWrites` and `collectionWrites` use the prefix paths to
recover every enclosed write and the domain's recording flag.

`singleDomainWrites` also accepts an expression check before
determining the type of the domain. The `sumKeep` control supplies
the full `SumChildren.keep` obligation without excluding a sequence
in advance. Entry index validity remains explicit. The focused
integration audit verified 29 reports.

## Checkpoint 178, derive both binder paths from checker entry

`BodyLayout.NamedDispatch.BinderPath.quantified` and
`BinderPath.collection` take the checked parent body and the actual
scope entry. The first handles all quantifiers, with the sequence
flag enabled for sum. The second restores checker order when a filter
precedes the projection. Together with `Path.along` and `namesAt` they
give #440 a name slice at specified prefix and domain endpoints.
`ChildVisit.binder` remains sufficient for a syntax-only selection.

`filteredCall` lifts a missing resolution through a prior binder,
filter, projection and scope exit. `sumPath` checks the sequence flag.
The focused integration audit verified 21 reports. The next consumer
needs the reached parent's protected writes at the selected domain.

## Checkpoint 177, protect the selected binder occurrence

The `BodyQuantBinderPath` module keeps both recording roles through
the actual binder loop. `bindersAppend` splits the loop without
dropping the types or the names forbidden by earlier tuple binders.
`BinderPath.Path.atDomain` returns the checked prefix and the domain
interval together. `Path.along` identifies that interval with the
one already held by a binder induction. `BinderPath.namesAt` uses
the shared `PartSlice.binder` result at those exact endpoints.
For membership alone, #440 supplies `ChildVisit.binder`.

The `secondDomain` control fixes the second occurrence of identical
syntax by its input state. The focused integration audit verified
17 reports. Constructing the enclosing paths and discharging the
domain write premise remain open.

## Checkpoint 176, translate a literal set in both sum environments

`DomainIH.literalSet` handles a value domain checked without a
hint. The surviving type at its scanned site supplies the layout of
the whole set. The element layout alone would leave a depth gap.
`LiteralTree.setInputsIn` threads the original scanner context into
the actual target environment.

`sumSetTranslations` starts with one reached set and verifies the
ordinary translation and the second translation under the recursive
sum function in the deeper context. The focused audit verified
691 reports and 53 output checks. The general binder proof still
needs the domain's protected writes and plain destination reads
from the parent path. A changed function name after a quantifier
prefix also requires separate scope reasoning.

## Checkpoint 175, translate plain collection trees from the expression induction

`LiteralTree.collectionAtUse` consumes the actual `BodyUse` and
`VisitScan`. The scan rules out a zero value budget, including
when an expected check leads to the value walk. The checker body
rules out zero depth. The recursion needs no child translation or
recording assumption for plain literal trees.

`nestedReachedMap` now starts from the two induction inputs with
unrestricted depth and fuel. `expectedSetTree` starts with an expected
scan and permits arbitrary nested literal elements. Local checks
verified 688 quantifier reports, 53 output checks, 12 integration
reports and both method controls.

Remaining work includes the destination reads for unframed paths,
the entry index and enclosing name frame for nested implicit calls,
general child translations including `NeedsTranslation`, `DomainIH`,
typed and general `PatternHistory`, tuple-key translation and
recording, temporary freshness, picks and `checkedSound`.

## Checkpoint 174, recover checked set and map traces from body uses

`mapReached` and `setReached` recover a full expression trace from
the induction's `BodyUse`. The loop targets rule out a coercing sibling.
Neither collection can produce a bit-vector under the Int probe.
In particular, the empty braces checker adopts the Int hint. The
scanner still rejects an empty literal with that recorded type.

Both nested entry recording controls now start from `BodyUse`.
`emptyIntProbe` checks the empty case directly. The focused audit
verified 686 reports and 53 output checks.

## Checkpoint 173, remove the collection depth cutoff

`mapInsideAtVisit` and `setInsideAtVisit` now use the committed
exit at arbitrary depth. This retires the private statement-only
descent and its three unused suffix cases. Both literal translators
now request children only under `NeedsTranslation`. The depth
alternative in `NeedsChildren` is gone.

The gate checks a set inside a map entry and a map at either a
prechecked or fresh set index, all without a statement restriction.
`nestedReachedMap` uses the public map translator. A recorded
child destination and a receiver still require translation.
The focused audit verified 683 reports and 53 output checks.

## Checkpoint 172, prove collection exits preserve the entire checker state

`setNoCoerce` and `mapNoCoerce` expose the equality established by
the loop targets. `unchangedExit` uses it to rule out both a destination
write and in-place Nat narrowing. The checker can still have recorded
coercions inside the body. Membership now uses this same exit proof.

The gate checks empty braces with a map expectation and retains the
literal narrowing control, where absence of a destination alone would
be insufficient. The focused audit verified 683 reports and 53 output
checks.

## Checkpoint 171, pair nested probe types with implicit callee absence

The committed write at the Boolean exit also supplies recording
activity and the ordinary no-shadow guarantee. `savedAtExit` and
`membershipSavedAtVisit` retain these facts as `BodyLayout.Saved`.
They work for any annotation source. The existing type projections
still use only the stable slot.

`membershipProbeRecording` follows #440's `ChildVisit` from the
actual reached check. The enclosing Boolean result supplies the
expected-type bound. The resulting `NameSlice` and saved type use
the same child interval. The caller still supplies the index
invariant at entry. The `nestedProbe` control recovers a call's
recorded type inside a test in an outer literal set. If the call
inferred Some, it also transports vacancy at the callee path through
both membership probes. A final absence read still requires the
enclosing name frame. The focused integration audit covers 12 reports.

## Checkpoint 170, translate plain membership operands at arbitrary depth

`NeedsTranslation` restricts recursion to expressions outside the
plain literal tree. Membership supplies every write from its own
committed interval, so neither a statement cutoff nor an operand
recording assumption appears in `membershipAtUse`. The direct
bit-set path retains its own element budget. The ordinary path
retains the actual scanner budget for the domain.

`literalSetGuardReady` now starts with a `BodyUse` at an arbitrary
depth and expectation. It proves readiness without a translation
premise for either operand. The computed upper bound control needs
only the upper child, and the guard with a later Nat narrowing
still checks. The focused audit verified 679 reports and 53
output checks.

Remaining obligations include nested collection trees outside
membership (`NeedsChildren`), plain destination reads beyond the
covered paths, nonliteral child translations, `DomainIH`, typed
and general `PatternHistory`, tuple-key translation and recording,
temporary freshness, picks and `checkedSound`.

## Checkpoint 169, recover nested membership recordings at the Boolean exit

`writesAtExit` lifts a protected recording through either form of
the reached visit when its full and intrinsic states agree.
`VisitSite.input` supplies a real state and occurrence budget.
The actual protection proof yields a typed write in the caller's
unit and owner. The enclosing statement commits that write.

Membership returns Bool, so its expected check cannot narrow or
coerce it. `membershipInsideAtVisit` now works at every depth.
`ProbeOrder` retains the exact operand endpoints, including the
intrinsic probe, the set loop, and the reversed range visit.
`membershipAtUse` no longer requests any operand write.

The controls exercise a fixed-width probe, both endpoint writes,
plain range translation and a nested literal domain without a
statement-depth assumption. The focused audit verified 678 reports
and 53 output checks.

## Checkpoint 168, use the reached site for the parent layout

`layoutAtUse` specializes `BodyExpr.typeHistory` to the actual
inner exit and applies `TypeAt.layout` with the site already in
`BodyUse`. The recorded layout agrees with the result via
`Finish.layout`. This covers intrinsic exits and full checks
without a global `PathBudget` premise. The named map control now
uses only its local scan and the domain child translation.

`setLiteralAtVisit` and `mapLiteralAtVisit` no longer ask for a
parent recording. The strengthened controls `atomicReachedSet`
and `atomicReachedMap` prove readiness at arbitrary depth and with
arbitrary expected types for plain scalar entries. The focused
audit verified 677 reports and 53 output checks.

The literal-tree shortcut for deeper nesting and the membership
probe still use `PendingWrite`. General child translations,
`NeedsChildren`, `DomainIH`, typed and general `PatternHistory`,
tuple keys, temporary freshness, picks and `checkedSound` remain
open.

## Checkpoint 167, recover set elements at their actual checker exits

The set prefix determines a `StepPosition` for each fresh check.
A reused pivot instead has a `ListPosition.first` at the original
input. The index lookup does not change the checker state.
`elementWriteAtVisit` combines these positions with
`BodyExpr.Anchored.setElement` and `enclosedWrite` to supply the
recording at the precheck exit or the fresh loop exit.

`setChildrenAtVisit` now supplies all element writes at any depth.
`atomicSetElements` discharges those child obligations for plain
integer and Boolean literals without a statement premise.
The focused audit verified 677 reports and 53 output checks.

## Checkpoint 166, derive nested map operand writes from the committed visit

The reached map anchors the actual row through
`BodyExpr.VisitPath.anchored` and `BodyExpr.Anchored.mapElement`.
The checker prefix fixes the occurrence, both expected types and
the caller of each operand. `enclosedWrite` then reads the full
operand's saved address at its own exit. The value uses the state
after the key check, including when translation guards a duplicate.

`entryWritesAtVisit` and the `inferredMapEntries` control no longer
need a statement depth. `mapChildrenAtVisit` supplies both writes
even for nested maps. Child translation and the parent map's own
recording remain separate. The focused audit verified 675 reports
and 53 output checks.

## Checkpoint 165, use the checked element layout for choice and sum

`NamedDomain` requires `PatternHistory` only for type domains.
For an expression domain, `namedBinding` uses the recorded entry
from the scan and the checked element layout for the new variable.
Choice supplies that layout from the intrinsic result. Sum obtains
it from the existing surviving set visit, which also rules out
sequences. The two translations in sum use the same stored entry.
For type domains the proof retains equality with the checked type.

`namedValueBinding` verifies the post-binding frame for a checked
set child without assuming a pattern history. The focused audit
verified 674 reports and 53 output checks.

Open obligations include `DomainIH`, `PatternHistory` for type and
general pattern domains, tuple-key translation and recording,
temporary freshness, picks, nested operand recordings, nonliteral
children, `NeedsChildren` and `checkedSound`. Expression history
covers `exprInnerAt`. The remaining pattern writes use separate
`patTy`, `monoPat` and conflict entries.

## Checkpoint 164, use the scanned pattern read for expression-backed map keys

For a named map, `layoutAtUse` supplies the parent read from
`BodyExpr.typeHistory`. The checked map result fixes the key
layout used for both the domain cast and the bound value. With an
`in` domain, `binderDom` returns the set expression unchanged and
the translator discards the accompanying pattern type.
`BinderScan.valueDomain` supplies the required presence from the
scan. The binder write and frame still use the checker's element
type. Type domains still use `PatternHistory` for the type passed to
`typeDom`.

`namedMapAtValueDomain` proves readiness with only the domain
child translation at a plain Boolean projection. The focused
check verified 672 reports and 53 output checks.

## Checkpoint 163, derive tuple-map values after the last field write

`KeyPrefix.caller` preserves the recording caller across the key
alias and every projected field, including shadowing. `KeyOperand.term`
takes its recording flag from the frame at the end of that exact
prefix. It consumes the value scan at its own remaining fuel and
uses `ArgumentInput` in the projected environment.

`plainBooleanTupleValue` needs no child translation. The constant
cycle and captured-receiver controls still run. The focused check
verified 670 reports and 53 output checks. Key translation, key
type survival and temporary freshness remain separate obligations.

## Checkpoint 162, derive the named map value in the bound environment

The single-name branch of `scannedMapName` packages the value check,
the post-bind recording flag, the final layout and the paid expected
walk as a `LiteralOperand`. The caller is unchanged by `cx.bind`.
`NameMapInputs.body` now asks for `ArgumentInput` in the extended
environment at that exact write. The separate key history, recursive
values, literal recordings and coercion cases stay explicit.

`PlainEndpoint` and `reachedLayout` moved unchanged to
`BodyQuantValues` so that parent rules can import the literal operand
proofs. `plainBooleanNameMap` exercises the typed domain branch with
a literal value and no child term. The focused check verified 667
quantifier reports and 53 output checks.

## Checkpoint 161, derive collection layouts from the selected checker history

Both the full visit and the sibling join now use
`BodyExpr.typeHistory` in `layoutAtUse`. Selection and the successful
scan supply the history. The path budget still ties the read to
the reached occurrence. The shared expression rules still take
`Observations`, including their existing `sites` field.

The `choiceAtJoin` control takes only `ScanTrace` for the walk
and budget. It exercises the intrinsic set-of-option layout at
the numeric join. The focused checks verified 666 quantifier
reports, 53 output checks, seven integration reports and both
method controls.

## Checkpoint 160, derive projection operands in the final binder scope

`UnionPrefix.caller` preserves the caller used for lookup even when
a tuple binding changes local names and temporary depth. The filter
runs in the final prefix frame. `FilterRun.frame` transports that
frame to the actual start of the projected value.

`ProjectionVisits.inputs` uses the two expected-site scans and
checker runs to apply the existing `LiteralOperand.atCaller` proof.
The pending set comprehension now asks for `ArgumentInput` at each
operand, including the relevant literal recordings, coercion cases
and nonliteral children. `plainBooleanProjection` discharges both
operands for a plain true filter and false value with no premise
about either translation. The focused gate verified 666 reports
and 53 output checks.

Open work includes `DomainIH`, `PatternHistory`, tuple and temporary
freshness, picks, operand recordings, nonliteral child translations,
`NeedsChildren` and `checkedSound`. The caller and filter results do
not establish absence of coercions at an arbitrary nested site.

## Checkpoint 159, restore the outer frame after a tuple key

`keyScope` composes the binding view of `bindersAt` with
lexical preservation of the key expression and the exact scope
exit. `checkedTupleMap` derives the frame that receives the key
alias, so `TupleMapInputs.children` drops its restoration premise.
The union and the value translations still use their own ordered
prefixes. The separate tuple type recording remains explicit.
The focused audit verified 662 reports.

## Checkpoint 158, carry action frames through map draws and random domains

A map draw in `AnyInputs` now keeps the frame from the actual
binder prefix through its checked domain. `RandomInputs.domain`
supplies the layout and set translation. `actionChildren` passes
the reached action frame to `scannedRandom`, which derives the
post-domain frame before entering the body. Key and value writes,
picks and both child translations stay explicit.

The focused controls verified 661 quantifier reports, 53 output
checks, seven integration reports and both method checks.

## Checkpoint 157, carry the prefix frame through ordinary binders

`BinderInputs` no longer supplies a post-domain frame. Boolean
quantifiers, set projections, tuple map keys and ordinary action
binders use the frame of the actual `LocalBinders` prefix.
`binderEntry` recovers the first scope for a choice, a sum or
a name-keyed map. A sum's recursive scope follows from that same
entry and its checked write. No argument requires the post-binder
environment to extend all of the original bindings.

Pattern history, tuple targets, temporary freshness and `DomainIH`
remain explicit. The focused audit verified 661 reports.

## Checkpoint 156, preserve the frame across domain checks

The lexical and checker pass lemmas give `domainWantFrame`
for a domain checked with the map's key expectation. For an ordinary
binder `checkDomainFrame` uses that result for a typed domain and
the actual expression run for a value domain. Both preserve the
lexical body, owner, unit and recording flag while allowing the
checker tables to change.

The name-keyed map now derives its post-domain frame from the
actual `enter` step. `NameMapInputs.domain` still supplies pattern
history and the typed or value-domain children. The focused audit
verified 660 reports and 53 output checks.

## Checkpoint 155, share the pending translation across sibling joins

`PendingChildren` carries the same scanned children for a full
visit and a coercing sibling join. `pendingAtUse` translates both
from the actual finish. Boolean quantifiers and sums recover a full
trace. For all other family cases the intrinsic result suffices.
The parent layout follows from the shared visit sites and budget.
The separate Int width branch retains its smaller `WidthChildren`
obligations. Other families' pending syntax stays explicit.

`optionSetJoin` checks a real pair conversion from a set of optional
Nat values to a set of optional Int values, and rules out a full
trace that returns the unchanged right operand. `choiceAtJoin`
uses just the existing observations and scanned choice children
at that pairing. The focused gate verified 658 quantifier reports
and 53 output checks.

Still open are the child obligations in `PendingChildren` and
`WidthChildren`, including domains, predicate and projection bodies,
tuple-key and method recordings and declared calls. The other open
work includes `DomainIH`, picks, nested recording and frame
preservation, `NeedsChildren` and `checkedSound` assembly.

## Checkpoint 154, translate a maps call before a sibling join

`mapsAtUse` obtains both set layouts from the intrinsic call
result. The second operand still starts at the exit of the first.
This makes the same argument available when a sibling check paired
the result directly. The full `scannedMaps` theorem specializes it.
The focused audit verified 655 reports.

## Checkpoint 153, recover the full trace of a sum

A sum computes Nat or Int. A width probe requires a bit vector.
For a sibling join, even a Nat left operand yields an Int hint,
which cannot narrow the sum to Nat. `noSumInner` rules out both
missing continuations. `sumReached` recovers the full visit with its
original states and fuel. The focused audit verified 654 reports.

## Checkpoint 152, derive the map projection read for both key forms

The name and tuple routes now take the actual body finish and the
parent layout. `mapProjectionAtUse` keeps the two scope transitions,
ordered tuple fields and the original key visit. As for sets, the
pending map projection obtains its parent read from `layoutAtUse`.
This removes the separate parent survival premise. The tuple key
still needs its own type read. The full `scannedMapProjection` rule
remains available. The focused audit verified 652 reports.

## Checkpoint 151, read the set projection layout from visit sites

The shared `VisitSites.history` and the descent budget already
supply the layout of an intrinsic body result. `layoutAtUse`
turns that evidence into the exact `tyAt` read used by the
translator. `setAtUse` consumes this read while retaining the
binder prefix, guard and value obligations. The pending set
projection therefore drops its extra nested `TypeWrite.Survives`
premise. `scannedSet` still supports a separate full check and
surviving type write. The focused audit verified 651 reports.

## Checkpoint 150, discharge the width branch in the pending rules

In `ValueInputsAt.rules` a missing trace at the Int hint determines
a width probe. `pendingScan` recovers its positive-depth value scan
from the existing visit, since neither immediate literal is pending.
`widthPending` now uses `WidthChildren` in place of the parent
translation. It rules out Boolean quantifiers, sums, set and map
projections and `maps`. The named choice and containment cases take
their smaller obligations. Other pending syntax stays with its owner.

The `widthChoice` control proves pending membership, absence of a full
trace and successful translation together for a named choice given
the selected scan correspondence and its domain and predicate children.
The focused gate verified 649 quantifier reports and 53 output checks.

Still open are coercing sibling joins, `DomainIH`, picks, nested
recording survival, `NeedsChildren`, frame preservation, the remaining
child translations and the final `checkedSound` assembly.

## Checkpoint 149, intrinsic result types before the membership continuation

The raw checker run gives `booleanResult` for universal and
existential expressions and `sumResult` for sums. `mapProjectionResult`
uses the actual scan to distinguish a name key from a tuple key,
then inverts the corresponding checker run. Alongside `setRun`,
these facts exclude fixed-width results for these constructors
without assuming any later type-table survival or term translation.
The focused audit verified 646 reports and 53 output checks.

## Checkpoint 148, collection calls under a width probe

A method named `contains` or `contains_key` can dispatch to a
declaration. `containsAtUse` takes the actual finish and preserves
the receiver write, resolved call and built-in key obligations.
It does not assume every such method returns Bool. For `maps`,
`mapsNotWidth` uses the scanned arity and checker dispatch to
exclude a bit-vector result before asking for child translations.
The quantifier audit verified 643 reports and 53 output checks.

## Checkpoint 147, choice at an intrinsic visit

The choice proof now uses `chooseAtUse` with the actual checker
finish and raw layout. The binder visit and predicate still occur at
the scanned fuel under the fresh binder, including under shadowing.
A full `scannedChoose` visit specializes this proof. An intrinsic choice
no longer needs a fabricated full trace to use the same children.
The quantifier audit covers both entry points (641 reports).

## Checkpoint 146, identify a width probe by its missing continuation

[widthAtUse](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyQuantCases.lean)
excludes both sibling finishes at an Int expectation. Their missing
trace would require coercion to Int, which the checker never records.
The remaining probe supplies the actual parent path, three units of
fuel spent from that parent, the fixed-width layout, the inner result
and the right operand check starting at that exact state.

The `widthProbeDomain` control uses the incompatible Int expectation
to recover the literal domain's typed check from the body use alone
and a bit-vector result. The focused gate verified 640 quantifier
axiom reports and all 53 output checks. Translation of a pending
width-setting operand still needs its own syntax proof.

## Checkpoint 145, distinguish direct expression cases from pending cases

Correction to the integration notes for checkpoints 134, 140 and 144.
[BodyExpr.Pending](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyExprCases.lean)
excludes binary membership and both collection literal forms. The
expression induction already uses `Descent.memberTerm`, `setTerm` and
`mapTerm` for those constructors. The local `ValueInputsAt.remaining`
clauses for them could never be invoked. Removing them leaves the
shared rules and the actual quantifier and comprehension cases intact.

The separate proofs `selectedMembership`, `membershipAtUse`,
`setLiteralAtVisit` and `mapLiteralAtVisit` take no `Pending` premise.
The control `directCollectionCases` proves all three exclusions.
The focused controls verified 638 quantifier axiom reports, 53 output
checks, seven integration reports and both method checks.

Nested recordings and `NeedsChildren` remain premises of the separate
collection results. The pending lane still needs coercing joins and
width probes for applicable syntax, `DomainIH`, picks, comprehension
recordings, frame preservation, child translations and `checkedSound`.

## Checkpoint 144, discharge the intrinsic membership case

[membershipReached](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyQuantCases.lean)
recovers the Boolean result from the actual binary dispatch. At any
depth, a membership parent therefore has the full trace, even when
the left operand only supplied a width. `membershipAtUse` consumes the
body induction, scan, parent lookup and probe-order children. The new
control recovers the actual probe schedule and full exit for arbitrary
hint, domain and depth.

This is a standalone membership rule. The shared expression induction
uses `Descent.memberTerm` directly (see checkpoint 145).

The lane-local `ValueInputsAt.inner` now asks for a translation only
at a proven nested depth with an `InnerCause`. Its caller derives
both facts from the finish. The remaining cases are coercing joins
and width probes. The shared expression rule is unchanged.

The focused controls verified 635 quantifier axiom reports, 53 output
checks, seven integration reports and both method checks. Fuzz run
50255472113 at `a7c5b982` had no unknown disagreement across 400 main
and 400 binder programs.

Still open are the remaining inner cases, nested and nonliteral
membership inputs, nested `TypeWrite.Survives`, `NeedsChildren`,
`DomainIH`, picks, frame preservation, general child translations and
`checkedSound`. The stronger standalone interval lemmas still take
registry inputs.

## Checkpoint 143, classify intrinsic finishes without a full trace

[innerCause](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyQuantCases.lean)
uses the successful `pairCheckedV` call for each sibling finish. A
sibling expectation cannot be Nat. When no coercion is needed,
`expectedV` returns the same value and state, and the existing body
and inner runs therefore give a full trace. The only remaining causes
are a compatible sibling coercion or the fixed-width probe at Int.
These are necessary conditions for a missing trace.

`booleanReached` excludes both causes at any depth. The negative
control `widthProbeNoTrace` checks that a bit-vector result cannot
satisfy an Int-expected full trace. The focused run verified 632
quantifier axiom reports and all 53 output checks.

## Checkpoint 142, recover the trace from the body induction

[innerDepth](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyQuantCases.lean)
bounds every finish without a full trace using the actual parent visit.
The typed case distinguishes the first pair from a later accumulator.
Even a width probe requires a parent at depth `d+5`, strictly below
`checkDepth`. Consequently `statementReached` obtains the full trace
at either statement depth.

`selectedMembership` now consumes `BodyUse` directly. The predicate
control supplies only that form and the guard control uses the full
visit projection. Both passed, along with 628 quantifier axiom reports,
53 output checks and seven integration reports. Nested non-full
finishes still need classification.

## Checkpoint 141, one rule for selected statement membership

[selectedMembership](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyQuantSound.lean)
uses the reached visit's depth bound and the absence of a pending
nested write to select the guard or predicate proof. The selected
state excludes a Boolean action return. The caller supplies neither an
exact depth nor a successor budget. Both cases require the Boolean
expectation, a literal probe and a set of literal trees.

The existing action specialization and a predicate control with
arbitrary residual fuel use the same rule. The focused integration
gate verified seven axiom reports. Recovering the full trace from
`BodyUse` at those depths remains separate.

## Checkpoint 140, discharge literal membership at predicate depth

[literalPredicateInputs](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyQuantWant.lean)
supplies the scan, operand obligations and parent lookup at predicate
depth for the standalone membership proof. The predicate and guard proofs now
share the traversal of the actual probe order. In the predicate case
each operand lookup follows from `predicateMemberPlain`.

`reachedPredicateReady` takes arbitrary residual fuel and obtains its
lower bound from the suffix scan. Its inputs are the reached Boolean
expectation at predicate depth and the two literal trees. The focused
control verified 626 axiom reports and all 53 output checks. Combining
the two depths under selection and handling nested tests remain open.

## Checkpoint 139, preserve predicate destinations across the committed call

[predicateBlock](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyRecordingPredicate.lean)
matches the committed prefix and the actual Boolean tail against the
completed block. It recovers the exit, the occurrence charge and the
protected recording for any operand inside that tail.
[predicateMemberPlain](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyQuantWant.lean)
uses the reached visit, with no schedule or registry arguments.
The guard and predicate proofs share the active and inactive lookups,
including the generated ordinary fallback. The control queries the
membership node itself, where source separation alone cannot apply.

The focused runs verified 624 quantifier axiom reports, 53 output
checks, five integration reports and both method controls. Fuzz run
50252563208 at `02c569fd` found no unknown disagreement across the
400 main and 400 binder programs.

The next step is consuming the operand equalities in the probe order
and proving predicate readiness. Nested tests and nonliteral operands,
`ValueInputsAt.inner`, nested `TypeWrite.Survives`, `NeedsChildren`,
`DomainIH`, picks, frame preservation, general child translations and
`checkedSound` remain open. The stronger standalone interval lemmas
still take registry facts.

## Checkpoint 138, share the committed scope boundaries

The checker entry and `ExitAt` pin both ends of the body to one
completed call. `loopStates` recovers the charged observation at entry
and the active mode at exit. `Rules.chargedLoop` splits the surrounding
interval there, leaving the body to its own proof. Existing action
callers discharge the exit using their step-loop run.

Focused scope, intrinsic, predicate, expression dispatch and quantifier
destination builds passed. The control verified 619 axiom reports and
all 53 output checks. The predicate needs its own exit proof.

## Checkpoint 137, recover the committed predicate prefix

At the empty value suffix, `predicateOccurrence` follows the reached
statement path back to the selected entry. Each earlier head is the
checker run stored on that edge. The resulting `TailSlot.Prefix` ends at
the reached state even when bindings change the locals. The root
declaration and signature recovery is shared with `committedRoot`.

The focused quantifier control verified 617 axiom reports and all 53
output checks. Composing this prefix with the exit and destination
proofs remains open.

## Checkpoint 136, preservation through committed predicate bindings

[predicatePrefix](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyRecordingPredicate.lean)
follows the checked `TailSlot.Prefix` from block entry to the predicate
tail. The occurrence charge excludes a competing write in each prior
binding. The proof retains the recording flag, slot state, remaining
budget and committed interval for any recording policy. The gate's
`predicateAfterLet` applies this to the destination of a nested tail
operand, without assuming the RHS leaves the tables unchanged.
The focused audit covers 616 declarations.

## Checkpoint 135, literal membership in a predicate tail

[predicatePath](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyQuantCases.lean)
recognizes the root or suffix predicate by depth and expectation.
[predicateMembershipScan](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyQuantWant.lean)
uses the tail scan at exactly its residual fuel and restores the
translation context. The `predicateProbeBudget` control obtains
the lower fuel bound without a statement or scan witness.
The focused audit covers 614 declarations. The committed predicate
prefix and the destination lookup are still open.

## Checkpoint 134, selected guards in the membership induction

[literalGuardInputs](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyQuantWant.lean)
supplies the standalone membership scan, operand obligations
and parent destination equality. It keeps operand fuel tied to
the actual expression visit.
[selectedGuard](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyQuantSound.lean)
uses `Selected.input.state` to exclude an action return and consumes
these inputs with the same child induction as the general rule.
The focused audits cover 611 declarations and five integration results.

This covers Boolean expectations at action depth for a literal
probe and a set literal whose elements are literal trees. Predicate
tails, nested tests and nonliteral operands remain separate cases.
The outstanding general obligations include `ValueInputsAt.inner`,
nested `TypeWrite.Survives`, `NeedsChildren`, `DomainIH`, picks,
frame preservation, general child translations and `checkedSound`.
The stronger standalone interval lemmas still take registry facts.

## Checkpoint 133, identifying guards by their reached occurrence

[guardPath](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyQuantCases.lean)
retains translator fuel in the private statement classification.
A Boolean expectation at action depth cannot be a predicate tail
or nested expression. Excluding a Boolean model state also rules
out action returns. This condition follows from `InputFor.state`.
The gate's `guardAtActionDepth` now takes only an expression witness,
the state distinction and the two literal shapes. Both root and
suffix paths keep the actual fuel. The focused audit covers 610
declarations.

## Checkpoint 132, fuel and result at the original guard indices

[membershipRoom](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyQuantScan.lean)
uses the expected left operand to rule out translator fuel at or
below two. The statement depth bound then gives room for the
checker steps. `reachedGuardReady` recovers the result layout
from the actual Boolean expectation. The `guardFromSuffix` control
now quantifies over arbitrary depth, fuel and target type.
The focused audit covers 608 declarations.

## Checkpoint 131, guard scans from reached paths

[membershipGuardScan](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyQuantScan.lean)
uses the expected-type scan at the statement and the scanner's
membership dispatch. The bitvector branch restores the indexed
checks of a nonempty set without requiring a separate value visit.
`reachedGuardReady` and the gate control `guardFromSuffix` now need
only the reached expression and statement path and the two literal
shapes. No separate expression scan is required. The focused audit
covers 607 declarations.

## Checkpoint 130, literal scans under the translation bindings

[LiteralTree.scan and LiteralTree.expectedScan](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyQuantScan.lean)
recover the value and expected-type scans in the actual context
from scans in `BodyStmt.scanCx`. A site failure would contradict
the original checked site. A collection failure either concerns the
same empty-literal or fuel check, or identifies an indexed child
that passed in the original loop. The gate's `nestedMapScan` uses
both projections for a map with set keys and set values. The focused
audit covers 604 declarations.

## Checkpoint 129, membership readiness from the reached statement path

[pathGuardReady](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyQuantWant.lean)
uses `StmtPath.actionOccurrence` and the successful checker history
to locate the job and recover its entry and loop. The guard state
fixes the unit and key. The gate's `guardFromSuffix` uses the
statement witness carried by the guard branch of `VisitPath`.
No caller-supplied schedule or registry premise remains. The
focused audit covers 597 declarations.

The expression scan is still an input. The statement scan uses
`BodyStmt.scanCx`, which clears the local environment and receiver.
The earlier standalone interval results still accept registry facts.
Outside literal guards the open obligations include
`ValueInputsAt.inner`, nested `TypeWrite.Survives`, `NeedsChildren`,
`DomainIH`, picks, frame preservation, general child translations
and composition into `checkedSound`.

## Checkpoint 128, destination lookups after earlier statements

[membershipDestinationAfter](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyQuantWant.lean)
joins the action prefix, checked guard, remaining statements and
later jobs for a literal membership guard. It protects the parent
and any reached operand, accounting separately for the instance
and ordinary reads. The gate's `guardAfterLet` takes a real first
step from the checked loop before the membership test. It needs
no table equality from the let. The focused audit covers 594
declarations.

## Checkpoint 127, local state at a reached guard

[guardLocalAfter](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyQuantCases.lean)
lifts a nested guard occurrence through the exact checked prefix.
[guardResumeAfter](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyQuantWant.lean)
recovers its local state, the prefix interval, the active observation
after the guard and separation from all later statements. The original
first-guard proofs specialize these results at the empty prefix.
The focused audit covers 590 declarations.

## Checkpoint 126, framing the actual action prefix

[actionPrefix](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyRecordingIntrinsic.lean)
uses `BodyHistory.Before` to reach a suffix in the committed loop.
Its single source occurrence excludes a competing write in each
earlier statement. The traversal keeps the type state needed for
descent, the remaining occurrence budget and the policy interval
from entry. It permits new bindings along the way.
The focused audit covers 588 declarations.

## Checkpoint 125, generated guards without fallback premises

[generatedOrdinaryEmpty](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyQuantWant.lean)
rules out both ordinary lookups at the charged span of a generated
method. For a regular method the stamped impl excludes direct
registration. Formula-shaped methods use the proven ordinary frame
through `Registry.formulaOnly`. The checker covers every ordinary
coercion with an ordinary type at that address.

`guardDestination`, `membershipDestination` and `scheduledGuardReady`
now need no `FallbackInputs`. The gate's `guardWithFollowingStatement`
covers both generated and direct jobs. The stronger interval result
`inactiveObservation` and the older `GuardSite.ofVisit` still accept
registry facts. The focused audit covers 586 declarations.
The schedule and action entry remain explicit. The other open
obligations from checkpoint 124 are unchanged.

## Checkpoint 124, literal membership in a scheduled guard

[scheduledGuardReady](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyQuantWant.lean)
proves `Ready` for a reached first membership guard with a literal
set domain and plain literal trees. It uses the schedule, the scan
and the actual entry and loop. The suffix may contain arbitrary
statements and return. The gate's `directGuardReady` needs no
registry inputs and includes a following statement. Both variants
derive the nested `InsideValue` witnesses, destination lookups and
child obligations. The focused audit covers 585 declarations.

Generated guards still take `FallbackInputs` for the root and each
operand site. Connecting the schedule to general reached statement
paths is open. Outside this guard class the outstanding work includes
`ValueInputsAt.inner`, nested `TypeWrite.Survives`, `NeedsChildren`,
`DomainIH`, picks, frame preservation, general child translations
and composition into `checkedSound`.

## Checkpoint 123, actual probe visits on both sides

[ProbeOrder.observe](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyQuantProbe.lean)
applies the literal observation to both sides of membership in all
three checking orders. The literal branch joins the inner call with
the actual expected-value call. Its width argument excludes the
fixed-width shortcut, which remains separate. The existing
`ProbeOrder.literalArgument` now uses the same visit and layout
proof. The focused audit covers 583 declarations.

## Checkpoint 122, nested observations from a single literal check

[LiteralTree.observe](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyQuantEntries.lean)
lifts an observation of checked sites to every span of a literal
tree. The set case distinguishes a reused pivot from a fresh loop
check. Both map children use the real entry prefix. The gate's
`nestedMapWrites` recovers a surviving type write at every site of
an arbitrary nested literal map from one reached statement visit.
The focused audit covers 582 declarations.

## Checkpoint 121, using the completed expression induction

The expression dispatch merged from induct-expr at `27b2fef3`
proves `BodyExpr.Ordinary.intrinsic`. `wantRules` applies it at
either address. `ordinaryRecordings` obtains both projections of
`OrdinaryFrame` with just the three original registry inputs.

`guardSuffix`, `guardDestination`, `membershipDestination` and
`scheduledGuardPlain` now derive the recursive checks internally.
The scheduled root lookup still takes generated `FallbackInputs`.
At a nested site `membershipDestination` also takes the corresponding
`InsideValue`. Connecting those sites to the literal operand trees
and the remaining translation obligations of checkpoint 119 is open.
The focused gate covers 580 declarations.

## Checkpoint 120, public action tail for statement windows

[BlockCalls.actionTail](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyRecordingActions.lean)
projects the existing action induction at any smaller depth.
Its pattern and depth arguments match `BlockCalls.statement`.
The suffix and full block both use this projection.
The gate's `windowActionTail` supplies the statement window's
`step` field at `checkDepth-1` using only `bound` and `expr`.

## Checkpoint 119, scheduled membership through arbitrary returns

[BodyQuantWant](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyQuantWant.lean)
uses `protectedGuard` in `membershipDestination` to supply the
local guard interval for a literal membership test. This also
works at a nested site with its own `InsideValue` witness.
`scheduledGuardPlain` now proves the root lookup for arbitrary
remaining statements and return, without `DirectResult`.
The focused gate covers 576 declarations.

Remaining recording work includes the rest of the shared `Intrinsic`
dispatch in induct-expr, generated `FallbackInputs` and nested
`InsideValue` witnesses. The direct-return variant `framedGuardReady`
still needs a parallel derivation for operand trees with arbitrary
suffixes. Translation retains `ValueInputsAt.inner`, nested
`TypeWrite.Survives`, `NeedsChildren`, `DomainIH`, picks, frame
preservation, general child translations and the final `checkedSound`
composition.

## Checkpoint 118, both guard lookups

`guardDestination` reads the keyed and ordinary destinations from
the same committed history. Only the owner active during the guard
needs the interval from action entry to the end of the guard. The
inactive observation covers the whole block. Both lookups reduce to
the empty tables at recording start.

This proof allows any following statements and return. It takes
`Intrinsic` at each address, generated `FallbackInputs`, the local
guard interval and an `InsideValue` witness for the selected site.

## Checkpoint 117, inactive guard observations

For a different recording owner, `Rules.inactive` uses the entire
committed block. It needs no separation at the selected span.
`inactiveObservation` handles both destinations. The ordinary
fallback of a generated job uses `Rules.ordinary` with the three
`FallbackInputs` registry facts. A synthetic copy in a direct job
still pays the ordinary source charge.

The regression checks ordinary, synthetic and instance recording
with a same-span `choose` return. It then switches the owner and
checks both the new destination and the previous owner's stored
destination. The audit covers 574 declarations.

## Checkpoint 116, an arbitrary action suffix

`BlockCalls.suffix` follows the actual remaining loop and return.
`Walks.actionSuffix` supplies the statement, step and pattern checks
from `Intrinsic`. For the owner active during this visit, `guardSuffix`
identifies the loop's intermediate state with the output of the
guard and frames the rest of the action. The inactive owner and
assembly of both lookups remain open.

The regression checks a membership guard, a second guard and a
`choose` return narrowed to `Nat`. In both ordinary and instance
modes the destination stays separate until the return deliberately
reuses the first operand's span. The audit covers 572 declarations.

## Checkpoint 115, resuming after a guard

`actionStates` retains the selected slot state after action entry.
`guardResume` applies `InsideValue.protect` to obtain the recording
mode and source support at the output of the whole guard. A nested
child's snapshot may be earlier. The same source count proves
separation from every following statement and the final step.
`GuardSite.ofVisit` uses that separation with an empty statement
suffix. Applying the action traversal to the remaining steps and
handling the inactive observation are still open.

## Checkpoint 114, quantified recordings at and away from the root

The expression dispatch can import `BodyRecordingIntrinsic` and use
`Walks.quantified ih ok values src`, `Walks.filtered false ih ok values src`
for sets, `Walks.filtered true ih ok values src` for sequences and
`Walks.mapBody ih ok values src`. These take the shared `Below`,
`Passive`, `ValueRules` and whole-expression `Good` inputs. The gate's
`chooseFromBelow` and `filteredFromBelow` need no separate child intervals.

At a map's own span, source separation for the entire map would be
false. `mapBeforeStamp` derives separation for the children from one
source charge and preserves both ordinary observations until the
outer stamp. The control narrows the projection elsewhere and then
repeats it at the map's span. The overlapping projection changes
both observations. The audit covers 566 declarations.

The remaining recording inputs are the other expression cases of
`Intrinsic` and their shared dispatch in induct-expr, generated
`FallbackInputs`, nested `InsideValue` and the `DirectResult` restriction
on the guard return. Translation still needs `ValueInputsAt.inner`,
nested `TypeWrite.Survives`, `NeedsChildren`, `DomainIH`, picks, frame
preservation, general child translations and final `checkedSound`
composition.

## Checkpoint 113, smaller calls in quantified bodies

[BodyRecordingIntrinsic](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyRecordingIntrinsic.lean)
now uses the expression lane's `Below` for the current depth and
address. `BlockCalls.ofBelow` obtains the expression, type and probe
intervals without invoking an induction hypothesis at full depth.
`Walks.quantified`, `Walks.filtered` and `Walks.mapBody` consume those
calls for all four quantifiers, both filtered comprehensions and both
map routes. The expected singleton domain can reach a type or a value
one step below `domainWantAt`.

The control checks `exprBodyAt` before the enclosing stamp. Only
`sum` accepts the sequence. Its body reads an integer under a binder
that shadows the sequence, and scope exit restores the sequence.
The other three quantifiers record a Boolean predicate even when
`choose` returns an integer. The audit covers 562 declarations.

## Checkpoint 112, the shared intrinsic induction

[BodyRecordingIntrinsic](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyRecordingIntrinsic.lean)
derives `FairBranches` from `BodyExpr.Ordinary.Intrinsic` for the
same policy and protected address. `Rules.ofIntrinsic` supplies the
result to the expression lane's adapter. The ordinary fallback
control now needs just the intrinsic induction to prove both
`SkippedWrites` and `BooleanFallback` under selection.

For `scheduledGuardPlain`, each of the two addresses uses that same
induction with its own `wantPolicy`. The enclosing membership run
supplies `InsideValue.here`. Generated `FallbackInputs` remain
explicit. The 557 audited declarations include both consumers.
`Intrinsic` itself remains open. It covers supported expression
bodies in every mode, including instance jobs. The translation
obligations listed under checkpoints 105 to 109 are unchanged.

## Checkpoint 111, temporal quantifiers

`Rules.ofExpressions` now supplies `Ordinary.temporalFormula` with the
same derived `FormulaCalls` as the fairness traversal. The control
checks both temporal quantifier tags. On exit the domain remains
visible, the binder disappears and the action's destination survives.
Only the ordinary `body` and callable `expr` inputs remain in
`ordinaryFromBodies`. Both still require the expression induction.

## Checkpoint 110, quantified fairness

[Recording setup](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyRecordingSetup.lean)
now supplies the expression lane's `FormulaCalls`. An action closure
starts at full branch depth, so the [action induction](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyRecordingActions.lean)
enters its block or step one level down. The control checks that a
lifted action can read the quantified name, narrow its integer to
`Nat`, and leave the formula unstamped. Removing the binder makes
the same action fail.

`Rules.ofExpressions` retains the more specific `Rules.ofChecks`
and uses `Ordinary.fairnessEntries` to derive its fairness input.
The shared ordinary expression premise `body` covers all supported
expressions at the declaration unit, including range endpoints and
constant initializers. It is broader than the two previous inputs
for those sites because a lifted closure can check an arbitrary body.
The other inputs are `expr` for callable jobs and `temporal` with
the derived `FormulaCalls`. The guard and translation obligations
below remain open. The focused quantifier audit covers 554 reports.

## Checkpoints 105 to 109, action probes and model lowering

[Probes](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyRecordingProbes.lean)
follows the receiver, path and generic action routes. A missed generic
lookup can retain a new instance while skipping the value arguments.
The controls check that a later hit narrows the argument and records
the action at the base path. At depth two, registering an empty impl
can succeed even though there is no fuel to declare a method.

[Recording setup](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyRecordingSetup.lean)
derives the local annotation and action-probe intervals from the
job's expression checks. A written range stays in the caller's mode.
An alias target or a specialized field uses its declaration unit.
`Rules.ofChecks` uses `Ordinary.modelLowering` with the same bound
checks as type registration. A direct fairness entry starts at
`checkDepth`. A fairness formula spends a step before the same
entry check. The [gate](../../formal/Pipeline/scripts/WholeBodyQuantTest.lean)
checks that difference on a resolved action and exercises both frame
projections without a premise for `lowerModel false`.

The remaining inputs to `ordinaryFromBodies` are `bounds`, `assign`,
`expr`, `temporal` and `fairness`. These are recursive checker
obligations. The three registry premises of `OrdinaryFrame` are
unchanged. `GuardSite.ofVisit` still needs the corresponding rules
for the instance and fallback, `InsideValue` and generated
`FallbackInputs`. Translation still needs `ValueInputsAt.inner`,
nested `TypeWrite.Survives`, `NeedsChildren`, `DomainIH`, picks,
frame preservation, general child translations and the final
`checkedSound` composition. The focused audits cover 551 reports
and four integration reports.

## Checkpoints 99 to 104, action dispatch and nested snapshots

[Steps](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyRecordingSteps.lean)
follows chained conditionals and scoped match arms. The step rule
keeps the receiver check even on a missed action probe. The
[block induction](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyRecordingActions.lean)
reuses these intervals at each smaller action depth.
[Let patterns](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyRecordingPatterns.lean)
bind tuple names directly. [Guard patterns](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyRecordingGuards.lean)
can instead follow a qualified constructor through an alias at its
declaration unit. Neither pattern check remains a parent premise.

For the shared `InsideValue.later` field, map keys advance through
the value check before the remaining pairs. A reused set pivot
precedes the entire element loop. Membership follows checker order,
including the width check after a literal and the domain-first path.
`SuffixWrite.next` passes the actual focus and depth to the statement
separation rule. The focused audits cover 542 reports and four
integration reports against induct-expr at `56751369`.

The remaining checker inputs to `ordinaryFromBodies` are `bound`,
`assign`, `BlockCalls.expr`, `BlockCalls.ty`, `BlockCalls.probe` and
`model` for `lowerModel false`. `GuardSite.ofVisit` still needs
`Rules`, `InsideValue` and generated `FallbackInputs`. The translation
obligations remain `ValueInputsAt.inner`, nested `TypeWrite.Survives`,
`NeedsChildren`, `DomainIH`, picks, frame preservation, general
child translations and the final `checkedSound` composition.

## Checkpoints 92 to 98, action and comprehension intervals

[Blocks](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyRecordingBlocks.lean)
and [Statements](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyRecordingStatements.lean)
compose the statement loop with the actual tail check. The action
probe can return no call after recording a receiver. Its interval
precedes the ordinary binding check on that route.

[Choices](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyRecordingChoices.lean)
checks the random domain before introducing the name. Both forms of
`any` use the [binder loop](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyRecordingDomains.lean)
in the action scope. A pattern note can affect the clash flag without
changing either observed expression table. The controls narrow an
integer in two arms, read the outer set again after scope exit and
show a conflicting write when an arm uses the protected span.

[Comprehensions](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyRecordingComprehensions.lean)
tracks the Boolean predicate of `choose`, optional filters and the
container-specific projection hint. A singleton map passes its key
hint to the domain. A tuple map checks the key inside the binder
scope, exits it and installs the projections for the value. The
[gate controls](../../formal/Pipeline/scripts/WholeBodyQuantTest.lean)
distinguish these recordings and check that the local names disappear.

`Rules.ofBodies` now derives callable registration from the type
traversal. Four inputs remain for the ordinary frame, namely `bound`,
`assign`, `blocks` and `model`. The block proof still needs the
recursive expression, pattern, action-call and step intervals.
`GuardSite.ofVisit` still requires checker rules, `InsideValue` and
generated `FallbackInputs`. Translation still needs `ValueInputsAt.inner`,
nested `TypeWrite.Survives`, `NeedsChildren`, `DomainIH`, pick and frame
obligations and the final `checkedSound` composition. The focused
audits cover 518 reports and four integration reports.

## Checkpoints 87 to 91, nested conditionals and declaration passes

[BodyRecordingIf](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyRecordingIf.lean)
derives separation of the nested stamps from the children of one
conditional. The outer stamp belongs to the enclosing value check.
The proof follows the inference pass, row checks and peeled final
branch, including the case where a generated stamp shares the
protected ordinary address.

[BodyRecordingPass](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyRecordingPass.lean)
uses the expression registry's assignment evidence for an ordinary
address. Checking only the constant's declared type would miss a write
at its initializer. The charged route gets the same fact from the
occurrence budget. [BodyRecordingConstants](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyRecordingConstants.lean)
consumes that evidence at the scheduled value check in the supplying
unit. The controls exclude an ordinary assignment at its own address
and allow the keyed observation at the same span.

[Rules.ofBodies](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyRecordingSetup.lean)
uses the expression lane's traversal of types and generic instances.
It accounts for initial declarations, derived fields, specs, constants
and named owners. The paired observer yields both `OrdinaryFrame`
projections using only signature, registered-body and direct-write
support for the history. [ordinaryFromBodies](../../formal/Pipeline/scripts/WholeBodyQuantTest.lean)
exercises that result with five checker inputs still explicit. The
focused audits cover 486 local and four integration reports.

Open inputs are the bounded integer and assigned expression bodies,
`register`, `blocks` and the body of `lowerModel false`. Thus
`GuardSite.ofVisit` still needs checker rules, an `InsideValue`
witness for its child and `FallbackInputs` on the generated route.
Other remaining obligations include `ValueInputsAt.inner`, nested
`TypeWrite.Survives`, `NeedsChildren`, `DomainIH`, pick and frame
obligations and final `checkedSound` composition.

## Checkpoint 86, indexed pairs and expression uses

With the expression rules at `74c10b29`, `PairInputs` and both arithmetic
controls quantify the checked side of `PairPosition`. `ValueInputsAt.meet`
passes the actual destination equality and produces `MeetInputs`.
Conditional, match and row cases use the expression lane's rules.
The scope extension takes inputs only for a visited `NestedScopes` path.

A full trace still reaches the collection proofs. A sibling or probe
can finish at the intrinsic stamp, without the expected-value check.
`ValueInputsAt.inner` keeps translation explicit for pending syntax at
those uses when there is no full trace. Both arithmetic controls and
the integration audit pass on the merged sources.

## Checkpoints 81 to 85, expression recordings and nested scopes

[Walks.inDeclaration](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyRecordingScope.lean)
checks a declaration in its home unit and restores the caller's
recording mode. A failed branch contributes no writes to the interval.
[BodyRecordingNodes](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyRecordingNodes.lean)
handles the intrinsic stamp alone and the stamp followed by an expected
check. The latter uses the actual intermediate mode. A generated Boolean
can occupy the same unit and span as an ordinary type and destination
without changing either lookup. The separate Int probe in literal-set
membership preserves the state outright.

[visitScope](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyQuantParent.lean)
transports receiver separation, tuple aliases and fresh temporaries
through increased temporary depth, named bindings, ordered patterns
and flat payloads. Against the extended expression paths the old proof
left eight cases open, including the held field of a computed spread.
[visitPosition](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyQuantCases.lean)
retains the statement witness once for both the parent and its children.
Flattened prefixes without a value check cannot use the statement rule.
The [controls](../../formal/Pipeline/scripts/WholeBodyQuantTest.lean)
cover 466 local results, with four further integration reports.

The intrinsic body still needs the mutual checker induction. Open
rules are `initial`, `register`, `derived`, `define`, `named`, `blocks` and
`lower`. The ordinary frame and `GuardSite.ofVisit` depend on them.
The generated fallback needs the registry inputs, and nested guard
children need their own `InsideValue` witnesses. The remaining quantifier
inputs include nested `TypeWrite.Survives`, `NeedsChildren`, `DomainIH`,
pick and frame obligations and the final `checkedSound` composition.

## Checkpoints 79 and 80, guard intervals

[BodyRecordingScope](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyRecordingScope.lean)
recovers the active scope exit from the charged occurrence's local
type write. The projection retains method signatures and registered
formula bodies. `Rules.charged` covers both observations for an ordinary
job and the instance observation for a queued job. `Rules.fallback`
splits the actual queue around a generated action, using ordinary
signature, registration and direct-write support. The generated body
can share the protected span.

[GuardSite.ofVisit](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyQuantWant.lean)
derives both outside intervals and return separation from an
`InsideValue` witness in the single guard. The
[scheduledGuardPlain control](../../formal/Pipeline/scripts/WholeBodyQuantTest.lean)
uses the guard's own check as that witness and allows a coercing return.
The audits cover 453 local and four integration results.

The shared checker induction is open for `Rules.initial`, `register`,
`derived`, `define`, `named`, `blocks` and `lower`. The ordinary type
frame and guard proof still take these rules. The generated fallback
takes the three registry inputs. Applying the result throughout a
literal tree also requires the corresponding checked child occurrences.

## Checkpoint 78, fixed-width arguments after ICR 12

[scannedFits](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyQuantCalls.lean)
combines the scan with the surviving type read. Both the immediate
and value routes check the signed result at that width. A direct
integer needs the read even though it needs no recursive translation.
For `contains_key` this leaves a `TypeWrite.Survives` obligation
at the actual key post-state. Committed set and map inputs recover
their operand writes at statement depth. A bit-set probe uses the
same checked elements even for a literal set. Plain negative endpoints
retain the translator's `negIntLit` overflow behavior.

The signed-byte set control covers both endpoints and the two
adjacent out-of-range values. The audits cover 445 local and four
integration results.

## Checkpoint 77, action scope boundaries

[BodyRecordingScope](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyRecordingScope.lean)
cuts a selected block at the actual entry and leave of its step loop.
`Rules.action` accounts for the two scope edits independently of what
the loop records. It derives the exit support itself for a slot
inactive in that block. Only the active case requires outgoing mode
and syntax support. `Walks.inUnit` restores the unit while retaining
the effects of the checker call made in that unit.

The [control](../../formal/Pipeline/scripts/WholeBodyQuantTest.lean)
recovers the keyed guard intervals in an ordinary action without an
exit premise. The audits cover 443 local and four integration results.
The checker rules, active exit and ordinary fallback for queued
actions are still open.

## Checkpoint 76, declaration loops

[BodyRecordingLoop](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyRecordingLoop.lean)
derives the spec rule from neutral state edits. It recovers the
installed spec's support from the entry read in its own unit.
The same loop proof handles imported givens, whose validation may
reject an input but performs no committed write. This reduces the
initial registration prefix to type declaration, constant declaration
and type definition.

The [control](../../formal/Pipeline/scripts/WholeBodyQuantTest.lean)
checks both observations of the resulting state, the protected
destination and source support for the updated specs.
The audits cover 437 local and four integration results.
The other checker rules and both consumer proofs remain open.

## Checkpoint 75, shared checker rules

[BodyRecordingPass](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyRecordingPass.lean)
recovers model and import support from the resolved input using only
entry signatures. The projection to models preserves their order.
`Rules.gaps` cuts the declaration pass at the registration input and
threads its output into derived declarations, specs and constants.
`Rules.selected` reconstructs the required source inputs for a charged
slot. `Rules.typeSlot` consumes the three ordinary registry inputs
conditional on the checker rules. No proof of those rules is assumed
as an axiom.

The [controls](../../formal/Pipeline/scripts/WholeBodyQuantTest.lean)
check this conditional signature, recover the resolved model without
a registered-body input, and distinguish a nested conditional's type
stamp in another unit from one at the protected address. The audits
cover 427 local and four integration results.

The full `OrdinaryFrame` and `GuardSite.outside` proofs remain open.
`Rules.initial`, `register`, `derived`, `specs`, `define`, `named`,
`blocks` and `lower` require checker induction. The selected guard
also needs its scope cut and exit support, with a separate ordinary
fallback argument for generated visits. The deeper `PendingWrite`,
general child translations and domain inputs are unchanged.

## Checkpoint 74, dispatch and block boundaries

[BodyRecordingVisit](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyRecordingVisit.lean)
opens a completed visit at the block selected by the checker.
`openVisit` needs an owner lookup rule only for a named ordinary
method. It separates the mark, receiver and parameter setup from
restoration of the caller, including a queued substitution.
`visits` reduces the other jobs to `Named` and `Blocks`.
`Gaps.block` carries the two outside intervals to the actual block
input and output, including the final effects update.

The [instance control](../../formal/Pipeline/scripts/WholeBodyQuantTest.lean)
opens a queued block without any named lookup hypothesis. It recovers
the key and instance mode and preserves the outgoing destination even
when that differs from the incoming value. The audits cover 416 local
and four integration results. The selected exit still needs its
mode and declaration support. Setup, model, named lookup and supported
block traversal remain open for both consumers.

## Checkpoint 73, intervals around a committed visit

[BodyRecordingSchedule](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyRecordingSchedule.lean)
splits the successful schedule at an actual selected occurrence.
`Gaps.chosen` uses the source charge once to obtain support for both
sides, including the model pass and queue pops. It permits a change
inside the selected job. A generated occurrence gets the keyed
result this way. Its ordinary fallback still needs separate support.

`ordinarySchedule` consumes the three registry inputs for source
support. The checker effects of setup, pops, model and jobs are still
premises. `GuardSite.outside` also needs the part of the selected
visit before and after its guard loop. The
[control](../../formal/Pipeline/scripts/WholeBodyQuantTest.lean)
observes both sides independently at a keyed destination.
The audits cover 408 local and four integration results.

## Checkpoint 72, registration inputs

[BodyRecordingSupport](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyRecordingSupport.lean)
uses the three registry premises at the actual registration boundary
and committed block entries. `ordinarySources` recovers signature and
formula body support for the filtered headers. It ties the registration
state to the four preceding calls in `declarations`. The signature
premise for an arbitrary impl still omits its method bodies.

For a guard, `selectedHeaders` uses the existing occurrence budget.
The keyed slot needs no ordinary occurrence charge. An ordinary slot
using this route still needs that charge. The
[controls](../../formal/Pipeline/scripts/WholeBodyQuantTest.lean)
exclude a formula-shaped method with overlapping body from the list
read during registration and exercise a keyed guard without a charge.
The audits cover 400 local and four integration results.
`GuardSite.outside` and `OrdinaryFrame` still need the checker traversal
and composition of the schedule around the selected visit.

## Checkpoint 71, same-span generated recordings

[BodyRecordingFrame](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyRecordingFrame.lean)
now admits overlapping ordinary type slots in instance and synthetic
mode. The stamp and expected call preserve both ordinary maps, even
when a literal narrows or a receiver acquires a destination.
`ordinaryBody` takes the direct-write premise at one visit and supplies
the block at its actual mode. A generated job needs no disjointness
proof for its body. A nested declaration can still return to ordinary
mode and needs its own support.

`ordinaryClear` and [`wantClear`](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyQuantWant.lean)
consume the same mode-indexed occurrence condition. The
[controls](../../formal/Pipeline/scripts/WholeBodyQuantTest.lean)
cover overlapping receivers and narrowed literals in all four mode
combinations. The ordinary branch rejects same-span exemption.
The audits cover 391 local and four integration results.
The schedule for `GuardSite.outside` and the three-input
`OrdinaryFrame` remain open.

## Checkpoint 70, committed interval pilot

[BodyRecordingFrame](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyRecordingFrame.lean)
parameterizes the observation and call conditions. The descent through
tuples, ranges and receivers uses the states of successful checker calls.
A failed attempt contributes no writes. Each value suffix starts after
the intrinsic body and includes its type stamp and expected call.
`ordinaryFrame` observes the ordinary type at the body's recording unit.
Its caller still supplies the proof for calls treated as a whole.

`SignatureSupport` covers impl type arguments and method signatures.
`RegisteredBodySupport` inspects formula entries in the callable table.
An omitted method can have formula return syntax without registering
its body. The pilot uses local expression occurrences and does not
require whole-file support or a lexical restoration premise.

[BodyQuantWant](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyQuantWant.lean)
instantiates the traversal with `wantFrame`. A complete literal check
can use the existing table equality proof. At a value suffix,
`writesHere` uses the actual recording bit, unit, mode, owner and span.
Only a matching write needs `NoDestination`. The proof handles the
ordinary insertion and the first instance insertion separately.

For a literal membership guard and a direct return, `guardChildren`
supplies the standalone `ProbeChildren` obligations at statement
depth. `framedGuardReady` obtains the parent and both operand
lookups without assuming final absence or either operand translation.
`GuardSite` still requires source separation and the prefix and suffix
intervals outside this action at the instance key and ordinary fallback.
The general schedule, including declarations, owner resolution, other
jobs and model lowering, remains open. This pilot does not discharge
`PendingWrite` for deeper checks or the other child and domain inputs
of `soundOfChildren`.

The [controls](../../formal/Pipeline/scripts/WholeBodyQuantTest.lean)
derive the child obligations for a receiver returned as Nat and exclude
overlapping source spans. In ordinary, instance and synthetic modes,
the checker records the Int receiver's Nat destination at a distinct
span, including inside a tuple. Reusing the probe span makes the
destination visible there. The type lookup uses the same tuple descent.
A separate control distinguishes an omitted method signature from its
unsupported body. The audits cover 383 local and four integration results.

## Checkpoint 69, direct callable visits

[BodyQuantCases](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyQuantCases.lean)
uses `BodyHistory.ordinaryFold` and `scheduledVisitTables` to prove
`directVisitTables`. For direct visits satisfying `LiteralJob`, both
coercion tables at the start of the first drain equal those at the end
of declarations. This includes missing signatures.

The [lookup control](../../formal/Pipeline/scripts/WholeBodyQuantTest.lean)
composes that result with the early drain for any instance key and
span. It stops at the input to model lowering and puts no condition
on the late queue. The audits cover 365 local and four integration
results. Declarations, lowering, named owner resolution and visits
outside `LiteralJob` remain open.

## Checkpoint 68, pending queues around model lowering

[BodyQuantCases](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyQuantCases.lean)
uses the checker’s drain induction to compose supported `LiteralJob`
visits, including jobs enqueued during the drain. `earlyQueueTables`
stops before model lowering. `lateQueueTables` starts with the output
of lowering and includes the final effects restoration.

The [queue controls](../../formal/Pipeline/scripts/WholeBodyQuantTest.lean)
exclude `NeedsChildren` at statement depth for a literal tree plain
after lowering, and preserve a lookup introduced by lowering even if
the same lookup was absent before it. The audits cover 363 local and
four integration results. Direct visits, declarations, model lowering
and unsupported jobs need their own proofs.

## Checkpoint 67, coercion tables across scheduled jobs

[BodyQuantCases](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyQuantCases.lean)
proves `scheduledVisitTables` from the actual position in the history.
A missing signature ends dispatch before owner resolution. Otherwise
`LiteralJob` supplies the owner law and the supported body syntax
for the dispatched block. Together these cover the visit from its
input to its output.

The [skipped method control](../../formal/Pipeline/scripts/WholeBodyQuantTest.lean)
needs no owner lookup premise despite the named owner in the header.
The audits cover 358 local and four integration results. The passes
between visits still need separate treatment.

## Checkpoint 66, coercion tables before scope entry

[BodyQuantCases](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyQuantCases.lean)
proves `visitStartTables` from the job key, owner resolution and
parameter installation. The `OwnerTables` obligation is specific to
ordinary methods whose named owner is resolved in the local unit.
No claim about alias or constant caches is needed for a free function
or for an instance job, which carries its owner.

The [entry controls](../../formal/Pipeline/scripts/WholeBodyQuantTest.lean)
check free function entry and carry a lookup across a complete literal
instance action, including its substitution. Named owners and writes
elsewhere in the schedule remain open. The audits cover 355 local and
four integration results.

## Checkpoint 65, committed visit outputs

[BodyQuantCases](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyQuantCases.lean)
proves `literalVisitTables` for the checked ordinary or instance job
at a schedule position. Both tables are preserved from block entry
through scope exit and restoration of the caller. `literalEntryTables`
uses selection and declaration correspondence to identify the
committed visit of a requested predicate or action.

The [entry controls](../../formal/Pipeline/scripts/WholeBodyQuantTest.lean)
carry a missing destination through an action with a fixed-width
membership guard and an ordinary fallback through a predicate. The
equalities begin after owner resolution and end at that visit's output.
Initial absence and the effects of later visits are still explicit.
The audits cover 352 local and four integration results.

## Checkpoint 64, refutable literal guards

[BodyQuantCases](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyQuantCases.lean)
uses the checked scrutinee, pattern and coverage query from a
`require let` head. Boolean and integer patterns leave the state
unchanged. [BodyQuantProbe](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyQuantProbe.lean)
exports `checkedProbeTables` for the fixed-width literal case.

The [guard controls](../../formal/Pipeline/scripts/WholeBodyQuantTest.lean)
compose a Boolean membership test with an integer pattern against
a fixed-width scrutinee. At width eight the unsigned pattern 255
succeeds without a coercion and 256 fails. Constructor patterns
remain outside this proof. The audits cover 348 local and four
integration results.

## Checkpoint 63, action bindings and draws

[BodyQuantCases](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyQuantCases.lean)
extends `LiteralStep` to unannotated literal bindings and single-name
`one_of` draws over literal trees. The binding proof follows the
negative action probe and the pattern writes. The draw proof
uses `BodyStmt.choiceRun` on the actual head, including the checked
set argument and the element binding.

The [shadowing control](../../formal/Pipeline/scripts/WholeBodyQuantTest.lean)
binds an integer and draws a Boolean at the same name. The binding
changes while the instance destination and ordinary fallback both
survive. Annotations remain outside this proof. The audits cover
346 local and four integration results.

## Checkpoint 62, literal and receiver action returns

[BodyQuantCases](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyQuantCases.lean)
proves `literalActionTables` through the return. Literal trees and
literal membership have a state-preserving negative action probe.
For a `self` return, the receiver type at the end of the checked
prefix must equal the expected state type.

The [receiver control](../../formal/Pipeline/scripts/WholeBodyQuantTest.lean)
runs one membership guard with two returns of the same integer
receiver. Returning it as an integer preserves absence. Returning
it as a natural records a destination. The audits cover 345 local
and four integration results.

## Checkpoint 61, action guard prefixes

[BodyQuantCases](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyQuantCases.lean)
splits an action suffix at the input to its return. `literalActionPrefix`
preserves both coercion tables across the actual loop of `require`
checks on literal trees and literal membership. It keeps the run of
the remaining step at that same state, with no restriction on the return.

The [repeated guard control](../../formal/Pipeline/scripts/WholeBodyQuantTest.lean)
checks the lookup after both occurrences. The return itself can still
write a coercion. The audits cover 343 local and four integration results.

## Checkpoint 60, unannotated value suffixes

[BodyQuantCases](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyQuantCases.lean)
proves `literalSuffixTables` by induction over the successful
`BodyStmt.Suffixes` run. Each unannotated let checks a literal tree or
literal membership and pushes the actual pattern writes. The tail
can use either form too. Both coercion tables retain their initial
contents through the entire suffix.

The [lookup control](../../formal/Pipeline/scripts/WholeBodyQuantTest.lean)
uses the value loop with a binding and a fixed-width membership
return. An absent lookup stays absent at any queried span. Initial
absence, other statements and checks after the suffix remain open.
The audits cover 341 local results and four integration results.

## Checkpoint 59, separate membership child premises

[BodyQuantCases](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyQuantCases.lean)
now checks `NeedsChildren` independently for the probe and domain.
For range membership this also applies to the lower and upper
endpoints separately. At statement depth the scan and actual visits
supply each plain literal translation. The upper endpoint uses the
recording flag after the lower check. Deeper membership visits and
nonliteral or coerced operands retain their premises.

The [mixed range control](../../formal/Pipeline/scripts/WholeBodyQuantTest.lean)
leaves just the upper translation open given a plain probe and lower
endpoint. The two-tree control now uses the parent case directly.
The audits cover 338 local results and four integration results.
Absence of recorded coercions before and after these intervals
remains explicit.

## Checkpoint 58, plain probes

[BodyQuantProbe](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyQuantProbe.lean)
proves `ProbeOrder.literalArgument` for a plain literal tree on
the left. Each order supplies the actual checker prefix and suffix
around the operand, including when the domain runs first. On the
literal-set branch, a plain tree under the integer expectation cannot
have intrinsic bit-vector type. This recovers the actual call to
`expectedV`. An explicitly suffixed probe remains outside this proof.

The [two-tree guard](../../formal/Pipeline/scripts/WholeBodyQuantTest.lean)
requires no operand translations or write survival hypotheses. The
audits cover 336 local results and four integration results. Applying
the probe proof in the general parent case remains separate.

## Checkpoint 57, literal membership domains

[BodyQuantCases](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyQuantCases.lean)
applies `NeedsChildren` to the domain in the membership induction.
At statement depth an ordinary value scan now uses the protected
domain trace directly. When a bit-set scan visits only elements,
[BodyQuantProbe](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyQuantProbe.lean)
uses `LiteralTree.bitInputs` at the list budget. A nested membership,
a nonliteral domain or a recorded coercion still requires child inputs.

The [set guard proof](../../formal/Pipeline/scripts/WholeBodyQuantTest.lean)
supplies only the probe translation at the layout and allowance of
the actual visit. The audits cover 334 local results and four
integration results. The probe itself still needs a translation
when it is not a direct fixed-width argument.

## Checkpoint 56, value scans of nested literals

[BodyQuantEntries](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyQuantEntries.lean)
proves `LiteralTree.ready` for a value scan using the checker run,
layout, recording flag and protected writes. This also applies to
a child without a statement path of its own. Boolean and integer
leaves use the actual recorded layout. Sets and maps use the same
trace proofs as the collection parent and each nested argument.

The [membership control](../../formal/Pipeline/scripts/WholeBodyQuantTest.lean)
derives a plain literal domain's element layout and both translations
in every probe order. The audits cover 332 local results and four
integration results. The next step is to use the result directly
in the membership induction, including when the scanner visits
only elements of a fixed-width set.

## Checkpoint 55, membership in the parent induction

[BodyQuantCases](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyQuantCases.lean)
uses `probeChildrenAtVisit` in `ValueInputs.cases`. At statement depth
the parent supplies the domain and probe recordings. For nonliteral
bit sets the same domain history also supplies element recordings,
including reuse of a pivot. For deeper membership expressions
`PendingWrite` retains those premises in
[BodyQuantProbe](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyQuantProbe.lean).

The [literal range guard](../../formal/Pipeline/scripts/WholeBodyQuantTest.lean)
uses only a reached visit, statement depth, the scan, and plain
lookups. The audits cover 328 local results and four integration
results. The general membership case still needs child translations
and absence of an outer coercion.

## Checkpoint 54, operand and endpoint recordings

[BodyQuantProbe](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyQuantProbe.lean)
now derives `ProbeOrder.writes` from the protected membership check.
The intrinsic probe slot survives the optional integer expectation,
including the path that skips it. Context-driven checks keep the
actual state after `needsContext`. In the domain-first order the
probe runs after the domain, while occurrence separation still
uses source order.

For ranges, `RangeVisit.endpoints` preserves descendants of both
endpoints. The [range guard](../../formal/Pipeline/scripts/WholeBodyQuantTest.lean)
recovers both writes and rules out the fixed-width shortcut without
assuming either recording. The audits cover 326 local results and
four integration results. `ProbeChildren` still requests the writes
until the parent induction supplies them.

## Checkpoint 53, membership in predicates and guards

[BodyQuantCases](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyQuantCases.lean)
carries a protected descendant through the actual statement prefix
and suffix for both predicates and actions. This covers Boolean
guards and predicate tails after bindings. `membershipInsideAtVisit`
uses that fact at either statement depth. The set proof now also
works for empty sets.

The [guard control](../../formal/Pipeline/scripts/WholeBodyQuantTest.lean)
uses the intrinsic probe write followed by the literal set check
to derive survival at the probe's own post-state. The audits cover
322 local results and four integration results. Deriving the operand
writes for every `ProbeOrder` remains separate.

## Checkpoint 52, literal membership and coercion tables

[BodyQuantProbe](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyQuantProbe.lean)
proves `membershipTables` for a literal-tree domain and a literal-tree
or fixed-width probe. `ProbeOrder.tables` follows both context-driven
orders. On the integer-set path, a fixed-width probe uses the
intrinsic visit from [BodyQuantLiterals](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyQuantLiterals.lean).
When the checker also calls `expectedV`, those two actual calls
recover the full probe check.

The [controls](../../formal/Pipeline/scripts/WholeBodyQuantTest.lean)
prove an ordinary fallback survives a fixed-width probe and exercise
all three orders with prior ordinary and instance entries. The audits
cover 320 local results and four integration results. The equality
covers the membership check itself. It does not establish absence
before the visit or protection from later writes in other checks.

## Checkpoint 51, nested coercion tables

[BodyQuantLiterals](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyQuantLiterals.lean)
proves `LiteralTree.tables` by induction on arbitrarily nested sets
and maps with Boolean or integer leaves. The two map operands use
their actual target types and successive states. The set proof uses
the pivot search and loop from checkpoint 50. No initial absence is
required. `LiteralTree.wantAtRec` consequently preserves the lookup
at any unit and span, including an ordinary fallback on an instance
miss. A pre-existing coercion can still be visible after the check.

The [duplicate-key control](../../formal/Pipeline/scripts/WholeBodyQuantTest.lean)
checks the second update against the translated prefix, verifies it
takes the guarded branch, and translates the map of integer sets.
A separate run with prior destinations checks instance precedence,
fallback and absence. The audits cover 316 local results and four
integration results. Coercion reads before and after the tree still
need to be connected to the committed caller.

## Checkpoint 50, nested set pivot selection

[BodyQuantLiterals](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyQuantLiterals.lean)
now houses `LiteralTree` and `pivotInBounds` alongside the checker
loops. `LiteralTree.probe` and `LiteralTree.pivotState` show that
looking for a pivot preserves the entire input state. The set loop
uses the chosen index and a preservation proof for each element.
This covers the preliminary check, its reuse and fresh checks.

The [pivot control](../../formal/Pipeline/scripts/WholeBodyQuantTest.lean)
checks the second index after nested empty braces and an exhausted
search. The singleton-map comment now identifies its direct update.
The audits cover 314 local results and four integration results.
Preservation for recursive map and set visits is the next step.

## Checkpoint 49, literal trees in the parent induction

[BodyQuantCases](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyQuantCases.lean)
uses `collectionOfScan` in both literal branches of
`ValueInputs.cases`. A reached plain literal tree at statement
depth now uses only the value scan. `NeedsChildren` retains the
indexed obligations for deeper visits and expressions outside
the plain tree, including children with recorded coercions.

The [controls](../../formal/Pipeline/scripts/WholeBodyQuantTest.lean)
characterize the exact residual condition for an integer singleton
and show that a receiver still requires the child proof at any
depth. The audits cover 310 local results and four integration
results. Earlier and later coercion reads, nonliteral operands,
and writes at deeper positions outside these trees remain open.

## Checkpoint 48, recursive literal inputs

[BodyQuantEntries](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyQuantEntries.lean)
proves `LiteralTree.input` by induction over sets and maps with
integer or Boolean leaves. Each child inherits `WritesInside` at its
actual checker interval, including a reused pivot. A guarded update
extends the translation environment and preserves the scanner caller.
The operand check and scan supply the two recursion budgets.

[BodyQuantCases](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyQuantCases.lean)
derives `Ready` for the whole collection at either statement depth.
The [map of integer sets](../../formal/Pipeline/scripts/WholeBodyQuantTest.lean)
needs the reached visit, depth, scan and absence of coercions, with
no operand survival or child translation premise. The audits cover
307 local results and four integration results. `ValueInputs` still
needs to select this case in the parent induction.

## Checkpoint 47, nested recordings through set elements

[BodyQuantEntries](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyQuantEntries.lean)
lifts an `InsideValue` for a descendant of a set element. The
certificate starts and ends at the preliminary check for a reused
pivot, or at the fresh iteration for any other element. Its cost
excludes writes from other indices and the outer set wrapper.
[BodyQuantCases](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyQuantCases.lean)
commits that recording at a nonempty statement set.

The [map-in-set proof](../../formal/Pipeline/scripts/WholeBodyQuantTest.lean)
extracts the checker call and surviving type write for an arbitrary
key in a map at any set index. The audits cover 302 local results
and four integration results. Nested literal translations still
need the committed recordings threaded to their child inputs.

## Checkpoint 46, nested recordings through map entries

[BodyQuantEntries](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyQuantEntries.lean)
lifts a shared `InsideValue` from either operand of a map entry.
Its endpoints must be the actual input and output of that operand.
The occurrence cost now follows the selected descendant through
the operand, leaving the other operand and both lists disjoint.
[BodyQuantCases](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyQuantCases.lean)
commits that descendant at a statement map.

The [set-in-map proof](../../formal/Pipeline/scripts/WholeBodyQuantTest.lean)
recovers the surviving write of any indexed set element in the
value of any map entry, including a reused pivot. The audits cover
299 local results and four integration results. A set surrounding
a deeper write still needs the corresponding lifting rule.

## Checkpoint 45, nested map translations

[BodyQuantLiterals](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyQuantLiterals.lean)
derives `ChildValue` for a map from the same indexed operand facts.
`MapChildren` and `EntryInput` carry the scanner context separately.
The translated prefix, key and choice of direct or guarded value
always use the actual translation context. The original caller
supplies the scan and recording reads through both levels.

The [nested map proof](../../formal/Pipeline/scripts/WholeBodyQuantTest.lean)
covers a Boolean map used as a map entry, including both guarded
updates, without a child translation premise. The audits cover 296
local results and four integration results.

Open obligations include `BodyStmt.TypeWrite.Survives` for nested
and endpoint writes, earlier and later `wantAtRec` reads, skipped
`bvAt` prefixes in `ChainInputs` and `DifferenceInputs`, and
`ChildValue` for other computed or coerced operands. `OperandValue`,
`EndpointInput`, listed `TypedInputs`, `DomainIH`, binder frames
and `PickInputs` remain explicit. The final assembly still requires
`BodyLayout.Remaining`, `ExpressionInputs`, `BodyStmt.LetLookups`,
`BodyStmt.RhsChildren`, `BindingInputs` and `ActionInputs`.

## Checkpoint 44, nested set translations

[BodyQuantLiterals](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyQuantLiterals.lean)
derives `ChildValue` for a set operand from its checked trace,
surviving type, coercion read and element obligations. The scan
uses the original caller. Translation uses the current environment
including any entry temporary. For nonempty bit-vector sets,
`ChildValue.ofReady` recovers the list at the argument allowance.

The [Boolean set entry](../../formal/Pipeline/scripts/WholeBodyQuantTest.lean)
exercises both actual key branches without an element translation
or element survival premise. The audits cover 294 local results
and four integration results. Nested collection writes, coercion
reads outside the visit and general computed children remain open.

## Checkpoint 43, coercion tables across literal checks

[BodyQuantLiterals](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyQuantLiterals.lean)
proves `mapNoDestination` and `setNoDestination` for arbitrary
children. The outer checks add no coercion after the body. In a
scalar literal collection, `atomicMapTables` and `atomicSetTables`
also cover the entire body, including pivot selection and reuse.
Both the ordinary and instance tables equal their input tables.

The [controls](../../formal/Pipeline/scripts/WholeBodyQuantTest.lean)
preserve absence for an expected map and preserve a prior ordinary
destination when an instance lookup misses. The audits cover 290
local results and four integration results. Actual absence before
entry, protection after the visit, and computed child effects still
need proofs. Type-slot survival by itself does not provide these.

## Checkpoint 42, specialize set children

[BodyQuantCases](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyQuantCases.lean)
uses `setChildrenAtVisit` in the parent induction. It extracts the
checker run from the literal operand, carries the selected write
through the set and its caller, and supplies the recording at
`elementPost`. Only nested sets still need an element recording
premise on this path. Membership probes have a separate path.

The [statement-set proof](../../formal/Pipeline/scripts/WholeBodyQuantTest.lean)
derives readiness of plain Boolean and integer elements from the
parent visit and scan, with no survival or translation premise. It
still uses absence of recorded coercions. The audits cover 283 local
results and four integration results.

## Checkpoint 41, set elements in checker order

[BodyQuantEntries](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyQuantEntries.lean)
uses the index in the occurrence walk to isolate an element from
every other position. `elementSnapshot` protects a reused pivot from
its preliminary check through the entire loop. For a fresh element
it accounts for any different pivot, the exact prefix and the
suffix. `setElementInside` carries the write through the outer set.

After merging whole-bodies through `f7fce1bb`, both sets and maps
use the shared `BodyLayout.InsideValue` and `MatchSlot.wrapInner`.
The [controls](../../formal/Pipeline/scripts/WholeBodyQuantTest.lean)
exclude two identical elements sharing one occurrence and extract
the same post-state for an indexed check and its recording. The
audits cover 281 local results and four integration results.
Committed set writes still need to reach `SetChildren`.

## Checkpoint 40, inferred map entries

[BodyQuantCases](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyQuantCases.lean)
lifts the child recording through a matching guard or the first
unannotated predicate let. A guard uses the refutable pattern check
and missing-case computation. A predicate let uses `letPatternAt`.
Both paths preserve the operand through later statements and the
committed caller. `entryWritesAtVisit` also covers the returned map.
The `MapChildren` recording condition is now just `PendingWrite`
at the parent depth.

The [inferred-map proof](../../formal/Pipeline/scripts/WholeBodyQuantTest.lean)
extracts the actual checks and surviving writes for any pair at
either statement depth. The audits cover 273 local results and four
integration results. Nested maps, set elements and endpoint writes
remain open, along with absence of coercions and recursive child
translations.

## Checkpoint 39, specialize returned map children

[BodyQuantLiterals](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyQuantLiterals.lean)
makes the recording premise in `ArgumentInput` conditional. Both
value branches keep the context selected by the translated prefix
and key. In [BodyQuantCases](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyQuantCases.lean),
`mapChildrenAtVisit` supplies both operand writes from the committed
return. A shallow map cannot satisfy a Boolean expectation. Inferred
and nested maps still require their recording history.

The [returned-map proof](../../formal/Pipeline/scripts/WholeBodyQuantTest.lean)
derives readiness for all plain scalar entries from the parent visit,
scan and absence of coercions. It takes no survival or recursive
translation premise. The audits cover 271 local results and four
integration results. Earlier and later coercion reads and general
child translations remain open.

## Checkpoint 38, committed writes for returned maps

[BodyQuantCases](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyQuantCases.lean)
lifts both operand snapshots through the return and the committed
action. `returnedEntryWrite` uses the actual map prefix and suffix,
with the key post-state as the value input. For a literal map the
negative action probe leaves the state unchanged.

The [last-entry proof](../../formal/Pipeline/scripts/WholeBodyQuantTest.lean)
recovers both checker states from the returned map, with no survival
or translation hypothesis. The audits cover 269 local results and
four integration results. The next step is to specialize the child
obligations at those visits. Nested maps and set pivots still need
their enclosing recording history.

## Checkpoint 37, inner map recordings

[BodyQuantEntries](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyQuantEntries.lean)
splits the occurrence walk at an indexed literal map entry.
`entryRoom` isolates either operand from the other, both surrounding
lists and the outer map. `mapEntrySnapshot` follows the same
`pairLoop` prefix as the translation proof. It protects the key
through the value check, then either write through the remaining
pairs and the map's own type and coercion checks.

The [shared-span control](../../formal/Pipeline/scripts/WholeBodyQuantTest.lean)
rules out charging one occurrence for a key and value that reuse a
span, even for equal integers. The audits cover 267 local results
and four integration results. The snapshot is local to the entire
map check. Its transport to the committed visit and final lookup
in `ArgumentInput` remains open.

## Checkpoint 36, committed action writes

[BodyQuantCases](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyQuantCases.lean)
now derives the write at an ordinary action return and a Boolean
guard, both at the root and after a statement prefix. The proof
follows the selected committed entry. It protects the actual write
through the suffix, scope exit and subsequent visits. For returns,
the action probe must produce `none` and the value check starts in
the probe's post-state.

`PendingWrite` now covers only visits below `checkDepth-2`.
The [return proof](../../formal/Pipeline/scripts/WholeBodyQuantTest.lean)
takes no write hypothesis and the depth control keeps the next
nested level open. The audits cover 262 local results and four
integration results.

The nested and endpoint `BodyStmt.TypeWrite.Survives` obligations
remain, as do the prior and later coercion reads, `ChildValue`
for recursive arguments, `OperandValue`, `EndpointInput`,
`TypedInputs`, `DomainIH`, binder frames and `PickInputs`.
The shared statement, checker judgments, selection and fuel limits
are unchanged by these quantifier proofs.

## Checkpoint 35, child translations for literal collections

[BodyQuantLiterals](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyQuantLiterals.lean)
derives the argument translation in `MapChildren` and `SetChildren`.
`LiteralOperand.argument` uses the scan at the indexed allowance.
Boolean and integer leaves with no recorded coercion take no
recursive hypothesis. Direct bit-vector literals still bypass the
value visit. A nonempty fixed-width set takes the list translation
one step below the argument, while empty braces use the value.

`elementPost` selects the preliminary write for a reused pivot and
the current write for a fresh element. `EntryInput` keeps the scan
in the parent context and uses the environment selected by the
actual translated prefix and key for the value. The [checks](../../formal/Pipeline/scripts/WholeBodyQuantTest.lean)
derive all Boolean set children and both atomic entry branches
and distinguish the fixed-width override from the ordinary path.
The audits cover 261 local results and four integration results.

`ArgumentInput` still needs `BodyStmt.TypeWrite.Survives` for
unsuffixed literals outside the direct bit-vector branch. It asks
for `ChildValue` at the paid visit for other syntax and for leaves
with a recorded coercion. The example with the immediate post-state
does not cover preservation through later checker writes.

## Checkpoint 34, coercion recording through checked visits

[BodyQuantLiterals](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyQuantLiterals.lean)
proves `destinationTables` from the actual intrinsic and expected
checks. Under `NoDestination` neither check changes the ordinary
or instance coercion table after the body returns. This includes
a nonnegative literal meeting Nat. `atomicTables` covers the entire
Boolean or integer visit, including the body. `pairTables` extends
that result to any map prefix of such keys and values.

The [map proof and checks](../../formal/Pipeline/scripts/WholeBodyQuantTest.lean)
derive absence at the post-state of a context-free literal map
from absence before the map. They distinguish literal narrowing
from a computed Int meeting Nat and preserve an earlier ordinary
coercion even after an instance type write. The audits cover
255 local results and four integration results.

Absence before a visit and preservation through the rest of the
checker run remain separate. `wantAtRec` at the final state still
requires both reads. The type slot alone cannot justify it.

## Checkpoint 33, collection type writes at statement positions

[BodyQuantCases](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyQuantCases.lean)
derives `BodyStmt.TypeWrite.Survives` from selection and the committed
expression slot at predicate tails, initial unannotated value lets and
matching guards. The proof bounds checker depth by induction on
`VisitPath`. A flattened left prefix can retain its parent's depth
only at a skipped visit. The true visit index excludes that case.

The literal and comprehension rules ask for the outer type write
only under `PendingWrite`, at deeper
positions or at an action guard or return with an expected type.
The [layout check](../../formal/Pipeline/scripts/WholeBodyQuantTest.lean)
uses the recorded type at a matching guard with no survival hypothesis.
The control keeps the obligation for a nested child and an action
return. The audits cover 250 local results and four integration results.
The inner operand writes, coercion reads and child translations are
separate obligations.

## Checkpoint 32, flattened subtraction

[BodyQuantArithmetic](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyQuantArithmetic.lean)
reconstructs `DifferenceRun` from `typedChainAt`. The first pair uses
`pairAt` and each subsequent sibling uses `pairRhsAt` with the actual
accumulator. An integer result propagates back through the chain.
The first pair's expressions run six checker steps below the bound,
later right operands five. The scanner follows the original syntax,
giving each left value two fewer units and each right value three fewer.

The [three-term proof](../../formal/Pipeline/scripts/WholeBodyQuantTest.lean)
uses the writes at the leaves and the width and coercion reads at
the skipped prefix. For `9 - 5 - 3`, five scan units fail at `5`,
six cover the visit and eight at `trBound` produce `1`. The audits
cover 247 local results and four integration results.

`DifferenceInputs` still requires `BodyStmt.TypeWrite.Survives`
at the checked writes, absent coercions at the subtraction spans,
absent widths at skipped prefixes and `OperandValue` for non-plain
leaves. The broader `TypedInputs` and `DomainIH` obligations remain
for other computed endpoints, listed types and value domains.

## Checkpoint 31, checked subtraction operands

[BodyQuantArithmetic](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyQuantArithmetic.lean)
recovers the pair six checker steps below an integer subtraction
endpoint when the left operand is not itself a subtraction.
An integer result of `binaryValuesAt` forces an integer scalar on
the left. The pair check gives the same scalar on the right.
The proof uses survival at those two writes to rule out fixed
widths. The larger value budget stays with the left operand even
when the right runs first. The parent coercion read and translations
of non-plain children at their own visits remain explicit.

The [right-first proof](../../formal/Pipeline/scripts/WholeBodyQuantTest.lean)
checks the product before the literal in `4 - (5 * 6)`. It needs
neither a product width premise nor a child term. The set difference
control checks without an integer expectation and fails at the
whole expression when used as a bound. A left-nested difference
uses `typedChainAt` and still needs a separate argument.
The audits cover 245 local results and four integration results.

## Checkpoint 30, integer subtraction

[BodyQuantArithmetic](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyQuantArithmetic.lean)
uses the width probe on both operands. In the ordinary case, after
any parent coercion, the left value gets two fewer units and the right
value gets three fewer. Both are one level deeper. A translated
integer on the left rules out set difference. The endpoint rule
requires no parent coercion, no operand widths and the value
translations of non-plain children at those exact visits. Plain
literals supply their own values.

The [product difference](../../formal/Pipeline/scripts/WholeBodyQuantTest.lean)
needs no child translation premise. For `(4 * 5) - 6` the scan needs six
units and `trBound` needs eight. For `4 - (5 * 6)` they need seven and
nine. Each shorter scan stops at the first factor. Giving the right
literal a fixed width in an altered recording forces the left product
through an expected type and costs one extra unit. The audits cover
243 local results and four integration results.

## Checkpoint 29, flattened arithmetic bounds

[BodyQuantArithmetic](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyQuantArithmetic.lean)
follows `ArithSpine` by induction. The checker visits the first leaf
and the successive right operands at one depth. The scanner
visits the original syntax. Each branch consumes one scan level and
three fuel units before its operands. The proof carries recording
mode through each actual check and requires survival at those writes.
At a skipped prefix it requires the absence of a width and a coercion.
Translations of non-plain leaves remain explicit at their own visits.

The [three-term proof](../../formal/Pipeline/scripts/WholeBodyQuantTest.lean)
needs survival at the three leaves alone. For `4 + 5 + 6` the
checker records the leaves and final result and skips `4 + 5`.
A control inserts a width at the skipped span. The scan still
succeeds, but translation fails. Inserting a coercion there instead
makes the scan run out of fuel at the first leaf. The controls alter
a recorded state solely to test the proof premises. The audits cover
239 local results and four integration results.

## Checkpoint 28, the two operand orders

[BodyQuantArithmetic](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyQuantArithmetic.lean)
recovers the pair checked by a non-flattened arithmetic endpoint.
`PairPosition` fixes the operand's starting state and expected type.
The second check uses the first one's post-state, in either order.
Survival of each actual type write rules out a fixed width. A plain
literal then translates directly. Another operand still requires
its value translation at the visit derived from the scan. A chain
of the same operator on the left is outside the pair rule.

The [right-first proof](../../formal/Pipeline/scripts/WholeBodyQuantTest.lean)
uses a literal plus a product. The left write is needed only after
the checked product. Both the product and sum translate without
a child term premise. The controls put the product on either side.
Six units fail at the first factor. Seven cover the value scan and
nine cover `trBound`. The audits cover 237 local results and four
integration results.

## Checkpoint 27, arithmetic operand visits

[BodyQuantArithmetic](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyQuantArithmetic.lean)
derives both operand visits from the scan of an addition, multiplication,
division or remainder. After any parent coercion, each operand gets the
same allowance minus three at one smaller scan depth. The saved unit,
owner and annotation context stay in scope. A successful fixed-width
literal site can bypass a value visit, so both ordinary width reads
are explicit. Two plain literal operands now discharge the endpoint
without an extra fuel premise.

The [controls](../../formal/Pipeline/scripts/WholeBodyQuantTest.lean)
derive a range with a literal lower bound and a sum as the upper bound.
Three units fail at the first ordinary operand. Making only the first
literal fixed-width moves the failure to the second. Two fixed-width
literals fit at three units without a recursive value visit. Ordinary
literals need four units, or five with a parent coercion. The audits
cover 234 local results and four integration results.

## Checkpoint 26, computed endpoint children

[BodyQuantParent](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyQuantParent.lean)
recovers the exact integer check for a computed bound. Only a bare
integer payload can result from folding. For other shapes the scanned
expression is the one the checker ran. The child still supplies its
value translation at the checked layout, in the saved scope and at
the scanner's expression allowance. The parent proves the layout is
integer and pays the extra unit for `trAt` using the positive visit
budget.

The [sum example](../../formal/Pipeline/scripts/WholeBodyQuantTest.lean)
derives that child for two plain operands at eight units of domain
fuel. With five units at `trBound` the sum fails. Six produce the
integer seven for `3 + 4`, with exclusion still pending. The audits
cover 232 local results and four integration results.

## Checkpoint 25, the first endpoint write

[BodyQuantParent](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyQuantParent.lean)
uses `BodyLayout.endpointSource` to recover the integer check behind a
saved bound. Recording stays on through both instance queues. The
original expression and the stored payload share a span even if the
checker folded an exclusive literal. When the type write at that span
survives, the checked integer layout excludes a fixed-width read.
A literal then needs only the separate no-coercion read. Survival is
required for the selected writer alone. Computed endpoints still need
their child translations.

The [controls](../../formal/Pipeline/scripts/WholeBodyQuantTest.lean)
use one write for both sides of a range. An exclusive `6` followed
by an inclusive `5` in another unit keeps the first span and owner.
A coercion at the later site has no effect. A coercion at the first
site blocks the plain translation. The minimum signed 64-bit integer
retains the exclusive flag and gives an empty range without underflow.
The audits cover 230 local results and four integration results.

## Checkpoint 24, plain integer range endpoints

[BodyQuantParent](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyQuantParent.lean)
proves the integer child translation for an unsuffixed literal and
its direct negation. Both need a single value visit. The read uses
the saved unit and owner at the outer span. A coercion, a fixed-width
layout or another expression still requires the translation for that
specific visit. Frame and recording obligations remain explicit.

The [controls](../../formal/Pipeline/scripts/WholeBodyQuantTest.lean)
derive the nested map example from plain endpoint records alone.
A fixed width on the inner numeral leaves direct negation unchanged.
Moving it to the outer span or recording a coercion there excludes
the literal rule. Two units fail at `trBound`, while three translate
the negative integer. The audits cover 226 local results and four
integration results.

## Checkpoint 23, typed set and map domains

[BodyQuantParent](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyQuantParent.lean)
proves `scannedTypeDomain` by induction on the domain allowance.
Each set or map spends two units before its children. For a map the
scanner visits the key and value domains once each. The translator
uses that same value scan twice, first in the outer environment and
then under the generated key set. The two child translations have
separate obligations in exactly those environments.

[BodyQuantSets](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyQuantSets.lean)
retains the element type in both branches of the powerset translation.
The [regression](../../formal/Pipeline/scripts/WholeBodyQuantTest.lean)
derives a Bool-keyed map of sets of integers from a successful domain
scan and its four endpoint translations. This leaves the terms for
listed products, variants, options and nominal types open. The local
audit covers 223 results, with four more in the integration audit.

## Checkpoint 22, nested range visits

[BodyQuantLookup](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyQuantLookup.lean)
uses the shared [domain size calculation](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyDomainSize.lean)
to handle ranges inside collections, products and variants.
A successful count implies that every listed endpoint has a record.
`Sizing.accounts` then supplies the visit at each listed fuel value.
`EndpointVisit` now takes the expression budget directly, so the
same key can appear with different allowances.

[BodyQuantParent](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyQuantParent.lean)
passes the count and these visits to the remaining typed domain
translation obligations. For a direct range, the two integer
translations are still explicit children. This step proves no
general theorem that finite types translate from a count alone.

The [controls](../../formal/Pipeline/scripts/WholeBodyQuantTest.lean)
reuse a range both directly and inside a set in a tuple and a map.
The two occurrences receive three and one units. Removing one unit
exhausts the second occurrence, even when an earlier factor is empty.
The audits cover 219 local results and four integration results.

## Checkpoint 21, typed range endpoints

[BodyQuantLookup](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyQuantLookup.lean)
retains the successful `sizeOfDomain` run at each typed binder.
`BinderScan.rangeVisits` uses that run to recover both recorded
expressions with their own unit, owner and saved type scope. The
binder index and two dispatches determine the allowance at `typeDom`.
Both endpoints then use that allowance minus four. Each successful
visit proves that at least one unit remains.

[BodyQuantParent](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyQuantParent.lean)
uses these visits in the ordinary, named map and recursive sum paths.
For a range, `TypedInputs` now asks for the two integer translations
under the actual bound records. `scannedRange` derives the set term
from those children. Translation clears locals and the receiver.
Only the upper flag affects the resulting bounds.

The [controls](../../formal/Pipeline/scripts/WholeBodyQuantTest.lean)
use a range in second position. Seven units exhaust fuel at the
lower site. Eight reach the upper site and distinguish a missing
record from an owner-specific conflict. Translation at the resulting
five units decrements the exclusive upper bound once. The local
audit covers 217 results.

## Checkpoint 20, checked draw operands

[BodyQuantParent](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyQuantParent.lean)
recovers `DrawCheck` from the enclosing expression check. The operands
are positional and checked at depth four less than the call. The
second operand finishes before the enclosing call records its type.
`DrawCheck.layouts` strips the outer set at one extra layout step so
the element retains the full layout allowance under an annotation.

An `any` map draw skips scanning the call. `DrawCheck.domainLayout`
uses the two scanned set arguments to derive the map layout, subject
to survival of their respective records. `AnyInputs` now passes the
actual operand checks and layouts to the translation obligations.
The post-frame, record survival, child terms and pick reads remain
open.

For `one_of`, [BodyQuantCases](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyQuantCases.lean)
applies the same operand proof with the checked annotation and
element layout. The statement binding proof and its audit moved out
of the whole-model imports. The local audit covers 213 results and
four checks remain in the integration audit.

The [controls](../../formal/Pipeline/scripts/WholeBodyQuantTest.lean)
distinguish the two writes from the enclosing call, accept a matching
map annotation and reject swapped key and value types. A named
argument passes the syntactic draw test and fails the checker.

## Checkpoint 19, shared choice dispatch

[BodyQuantLookup](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyQuantLookup.lean)
uses the shared `choiceRun` equation for arm fuel and indexed binder
visits. `choiceInputsRun` gives the input at its own index. The
ordinary branch uses `choiceOrdinary` to recover the singleton domain.
The map branch and `one_of` use one proof of the closed-pick allowance.
An `any` binder first pays one unit from its indexed budget.

[BodyQuantParent](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyQuantParent.lean)
proves `choiceDispatch` in both directions. The shared `ChoiceMap`
judgment and the translator's `mapsBinder` agree on the two operands.
This replaces the lane's copy of the scanner's map recognizer.
Positional arguments are a separate checker obligation.

The [control](../../formal/Pipeline/scripts/WholeBodyQuantTest.lean)
swaps a two-key map draw and an ordinary binder. Twelve units cover
the draw in first position. In second position it needs thirteen.
The local axiom audit covers 209 results.

## Checkpoint 18, recording at literal operands

[BodyQuantLiterals](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyQuantLiterals.lean)
packages the actual checker call, recording mode, layout and indexed
scan in `LiteralOperand`. A map key starts after the checked prefix.
Its value starts after that key. For sets, `ElementCheck.operand`
keeps the original pivot search and check when the loop reuses
a result. A fresh element uses the state after the loop prefix.

[BodyQuantProbe](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyQuantProbe.lean)
derives recording at the right operand for each membership order.
This supplies the same element proof when a fixed-width set skips
the outer value translation.

For a recursive operand, `LiteralOperand.value` recovers the value
scan at one less fuel. Only an unsuffixed integer or its negation
can take the scanner's immediate bit-vector branch. In that case
the write must survive to rule out a conflicting lookup. This
remains a conditional law. Recording alone cannot ensure it.

The [controls](../../formal/Pipeline/scripts/WholeBodyQuantTest.lean)
distinguish the pivot's post-state from the state after the earlier
empty element, then check the next write. They also check the
separate writes of a second map key and value. The local axiom audit
covers 208 results.

## Checkpoint 17, element and pair layouts

[BodyQuantLiterals](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyQuantLiterals.lean)
proves that joining siblings preserves layout at the same fuel, even
when the checker widens nested `Nat` leaves. `ElementCheck.layout`
uses the recorded pivot or a fresh check with its actual expectation.
It covers a supplied expectation and the first element fixing the
type when no pivot was found. Both set translation paths now pass
the element's layout to the recursive obligation.

For a map, `mapResultLayout` connects the loop's final expectations
to the result type. `pairLayouts` follows the actual suffix from an
indexed pair. Together they provide the key and value layouts to
`MapChildren`, including when only one side widened.

The [controls](../../formal/Pipeline/scripts/WholeBodyQuantTest.lean)
check key-only and value-only widening, unchanged and widened sets,
and a set of tuples. They check both the inferred type and translated
layout. The local audit covers 205 results. These layout equalities
do not establish survival of the children's type records.

## Checkpoint 16, map entry contexts

At `12ead1e7` the value child had to translate in both the caller's
environment and the environment extended with the entry variable.
Only one of those contexts occurs at a given pair. For a local control,
put an integer receiver at `c.temp "entry"` and read it as the first
value. The direct translation succeeds. The other context replaces
that receiver with a pair. This tests the local premise independently
of the receiver separation available at a whole-body entry.

[BodyQuantValues](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyQuantValues.lean)
recovers the private branch test as the Boolean witness in
`entryChoice`. Lean checks the defining equation of `trEntries`
by reduction for every suffix. `entryStep` proves that the selected
update gives the same accumulator before every suffix.
[BodyQuantLiterals](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyQuantLiterals.lean)
uses that accumulator after the exact same prefix as the checker.
The value child receives only the selected context and the actual
translated key. Direct fixed-width keys and values need no recursive
child translation.

The [controls](../../formal/Pipeline/scripts/WholeBodyQuantTest.lean)
include `firstEntryReceiver`, which proves the first value translates
and the old extra obligation fails. The executable checks distinguish
a visibly fresh second key from a duplicate with the overlapping slot,
then translate both with a separate receiver. This establishes which
context translates each value. Runtime rejection of a duplicate is a
separate property. The local axiom audit covers 201 results.

## Checkpoint 15, mixed set membership

[BodyQuantLiterals](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyQuantLiterals.lean)
uses `setElementTerms` for a standalone literal and for a set visited
directly at a fixed-width element type. A recursive child now receives
the exact prefix, actual element check or prechecked result, suffix,
and indexed type scan. A directly encoded positive or negative integer
needs no child proof at a fixed width.

In [BodyQuantProbe](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyQuantProbe.lean),
`ProbeOrder.right` retains the set's input state and expectation for
each order. `checkedBitChildren` inverts that check down to the
`sameTypeAt` loop. A nonempty set at operand fuel `k` visits element
`i` at `k-2-i`. Empty sets still take the ordinary expected-type path.

The [fuel controls](../../formal/Pipeline/scripts/WholeBodyQuantTest.lean)
start with a prechecked signed byte. At the second position, an
unsuffixed negative integer needs six units for the complete probe.
A suffixed byte needs seven. Both scanner and translator reject one
less in each case. The local audit covers 199 results. The five
integration checks and the general body induction remain open.

## Checkpoint 14, membership layouts

[BodyQuantProbe](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyQuantProbe.lean)
indexes `ProbeOrder` by both results, their post-states and the source
element type. Each constructor retains the exact operand checks and
their order. The literal-set branch uses the inner write before
`expectedV`. A fixed-width literal probe can skip that expectation.

* `ProbeOrder.domain` and `ProbeOrder.probe` transport recording through
  the context test, the first operand and the literal width check.
  The final reads still require `TypeWrite.Survives` for those writes.
* `ProbeOrder.layouts` derives the common element layout from the
  right-hand scan and its surviving type. The parent no longer chooses
  that layout. `bitSetLayout` also covers the direct literal path.
* `ProbeOrder.bits` proves that the recorded width belongs to the
  left operand. The right layout is a set. The recursive premises
  now receive both checked layouts at the selected width.

The [six controls](../../formal/Pipeline/scripts/WholeBodyQuantTest.lean)
exercise each order at an ordinary and a fixed-width type. They check
the dispatch predicates, both recorded types and Boolean translation.
The local audit covers 196 results. The remaining premises include
write survival, the nonliteral child translations and shared induction
inputs. The five integration checks still need the whole-model imports.

## Checkpoint 13, range and key probes

[BodyQuantProbe](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyQuantProbe.lean)
now derives the range dispatch. `rangeVisit` excludes both the literal
set and contextual orders. It recovers the range check, the two
consecutive endpoint checks three depth levels below it and the integer
probe starting after the range write. `RangeVisit.noBits` uses
`TypeWrite.agreement` for that write and the final probe write. The
range has type `Set<Int>` and the effective probe layout is integer,
including after coercion. Both surviving writes and the three smaller
translations are still obligations.

[BodyQuantCalls](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyQuantCalls.lean)
derives the receiver layout from its scan and surviving type write.
`probeLayout` gives the checked key's layout when `probeTy` widens
`Nat` or a set of `Nat`. In both membership and `contains_key`,
`probeArgument` pays for a directly encoded fixed-width integer or
its negation without a recursive value visit. Other keys use the
positional check after the receiver and the resulting key layout.

The [controls](../../formal/Pipeline/scripts/WholeBodyQuantTest.lean)
check both range bounds conventions, all four operand writes and
rejection of an independently valid fixed-width probe. They also check
zero and one unit of fuel for positive and negative literals, then
check and translate both membership and map lookup at signed width
eight. The local audit covers 191 results. The five integration checks
and the general `checkedSound` application remain separate.

## Checkpoint 12, collection calls

[BodyQuantMethods](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyQuantMethods.lean)
recovers the method and path resolutions from a successful scan. The
receiver and both `maps` domains pay for two wrappers. The scanner
permits a declared `contains` or `contains_key` when it reaches that
invocation. A builtin requires `contains_key`, a map, exactly one key
and no inherited declaration. `maps` requires an unresolved path and
two arguments.

[BodyQuantCalls](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyQuantCalls.lean)
combines those observations with the reached expression check.

* `scannedContains` uses the receiver check with no expected type.
  Given the survival of that write, the recorded type equals the
  checked receiver type. A builtin therefore supplies the key type,
  the Boolean return and a positional key check at `probeTy`, starting
  at the receiver's actual post-state. Only `len` can take the range
  shortcut. A declared call still needs the handler read and inlining
  result for the recorded declaration and the actual receiver term.
* `scannedMaps` recovers the two positional set checks, the intermediate
  checker state and the element layouts from the checked result.
  Both domain terms use the same caller context and allowance.
* [BodyQuantCases](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyQuantCases.lean)
  applies both rules to the plain `ValueInputs.cases` branches. The
  local children, surviving writes, changed expectations and other
  families remain premises of `soundOfChildren`.

The [dispatch controls](../../formal/Pipeline/scripts/WholeBodyQuantMethodsTest.lean)
distinguish the name, callee and expression spans. They cover arity,
receiver and probe fuel, both map domains and the invocation route.
The gate checks the [local results](../../formal/Pipeline/scripts/WholeBodyQuantTest.lean)
and [five integration results](../../formal/Pipeline/scripts/WholeBodyQuantSoundTest.lean)
separately. The conservative `domainInconclusive` proof moved unchanged
to `BodyQuantSound`, so the binder induction no longer imports the
whole joint trace. `scopeBinders` uses the shared checker scope lemma.

Direct `lane_lean.py` checks passed the local modules, 186 local axiom
reports, the prior scanner and tuple controls, 12 dispatch controls and
five checker examples. The worktree lacks `JointTrace.olean` for
`BodyQuantSound`. Its five integration reports remain for the full build.

## Checkpoint 11, quantified expression cases

The shared expression induction reaches a positive checker depth and
positive fuel. The quantifier and projection rules require one more
level of each. The four parent proofs now derive both facts before
asking for the domain and body children.

* `scannedBoolean` takes its final block charge from `booleanScan`,
  including when the binder list is empty. `scannedSet` uses the
  nonempty binder list and the projection allowance from `setScan`.
* `scannedChoose` and `scannedSum` start with arbitrary binder lists.
  `namedRoom` rules out a visit without a paid block. `namedScan`
  recovers the single binder, its source name, spans and domain.
  The child proof only applies at those indices.
* `ValueInputs.cases` now handles all four plain `quant` constructors
  and `setOf`. The checked runs still determine the block expectation,
  the final prefix, the filter order and the recursive sum scope. The
  application of the shared expression induction requires the local
  body and binder obligations, including the pattern and type histories.

The scanner controls exercise the final block with zero and two binders
for both Boolean quantifiers. They also reject empty set comprehensions
and a single unit of fuel for either named quantifier.

For `mapOf`, `scannedMapProjection` uses the scanner's choice of key.
A single name needs the matching binder. A tuple needs the ordered
key check and one further level of checker depth for the binder run.
`mapRoom` gets positive fuel from the value scan or the tuple union.
The tuple children retain the actual prefix restriction. The controls
exercise both shapes, a singleton tuple, swapped components and a
one-unit budget for each shape.

The last combined check through `lane_lean.py` passed 184 axiom reports,
73 scanner controls, three set-inference checks and both tuple-map
regressions. Its supporting sources predate the latest guard changes.
With the raised size limit, `Tr.Expr` and `BodyQuantLookup` also built
directly. The remaining import graph needs verification on a full cache.

## Checkpoint 10, membership and expression composition

[BodyQuantProbe](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyQuantProbe.lean)
combines the probe order and the scanner's operand visits.
`scannedMembership` derives the two dispatch charges and a positive
operand budget. `probeBits_eq` proves that testing both recorded layouts
selects the same branch as the translator's first available bit width.

* A range supplies separate scans for the lower and upper endpoints.
  Checkpoint 13 derives ordinary dispatch from the two surviving writes.
* With a fixed bit width, a nonempty set is translated directly from
  indexed elements. `bitSetTerm` recovers positive element fuel and
  supplies unsuffixed integers and their negations. `literalChildren`
  removes the right operand premise entirely for a literal set of such
  integers. Empty sets still go through ordinary expected translation.
* Other membership checks use a common element layout and the actual
  scan of the set. The checker may have evaluated either side first.

[BodyQuantSound](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyQuantSound.lean)
now derives `BodySound.Expressions` from `ExpressionInputs`.
The standalone proofs for set literals, map literals and membership
use the reached parent, lookup and scan facts and the child premises.
The current expression induction handles these directly (see checkpoint 145). Changed expectations,
the other pending expressions, observation laws and action probes remain
inputs. The selected result is conditional on these and the remaining
statement and layout premises.

The focused combined check through `lane_lean.py` passed 181 axiom
reports, 56 scanner controls, the three set-inference checks and the
two tuple-map regressions. It used all 12 quantifier modules and the
audit script with cached checker and scanner dependencies. The hosted
build checks full imports.

## Checkpoint 9, set and map literals

[BodyQuantLiterals](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyQuantLiterals.lean)
connects the checker loops to the literal proofs. Both parents start
from `ExprReached`, a plain expectation, the surviving type write and a
successful scan at the same occurrence.

* `scannedSetLiteral` uses the recorded layout to distinguish an empty
  set from an empty map. An unsupported empty type goes to the
  scanner's `emptyLiteralType` limit. For nonempty sets, `elementVisit`
  identifies the actual checker call. With no expected element type,
  `sameTypeAt` can check a later element first and reuse it by index.
  `ElementCheck.reused` retains that call and the unchanged state at the
  skipped iteration. `fresh` retains the call with the expectation after
  the preceding elements.
* `scannedMapLiteral` uses `pairVisit` to split the checker at the
  source index. The key runs after the exact preceding pairs. The
  value runs in the key's output state. Translation can require the
  value either in the caller or under the generated entry binding.
* `setVisits` and `mapVisits` recover the list terminator charge and
  the allowance at each index. Repeated entries receive distinct
  allowances even when both spans and expressions agree.

The remaining child proofs must provide the terms at the final element,
key and value layouts, including sibling coercions and the guarded map
value. These parents do not assume a translation of the whole literal.

The focused combined check through `lane_lean.py` passed 173 axiom
reports, 48 scanner controls and both tuple-map regressions. A separate
focused checker test verified that empty braces alone need context,
the search chooses the first typed element after them and all three
elements check as Boolean sets. The combined check used the cached
checker and scanner with the current quantifier sources. Hosted CI
checks the full imports.

## Checkpoint 8, selected action composition

[BodyQuantSound](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyQuantSound.lean)
connects the quantifier-side action results to `BodyLayout.families`.
`soundOfChildren` proves `Sound (checkedBodies BodyLayout.Source)`
conditionally. It takes the selected input and the state layout from
the shared proof. The frozen statements and scanner are unchanged.

* `actionChildren` derives the statement family's `PendingChildren`.
  `any` gets the actual binder and body visits. `random` gets the two
  checked operands and its receiver separation from the statement path.
  The other syntax goes to the remaining tail cases.
* `AnyPrefix.scanContext` proves that ordinary binder writes and map
  picks preserve the scanner's caller. `armReturn` handles the extra
  checker level on a non-block branch. The arm premise now supplies
  `ChainChildren` for a conditional and `LeafChildren` otherwise.
  Each arm still gets its own prefix and the run to the same exit.
* `bindingChildren` derives `ActionLetChildren`. The ordinary
  `one_of` child supplies a set. The maps case uses the scanned key
  and value operands and the indexed picks. The proof recovers the
  checker owner from the frame after checking the argument.

The remaining premises include computed endpoints, expression cases,
let lookups, right-hand sides, action calls and other tails, and the
local domain, pick and block children. This result alone does not yet
reproduce the three admitted models.

The focused combined check through `lane_lean.py` passed 164 axiom
reports, 34 scanner controls and both tuple-map regressions. It included
all 11 quantifier modules, the selection and layout declarations used by
the proof and the statement-family composition through `57fff076`.
The underlying checker and scanner cache predates the latest merged
changes. Hosted CI checks the full module imports.

## Checkpoint 7, action scans and map picks

[BodyQuantLookup](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyQuantLookup.lean)
recovers the costs of `any` at arbitrary fuel. With `k` units the scan
requires at least the binder count plus two. After a prefix of length
`i`, the singleton domain gets `k-1-i`. A map draw gets `k-2-i`.
Every arm or the step block gets `k-2` minus the binder count. Even
when there are no arms, the last call to `trAny` must fit.

[BodyQuantParent](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyQuantParent.lean)
proves `scannedAny` at `BodyStmt.TailChildren`. It takes the checker
entry, continuation and scope exit from the reached action. The
checker prefix length selects the binder's scan by index. The two
dispatch tests agree. An ordinary binder uses the scanner's caller
context and translates in the updated scope. For a map draw the name
write follows the checked domain and pattern recording. The proof
constructs the suffix frame after the actual picks.

`scannedDraw` uses the same pick argument for the map branch of
`one_of`. At a draw with fuel `n+1`, the key and value sets get `n`.
For `j` concrete keys the scan gives `j < n` and, when nonempty, checks
the value set at `n-j`. [ClosedPicks](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyQuantActions.lean)
now requests each translation at exactly `n-1-i` after the first
`i` temporary writes. It no longer requires all environments preserving
the live variables. `PickInputs` still requires agreement of the
source enumeration with successful target enumeration, freshness,
and a child proof at each actual prefix. A symbolic draw never
requests a concrete count or a repeated read.

The scanner controls in [WholeBodyQuantTest](../../formal/Pipeline/scripts/WholeBodyQuantTest.lean)
cover empty arms, one literal arm, a Boolean binder, repeated arms,
and a map domain with duplicate or distinct Boolean keys. With the
same value set the last two thresholds are 11 and 12 respectively.

The combined-source check through `lane_lean.py` passed 159 axiom
reports, 34 scanner controls and both tuple-map regressions. This uses
the current quantifier modules and cached checker and statement support
from before the changes through `fed6a707`. The hosted fragment build
at checkpoint 6 exposed a name collision with `Records.Frame` outside
that combined source. The parent now names `BodyStmt.Frame` and
`BodyStmt.TupleLet.Input` explicitly.

## Checkpoint 6, action children

[BodyQuantParent](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyQuantParent.lean)
proves `scannedRandom` at the statement family's `LeafChildren` interface.
For a random step with fuel `k + 1`, the domain value and the value block
both get `k`. The domain child receives the actual `exprAt` returning a
set. From its post-frame and the checked name write the proof builds
the frame for the block and preserves receiver separation. The value
block is checked against the state type.

For `any` arms, list membership and a successful branch check used to
suffice to request a child. In a focused checker experiment, two visits
to the same Boolean literal starting in unit 0 both finished in unit 0.
Checking that literal independently in unit 1 succeeded too. The old
child hypothesis could request this unrelated check.

[BodyQuant](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyQuant.lean)
now records the earlier arms and their checker run in `ArmPrefix`.
`anyArms`, `anyBinders` and `anyStep` give the child that prefix, its own
check and the remaining run to the parent's final state before scope
exit. The `repeatedArm` regression proves both existence and uniqueness
of the second pre-state for two equal arms, ruling out the unit change.

The random child translations and domain post-frame remain inputs.
The next action obligations include recovering the `any` binder and arm
allowances from the scan and instantiating map draws at each pick.

The focused combined-source check through `lane_lean.py` verified
152 axiom reports, 22 scanner controls and both tuple-map regressions.
The quantifier sources match this checkpoint. As at checkpoint 5, the
checker and statement dependencies predate the merged endpoint changes
through `880db371`. Full dependency verification remains with hosted CI.

## Checkpoint 5, choice and sum parents

[BodyQuantLookup](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyQuantLookup.lean)
recovers the single simple name required by `choose` and `sum`.
At parent fuel `k + 2`, `namedScan` gives the domain loop `k + 2`
and its operand and the block scan `k`. The translator uses `k + 1`
for `trBlockAt`. The extra unit pays for the result type check.

[BodyQuantParent](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyQuantParent.lean)
derives `BodyExpr.Ready` for each uncoerced parent. Both proofs follow
the checked name write and construct a frame at the target chosen by
`quantVar`. For `scannedChoose` the result layout comes from the
only binder and the predicate is checked against Bool.

The sum checker accepts sets and sequences. For an expression domain
the checker uses no expected type. Given survival of that expression's
type slot, `TypeWrite.agreement` recovers the exact type. A sequence
would contradict `sumNotSequence`. The remaining run checks as a set
binder with the same starting state, returned types and final state.
A type domain uses the same checker call in either mode.

`scannedSum` recovers the numeric result and both body frames. Only
the recursive body has the accumulator. The second domain visit keeps
the original variable environment and uses the recursive function
environment. `SumInputs` retains both block translations and the second
domain hypothesis. The caller must still supply freshness of the
accumulator, the domain post-frame, pattern history and recursive
child proofs. Neither visit supplies the other one's fuel.

[WholeBodyQuantTest](../../formal/Pipeline/scripts/WholeBodyQuantTest.lean)
checks the five-to-six fuel boundary for a negated choice predicate
and three-to-four for a sum with an integer literal. Empty, tuple and
multiple binders fail the scan. Holding the name and domain visitor
fixed, a recorded set reaches the body and a recorded sequence fails
specifically with `sequenceSum`.

The combined-source check through `lane_lean.py` passed all 149
axiom reports, 22 scanner controls and both tuple-map regressions.
It used the ten current quantifier modules and `Tr.Expr`. The checker
cache and the support sources for `CheckerIndexVisits`, `BodyStmtOrdered`
and `BodyStmtCommitted` predate the bound changes through `212b8192`.
The hosted build must still check that dependency graph.

## Checkpoint 4, comprehension parents

[BodyQuantLookup](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyQuantLookup.lean)
proves that a successful non-sequence domain loop reaches the end.
`setScan` excludes the zero-binder case and recovers both the projection
and optional filter. `mapShape` reduces every scanned map comprehension
to one matching name or a tuple that passed `keyMatches`.

[BodyQuantParent](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyQuantParent.lean)
combines these scans with the reached checks. Each parent below yields
`BodyExpr.Ready` for an occurrence with no outer coercion. The table
uses the parent fuel `n` and binder count `m`.

| Parent | Checked child and allowance |
| --- | --- |
| `scannedSet` | Both filter and projection receive `n - 1 - m` at the same final union prefix. The value check starts after the filter. |
| `scannedMapName` | The domain expression receives `n - 2` and the expected set type when one is supplied. The value receives `n - 1` after the checked name write. |
| `scannedTupleMap` | The key receives `n - 1 - m` at the final union prefix. The value receives `n - 2 - m` after the completed `KeyPrefix` in the second scope. |

`reachedLayout` derives the parent's `tyAt` read from the surviving
post-check type slot. Compatibility suffices for the layout.
`tupleRead` uses the recording flag preserved by the binder pass and
the absence of a key expectation to recover the exact tuple type.

`visitScope` follows the expression path to the enclosing statement.
At a graph root, it recovers the state entry from the committed history.
The statement moves preserve the active declaration and the empty list
of recursive functions. The same path supplies receiver separation,
tuple targets and spare let and pattern slots. The Boolean parent
uses these facts too.

The parent rules still require the surviving expression slots, pattern
history, domain post-frames, recursive children and outer probe hypotheses.
The tuple rule also needs lexical restoration and freshness of `mapKey`.
These are local composition results. The enclosing induction must still
connect them to selection, handle coercions and reproduce the whole-model
regressions.

The `experimental-whole-batch` audit includes thirteen scanner controls.
At six units two Boolean binders permit a constant projection. Adding
a negated filter needs seven. A single Boolean name needs four units
for a map and five for a set. At nine units the two-field key fits but
the doubly negated value needs ten. Three invalid shapes exercise a
mismatched name, an extra binder and an empty tuple.

The combined-source check through `lane_lean.py` ran these controls,
both tuple-map regressions and 145 axiom reports. It used this checkpoint's
ten family modules and `Tr.Expr` with checker dependencies cached at
`d649aac1`, before `26740da7` added bound retention. The hosted build
still needs to verify the full module graph.

## Checkpoint 3, binder induction and pattern lookup

[BodyQuantParent](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyQuantParent.lean)
proves `scannedBoolean` for both `all` and `exists`. The inputs include
a reached expression, its successful value scan and the child hypotheses
below. The result is `BodyExpr.Ready` at the parent. For each suffix,
`LocalBinders` fixes the checker prefix and `QuantPrefix` fixes the
translation from the caller, including its actual environment and lets.
The body receives the checked Boolean block at that final prefix.

[BodyQuantLookup](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyQuantLookup.lean)
recovers the scan at the prefix length, so two equal binders at different
indices do not share an allowance. At scan fuel `n + 2`, the binder and
its pattern receive `n + 1`, the domain receives `n`. A typed domain
needs at least two units there. This pays for `boolDomain` directly.
An expression domain uses the actual `exprAt` run returning a set.
The scan inversion excludes sequence mode, which can finish early.

`patternLookup` follows the recorded write through `PatternTrail`.
An ordinary write replaces the entry, while an instance write keeps
the first entry. Either way, a disagreement leaves a conflict in the
corresponding table. The successful pattern site check rules it out.
`patternRestored` checks that writing Int, Bool and Int at a specialized
site still leaves a conflict.

`binderWrite` recovers the name or tuple transition. For a tuple the
checker binds the slot twice, once before entering `letPatternAt` and
again inside it. `tupleBinding` uses the statement family's ordered
projection proof and removes the older alias without changing any
lookup. `tupleAliasShadow` checks a component named `Some` followed
by one named `(tuple)`. The latter wins over the alias.

`scannedAnyOrdinary` uses the singleton scan for an ordinary action
binder. `scannedUnionChildren` builds `UnionChildren` from the indexed
union scan. Both use `BinderScan.separated`, which permits a change of
environment preserving live variables before the pattern write.

The focused combined-source run through `lane_lean.py` verified the
tuple-map controls and 133 axiom reports in
[WholeBodyQuantTest](../../formal/Pipeline/scripts/WholeBodyQuantTest.lean).
It included the ten family sources, `Tr.Expr` and the updated
`CheckerIndexVisits` from `16fc746d`. Cached `BodySites` and `BodyLimits`
still had private `explainLayout` and `scanRoot` respectively. The full
module build remains a hosted check.

### Tuple-map value scope

At `1308417a`, the value child ranged over every matching frame with
source-name separation. Two such frames could never follow the actual
key projections. One added `K` to the constant stack. The other placed
an integer receiver in the temporary for the next wildcard let.

[BodyQuantKeys](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyQuantKeys.lean)
now starts `KeyPrefix` in the caller's deeper scope with the key alias.
Each field advances the index, consumes the next name and extends the
target environment with the type at that index. `KeyValue` requires
the completed prefix with the layout list obtained from the checked
tuple. `KeyPrefix.consts` preserves the constant stack. `KeyPrefix.spare`
preserves the caller's available let and pattern slots.

`tupleValueContexts` proves that both fabricated contexts meet the old
hypotheses, that neither has the required prefix, and that the actual
two-field context does. The audit also runs `trAt` on both versions
of each example. The real context translates `K` and the block returning
`self` after a Boolean wildcard let. The fabricated contexts produce
the constant cycle and block type errors respectively.

### Remaining premises

* The enclosing induction must supply the local scan from selection,
  the domain post-frame and the recursive expression, non-Boolean
  type-domain and block hypotheses. A tuple also needs the slot invariant
  and a fresh binder temporary in the actual target context.
* `PatternHistory` needs the trail from the recorded occurrence to the
  final state and absence of a specialized pattern entry for an ordinary
  read. A successful site check alone cannot choose the right table.
* Map draws still need the pick induction. A union probe still needs its
  own budget and preservation proof. The cache, range and other expression
  observations below remain open. This checkpoint does not derive
  `checkedSound` or the three whole-model regressions.

## Structural proofs from checkpoint 2

The conditional lemmas below cover the composition of checked children.
They do not establish `checkedSound`. The parent induction must still
supply the child calls, observations and budgets at the selected visit.
The checkpoint 1 example script at `ef2c36da` has been retired. Its
[case inventory](#enumeration-from-the-checker) is preserved below.
Removing the examples discharges no obligation.

| Cases | Where the proof proceeds | What remains to instantiate it |
| --- | --- | --- |
| Boolean quantifiers and binder lists | [BodyQuantBinders](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyQuantBinders.lean) uses `LocalBinders.enter`, `walkBinders` and `boolean`. The initial frame comes from the reached expression. Each step changes the bound environment before resuming. | `scannedBoolean` discharges `BinderChildren` under the history, child and slot premises above. |
| `any`, `random`, `one_of` and map draws | [BodyQuantActions](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyQuantActions.lean) carries the reached continuation through `anyStep`, `random` and `oneOf`. `picks` follows all indexed choices before folding the updates. | The map branch of `AnyChildren`, the annotation and element layout in `ActionLetChildren.draw`, and the value block after the random draw need their child proofs. `ClosedPicks` needs the initial count to fit, fresh slots and a value-set proof at **each** remaining budget. |
| Set comprehensions | [BodyQuantSets](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyQuantSets.lean) extracts the optional filter and projection from the scoped check. `setComprehension` uses the checked element layout and follows the pattern lets twice. `unionBinders` handles all nonempty binder lists. | The final occurrence needs a coherent `tyAt` read and `Projection` at the updated frame. `scannedUnionChildren` needs the domain hypotheses and the outer probe budget and preservation at each nonfinal binder. |
| Map comprehensions | `checkedMapName` follows the expected key and value types through the single-name scope, including the checked key write. [BodyQuantKeys](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyQuantKeys.lean) follows the second scope for a tuple **key**. `tupleNames` derives the name order from `keyMatches`. `tupleMapRun` recovers both scopes, and `keyArity` counts the checked tuple components so the second scope writes every name. `tupleMap` combines the first union with `keyBody`, which installs the key alias and projects the fields in order. | For a single name, supply the domain, observation and child in the reached frame. For a tuple, transport the key recording to `checkTy`, prove freshness and lexical restoration after the first scope, and supply the domain, key and value children. The names in the second scope do not use a tuple **pattern**. |
| Literals, `maps` and range values | [BodyQuantValues](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyQuantValues.lean) indexes each element or entry by position, including repeated keys. `interval` uses expression descent. | `Elements` and `Entries` require sibling joins and narrowed children. `mapsScan` proves the intrinsic has no recorded declaration. The effective literal layout and coercion records must survive later checks. |
| Membership and methods | [BodyQuantProbe](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyQuantProbe.lean) distinguishes the literal probe, left-driven inference and right-driven probe. `membership` selects a bit-vector, ordinary set or direct range. `declaredContains` dispatches before `containsKey`. | Supply `ProbeTerms` from those child runs and coherent width records. `containsScan` supplies the resolution branch. The receiver type write and actual declaration invocation remain obligations. |
| Range domains, `choose` and `sum` | `recordedBound` and `rangeDomain` compose both stored endpoints. `choose` and `sum` compose the single-name children. | The bound owner, adjustment, range equality and substituted cache laws below stay open. `SumBody` needs the recursive visit in the extended function environment as well as the ordinary visit. |

For `any`, `LocalBinders` tracks the checker prefix and `AnyPrefix`
tracks the corresponding translator steps from the reached caller.
Both the next domain and the final body require both witnesses.
Ordinary steps use the actual `bindPat` result and ordered pattern lets.
`separatedNameBinding` preserves receiver separation for a name.
`tupleBinding` preserves it for ordered tuple writes. Map steps
reuse the caller environment for symbolic keys and fold the indexed
pick writes for closed keys before binding the map.

[BodyQuantQuote](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyQuantQuote.lean)
proves `closedCount` by induction on the literal type and component lists.
The final fold in `picks` reuses the initial enumeration length after all
pick variables have been introduced. The scanner must still account for
the initial count. The joint visit rule for repeated reads is unchanged.

Since #500, a map literal can emit a runtime duplicate-key test. The
value child in `Entries` now follows the selected branch at the
actual prefix, as described in checkpoint 16. The suffix resumes
in the original scope. Success of translation says nothing about whether evaluation
later rejects a duplicate key.

The gate recipe `experimental-whole-batch` builds each module and runs
[WholeBodyQuantTest](../../formal/Pipeline/scripts/WholeBodyQuantTest.lean).
At `321e757f`, hosted `lean-full` run `50084521089` verified all 86
checkpoint 2 reports, including both receiver regressions. The audit
rejects dependencies outside the three standard axioms.
At `df838cfb`, hosted `experimental-fragment` run `50062778882` built all
eight family modules and verified 82 reports, including `anyShadowsInt`.
That run then failed in the separate Plant fixture. The compatibility
fix from `8074b681` aligns its match temporary and the mutation control
with the translator. No model-specific result is used in the induction.

## Tuple maps after checkpoint 2

`checkedTupleMap` uses the two scopes from one reached checker run.
The first goes through `unionBinders` with the tuple as its projection.
The second starts after leaving the first. Its value child sees the
key alias and all the field writes. Neither scope rechecks the key.

With `n` units after map dispatch and `m` binders, the key receives
`n - m` and the value receives `n - m - 1`. The last union binder
projects directly. The field writes use an extra dispatch at the empty
suffix. `tupleBudget` recovers both allowances from the value scan.
`tupleValueBoundary` checks that with two fields and three units the
empty suffix exhausts the value allowance and the scan refuses it.

## Nonfinal set binders after checkpoint 2

`outerBinder` in [BodyQuantSets](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyQuantSets.lean)
takes the actual domain and pattern results. It consumes the induction
hypothesis at one suffix. Typed binders and symbolic fallback use the
caller environment. Successful enumeration of an expression domain adds
`mapDomain` before the binder write and the ordered pattern lets.

The induction in `unionBinders` pairs each singleton checker run with
the actual translator writes in `UnionPrefix`. A nonfinal step needs
the budget for its probe before advancing. The suffix after the last
binder asks for the filter and value at the same allowance, without
another call to `trUnion`. `twoBinderProjection` checks both writes
and the final allowance. The scan excludes a comprehension with no
binders under `emptySetOf`.

`unionBase` also covers the last binder, which skips the outer probe.
`unionPreserves` needs freshness only when the temporary is installed.
`unionNameBinding` moves the frame there before applying the checked
write. `unionSlots` distinguishes the expression, typed and final cases
and verifies that a source-name write leaves the temporary intact.

`outerProbe` proves that quotation cannot introduce a fuel failure.
For a closed expression domain, `closedDomain` and `closedBudget`
give the exact cost of the separate `tyDom` visit. Bool and atom types
cost one. Each enclosing set adds two, including when the powerset is
symbolic. `nestedProbeBudget` checks the cutoff at four and five units.
The parent must derive the numeric bound from the scan, show that the
typed probe has enough fuel, and provide the selected suffix frame.
`outerRetryBoundary` tests exhaustion and ordinary refusal with the
same probe at zero and one. `outerBoolName` applies the composition
lemma at a typed Boolean binder using just the ordinary name write.

## Accepted request for outer set binders

The shared change in `51a77fe9` adds `Mode.union` and checks the outer
enumeration separately. Its graph controls cover both sides of the
boundary, the second outer binder, tuple keys and unaffected dispatches.
The counterexample below describes the pre-change scan.

At `0c62d74a` (whole-bodies `d4d62457`), a nonfinal expression binder in
a set comprehension can exhaust the type enumeration inside `trUnion`.
The scan pays for the domain expression but misses this second computation.
The case uses ordinary names, distinct spans and no constructors.

### Counterexample

Bind `xs = {{{true}}}` in `State::next`, spend 989 guards, then bind
`out = {true for i in xs, j in xs}` and return `self`. The first binder's
type is `Set (Set Bool)`. The [checker](../../formal/Surface/Surface/Check/Expr.lean#L927)
checks both domains, recording the element type of each. The
[domain scan](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyDomains.lean#L169)
visits each local path at its own allowance. Both succeed.

The following trace is by reduction of the definitions. The graph check
has not run. The local guard denied the slot file before Lean started.

| Guards | Fuel before final let | `tr` | `trUnion` | Outer `tyDom` | Current scan | Translation |
| ---: | ---: | ---: | ---: | ---: | --- | --- |
| 988 | 10 | 7 | 6 | 5 | success | success |
| 989 | 9 | 6 | 5 | 4 | success | `exhausted` |

* [Step translation](../../formal/Pipeline/Pipeline/Surface/Tr/Model.lean#L309)
  starts at 1000. The first ordinary action let spends two units on the
  suffix. Each guard spends one. At 989 guards the final let runs
  `trBlockA 9 → trLet 8 → trLetValue 7 → tr 6 → trUnion 5`.
* The [set comprehension scan](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyLimits.lean#L476)
  gives the two local reads 3 and 2 units respectively. Each needs two
  for `tr` and `trPath`. The projection gets `trAt 3`. The statement
  suffix still has 7 units. All three value visits and the tail fit.
* [`closedValues`](../../formal/Pipeline/Pipeline/Surface/Tr/Cx.lean#L257)
  returns true through both set layers. For the outer expression binder,
  [`trUnion`](../../formal/Pipeline/Pipeline/Surface/Tr/Expr.lean#L1008)
  tries to enumerate the type before guarding each instance by domain
  membership. The chain is `tyDom 4 (Set (Set Bool)) → typeDom 3 (Set Bool)
  → tyDom 2 (Set Bool) → typeDom 1 Bool → tyDom 0 Bool`.
  [`tryTranslation`](../../formal/Pipeline/Pipeline/Surface/Tr/Cx.lean#L272)
  propagates exhaustion. Only an ordinary refusal can select the symbolic
  union. With 988 guards the same chain reaches `tyDom 1 Bool`.

This fixture uses the existing [graph and guard helpers](../../formal/Pipeline/scripts/WholeBodyLimitsTest.lean#L33)
in `WholeBodyLimitsTest`. Run the two cases with `checkNextFuel` in
`experimental-whole-batch`. With the proposed scan the 989-guard case
should report `BodyFuel` at the first binder. On the current scan the
expected failure is a missing fuel site paired with translation exhaustion.

```lean
private def outerSets (count : Nat) : Graph :=
  let yes := Expr.mk (.bool true) ⟨530,534⟩
  let a := Expr.mk (.set [yes]) ⟨529,535⟩
  let b := Expr.mk (.set [a]) ⟨528,536⟩
  let xs := Expr.mk (.set [b]) ⟨527,537⟩
  let put := Stmt.let_ (.mk (.path (path "xs" 510)) ⟨510,512⟩) none xs ⟨506,538⟩
  let first := Binder.mk (.mk (.path (path "i" 17030)) ⟨17030,17031⟩)
    (.in_ (ref "xs" 17035)) ⟨17030,17037⟩
  let last := Binder.mk (.mk (.path (path "j" 17040)) ⟨17040,17041⟩)
    (.in_ (ref "xs" 17045)) ⟨17040,17047⟩
  let value := Expr.mk (.bool true) ⟨17021,17025⟩
  let comp := Expr.mk (.setOf value [first,last] none) ⟨17020,17048⟩
  let save := Stmt.let_ (.mk (.path (path "out" 17008)) ⟨17008,17011⟩)
    none comp ⟨17004,17049⟩
  let stmts := put :: guardStmts count ++ [save]
  graph (ty "Int" 45) (some (.mk (.int 1) ⟨114,115⟩))
    (nextBody := some (.mk stmts (.mk .selfValue ⟨17120,17124⟩) ⟨500,17126⟩))

#eval show IO Unit from do
  for count in [988,989] do
    let site := if count == 989 then some (⟨17030,17037⟩ : Span) else none
    checkNextFuel s!"outer sets after {count} guards" (outerSets count) site fun st =>
      st.patTy.get? (0,17030,17031) == some (.set (.set .bool)) &&
      st.patTy.get? (0,17040,17041) == some (.set (.set .bool))
```

### Proposed change and impact

Charge the [outer enumeration](../../formal/Pipeline/Pipeline/Surface/Tr/Expr.lean#L1034)
only where the scanner follows `trUnion`, including tuple-keyed `mapOf`.
For a nonfinal `in_` binder with `closedValues t = true`, let `n` be
the allowance at that binder before dispatch. Check `n - 1` for
[`tyDom`](../../formal/Pipeline/Pipeline/Surface/Tr/Expr.lean#L745).
The closed types end at Bool or atoms and need one unit there, plus two
per enclosing set through [`typeDom`](../../formal/Pipeline/Pipeline/Surface/Tr/Expr.lean#L824).
Report the existing `BodyFuel` at the binder if that allowance falls short.

The last binder only builds a comprehension. Boolean quantifiers and
`any` also use the shared domain scanner but do not run this enumeration.
Keep those budgets unchanged. No change to the translator, selection,
checker, judgments or conservative joint visit rule is needed.

## Resolved request for empty any dispatch

The shared change in `6568cd91` charges the final dispatch for empty arms
and adds the two graph controls. The following report describes the
earlier scan.

At `2e7661e1` (whole-bodies `43fd9ebc`), an empty `any` can pass the
action scan with one unit left. Translation needs two. This blocks the
`any` case of [`BodyStmt.LeafChildren`](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtAction.lean#L71)
without involving a pattern, constructor, cache or lookup.

### Counterexample

Take `e = Expr.mk (.any [] (.arms [])) sp`. The
[step checker](../../formal/Surface/Surface/Check/Expr.lean#L2984) enters
scope, checks the empty binder list and visits zero arms. The graph
judgment includes this case even though `any` is rejected as a value.

* [`walk`](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyLimits.lean#L511)
  checks that the action fuel is positive, then calls `action` with zero.
  In the [`any` branch](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyLimits.lean#L364)
  both loops are empty. Natural subtraction gives `left = 0`, and no
  child checks that allowance. Thus `Scanned 1000 c 1 (.action e)` holds
  for every scanner context `c`.
* [`StepTerms`](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtAction.lean#L39)
  now requires `∃ a, trAny 0 Φ Γ cx F alg out [] (.arms []) = .ok a`.
  [`trA 1`](../../formal/Pipeline/Pipeline/Surface/Tr/Expr.lean#L1349)
  makes exactly that call. [`noAnyFuel`](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyQuant.lean#L73)
  gives `fuelErr` before arm dispatch. At two units, [`anyEmpty`](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyQuant.lean#L59)
  instead gives `.ok (alg.any [])`.

The following fixture uses the [`WholeBodyLimits` graph helper](../../formal/Pipeline/scripts/WholeBodyLimitsTest.lean#L33)
and distinct expression spans. It places the boundary in `State::next`
of `demo` with the production budget.

```lean
private def emptyAny (count : Nat) : Graph :=
  let guards := (List.range count).map fun i =>
    let n := 600 + 16*i
    Stmt.require (.mk (.bool true) ⟨n+8,n+12⟩) ⟨n,n+13⟩
  let tail := Expr.mk (.any [] (.arms [])) ⟨17120,17124⟩
  graph (ty "Int" 45) (some (.mk (.int 1) ⟨114,115⟩))
    (nextBody := some (.mk guards tail ⟨500,17126⟩))
```

[`stepIn`](../../formal/Pipeline/Pipeline/Surface/Tr/Model.lean#L309)
starts `trBlockA` at 1000. Each guard spends one on the suffix.
With 998 guards the last guard enters `trAt 2` and checks `true` at
one unit. The empty statement suffix enters `trBlockA 2`, hence
`trA 1`. This also satisfies the existing strict bound `998 < 999`.
The table follows by reduction of the fuel rules. The graph fixture
has not been executed.

| Guards | Action fuel | Current scan | Translation | Requested scan |
| ---: | ---: | --- | --- | --- |
| 997 | 2 | success | empty choice | success |
| 998 | 1 | success | `exhausted` | `BodyFuel` at ⟨17120,17124⟩ |

### Proposed change and impact

In `BodyLimits.action`, after scanning the binders, check
`budget c e.sp (n - bs.length) "any"` for `.arms []`. This is the
allowance for the final `trAny` call. Checking `left` there would reject
the 997-guard control because it already subtracts that last unit.
Keep the existing scans for nonempty arms and blocks so they retain
their child diagnostics.

Use the existing `BodyFuel` tag. No change to selection, `Reached`,
the checker, the translator or the joint visit rules is needed. The
reviewed fix should check both fixtures through `Check.checkModel` with
recording, `roots`, `scan` and `stepActOf` in `experimental-whole-batch`.
This would let the induction justify the positive allowance required by
the empty-arm base case instead of assuming it at a reached action.

## Checkpoint 1

[BodyQuant](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyQuant.lean)
works inside the [F0019 checked-body proof](whole-bodies.md). The
`experimental-whole-batch` recipe in `formal/Pipeline` builds the completed
proofs. [WholeBodyQuantTest](../../formal/Pipeline/scripts/WholeBodyQuantTest.lean)
audits their dependencies against `propext`, `Classical.choice` and `Quot.sound`.
At `ef2c36da` the unfinished examples were isolated outside the gate.
The starting points are successful runs of the checker and
`BodyLimits.roots st = .ok rs`. Selection supplies occurrence and declaration
uniqueness. It does not identify the observations made by an arbitrary
intermediate checker state.

## Enumeration from the checker

The 37 distinct outer alternatives of
[exprBodyAt](../../formal/Surface/Surface/Check/Expr.lean#L776) include
`set`, `map`, `setOf`, `mapOf`, `range`, `quant`, `any` and `random`.
Membership, method calls and choices also enter through `binary`, `method`,
`call` and the action statement checker. The relevant nested
[constructors](../../formal/Surface/Surface/Syntax.lean#L38) are
`Quant.{all,exists_,choose,sum}`, `Binder.mk`,
`Domain.{in_,type}`, `AnyBody.{arms,block}`, `BinaryOp.in_`,
`TypeExprKind.range` and `Stmt.let_`. There is no separate `contains`
or `one_of` constructor.

The last column records the open branches in the checkpoint 1 examples.
The rows separate the recursive helpers from their callers.

| Checker entry | Cases and obligations | Open at checkpoint 1 |
| --- | --- | ---: |
| [bindersAt](../../formal/Surface/Surface/Check/Expr.lean#L2374), Boolean quantification | Empty list passes the block through. For `in_` and `type`, recover the pattern type, extend the quantifier scope and instantiate the suffix at the new environment. | 2 |
| [stepAt](../../formal/Surface/Surface/Check/Expr.lean#L2984), `any` | Empty binders lead to a block or ordered arms, including zero arms. Cons splits expression domains into ordinary draws and `maps` draws. Type binders use finite domains. | 3 |
| [setOf](../../formal/Surface/Surface/Check/Expr.lean#L927), `trUnion` | Zero binders give `EmptySetOf`. Split each domain constructor at the last binder. There the optional Boolean filter and value share scope. Earlier binders use closed expansion, guarded expansion or symbolic union. | 4 |
| [set and map literals](../../formal/Surface/Surface/Check/Expr.lean#L893) | Empty braces admit set and map layouts, subject to `EmptyLiteralType`. Empty pairs require a map. Nonempty sets infer a common element. Maps join keys and values independently in entry order. | 4 |
| [callExprAt](../../formal/Surface/Surface/Check/Expr.lean#L1468), `maps` | Two positional sets produce a set of maps. Check intrinsic dispatch before using the result as a domain. | 1 |
| [exprBodyAt](../../formal/Surface/Surface/Check/Expr.lean#L989), `quant` | `all` and `exists_` check a Boolean block. `choose` returns the binder type. `sum` returns Nat on Nat and Int on Int or an interval. The last two require one name (`QuantifierBinder`). A checked sequence sum hits `SequenceSum`. Set sums have closed and symbolic paths. | 4 |
| `setOf` wrapper | Recover the checked set layout and any conversion at the expression span. | 1 |
| [mapOfAt](../../formal/Surface/Surface/Check/Expr.lean#L2489) | One matching name uses `domainWantAt`. An ordered tuple of at least two matching names checks the key and value in separate scopes. A failed `keyMatches` gives the `MapKey` condition. | 2 |
| [binaryAt](../../formal/Surface/Surface/Check/Expr.lean#L1748), `in_` | Literal set with a fixed-width or Int probe, left-driven inference, right-driven direct range, right-driven ordinary set. Keep Nat probe erasure separate from the domain type. | 4 |
| [methodExprAt](../../formal/Surface/Surface/Check/Expr.lean#L1566) | `contains` needs a declared or pure method or the checker rejects it. Only `contains_key` has the intrinsic map rule. Preserve declaration precedence in both cases. | 2 |
| [range value](../../formal/Surface/Surface/Check/Expr.lean#L978) and [range type](../../formal/Surface/Surface/Check/Expr.lean#L355) | Value endpoints share the same Int budget. Type endpoints use the stored unit and effective upper adjustment. The lower adjustment must be false. | 2 |
| [random](../../formal/Surface/Surface/Check/Expr.lean#L2979) | Draw from a set, check the value block at the state type, then resume the continuation. | 1 |
| [stepStmtAt](../../formal/Surface/Surface/Check/Expr.lean#L2869), `one_of` | One positional set and one name. Split ordinary draws from `one_of(maps(d,r))`. Check `ChoiceName`, `AnnotationScope` and `NatChoice` before resuming the suffix. | 2 |
| **Total** | **15 local examples** | **32** |

The checker rejects `any`, `random` and `one_of` in value position and
rejects `all` and `exists_` as steps. The shared binder loop accepts a
single name or a tuple, records the pattern and forbids a later expression
domain from reading an earlier tuple part. Only the sequence
comprehension and sum paths pass the sequence flag. Sequence construction belongs to the
[sequence rule](whole-body-rules.md#expression-rules).

## Structural results

`bindersRun` equates the generalized loop at empty accumulators with
`Check.bindersAt`. `bindersCons` recovers the intermediate checker state,
types and tuple parts. `bindersInduction` uses both domain constructors
and keeps checker depth fixed. `scopeBinders` exposes the state entering
the continuation and the scope restoration. `booleanRun`, `armsRun` and
`anyBlockRun` identify the corresponding scoped checks.

`anyArms` uses the actual branch checks in order. Its child hypothesis
works for any action algebra, including the predicate interpretation.
`quantNil`, `anyBlock`, `anyEmpty`, `boolDomain`, `emptySetElements` and
`emptyMapEntries` cover the translation bases. `noUnion` gives the
translator equation on zero binders. `rangeValue` composes two already
translated endpoints when the outer site has no conversion. The checked
occurrence still needs its own conversion proof.

## Budgets and open laws

For an allowance of `n+1` at the named
[translator](../../formal/Pipeline/Pipeline/Surface/Tr/Expr.lean#L1054),
the following are the child arguments. Each child must pass its own
positive-fuel check. Sibling budgets are independent.

| Parent | Child allowance |
| --- | --- |
| `trQuant` or ordinary `trAny`, cons | `n` for the domain, pattern and suffix. A value domain enters `tr` one step below `binderDom`. A type domain enters `typeDom` there. |
| `trQuant` or `trAny`, nil | `n` for `trBlockAt`, `trBlockA` or every `trA` arm. An empty arm list needs no child. |
| `trUnion` | `n` for the domain, binding and inner union or final filter and value. An enumeration probe can fall back to the symbolic union. |
| [`trAt`](../../formal/Pipeline/Pipeline/Surface/Tr/Expr.lean#L480) on a set of bitvectors | A nonempty literal enters `trListAt` at `n`. Element `i` (zero-based) gets `n-1-i` and the empty suffix needs `n > items.length`. An empty literal enters `tr` at `n` to recover its type. |
| `tr` on an uncoerced range, choice or sum | `n` for both endpoint checks, or for the domain and body independently. A type range descends through `typeDom`, `tyDom`, `trBound`, then `trAt` with the stored unit and recording owner, locals and receiver cleared. |
| `trOneOfMaps` | `n` for keys, values and the first `trPicks`. With `j` closed keys, the final empty pick needs `n > j`. For positive `j` the tightest value-set check receives `n-j`. The continuation retains the enclosing caller's allowance. |

[JointTrace](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/JointTrace.lean)
at `040c2a70` uses `Visits.noUnsafe` and `TraceCovered.confirmed`.
`domainInconclusive` rules out a successful visit at a queued domain,
including at zero fuel. A retry, repeated value read or shared bound
cannot supply a single-visit certificate. Inconclusive is not a body limit.
The source proof still has to account for each applicable route, including
`BodyFuel`, `UnenumerableType`, `ProductSize` and `OpenEnumeration`.

The [cache comparison](whole-cache-coherence.md) merged at `60ab6b09`
checks selected semantic indexes against fresh resolution. The following
applications to intermediate checker states and translations stay open
pending review.

* Effective expression, coercion and resolution observations
  survive subsequent writes with independent ordinary and instance fallback.
  Absent intrinsic writes must stay absent. Conflicts use `SiteConflict`.
* A stored constant bound has the resolved declaration owner, including
  imported aliases. Range type equality preserves both effective endpoints
  and the exclusive adjustment.
* Alias and constant cache hits under substitution agree with fresh
  resolution in declaration scope, independently of caller bindings.
  This includes binder types and choice annotations.
* Closed values and cardinalities agree with the applicable enumeration
  strategy, including symbolic fallback and fresh environments.

## Round 9 reachability

[BodyReached](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyReached.lean)
provides the frozen source judgment. `selectedTrace` applies
`checkedReached` to the successful recording check. For a requested
signature, it obtains a dispatch position and extracts the first committed
visit of that key from the same history. The two positions can differ.
It exposes the item, unit, signature, committed entry and bracketed
`BlockTrace`. The proof uses [BodyDispatch](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyDispatch.lean)
to derive `RootLookup` from selection and `Tables`.
The [checker lemmas](checker-lemmas.md) supply callable coverage and
declaration preservation for the selected run.

At the [statement boundary](induct-stmt.md#deriving-statement-visits)
the local cases consume `ValueReached` or `ActionReached` and the shared
frame, scope and continuation. They use the following projections.

* `Operand` distinguishes predicate tails, value lets, guards, matching
  guards, ordinary step lets, choice domains and action value tails.
  It keeps the annotation and negative action probe where applicable.
  The [statement index](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyCases.lean) already excludes the outer block wrapper.
  The allowance for a direct expression in a guard is two below the
  block allowance. An ordinary action let passes through `trLet` and
  `trLetValue`, spending three before the unannotated expression.
* `guardOperand` recovers the expression check and the checked suffix
  at its post-state. `anyVisit` derives scope entry, the binder run,
  the block or arm checks and scope exit from a reached action tail.
  Both use `StmtReached.plain` under selection. The guard case also
  uses the head effect to carry `structLets = false` into the suffix.
  `choiceSuffix` applies `Move.choice` and `actionSuffix` under the
  post-frame and live-variable preservation required for the draw.
* `LocalValue` keeps the raw and effective values, recording boundary,
  expectation and layout of the same operand. `LocalBlock` relates a
  checked child block to its consumer. `LocalBinders` retains the
  prefix run, type and tuple history, scope and remaining allowance.
  Its `bound` environment starts at the outer scope. Each suffix uses
  the updated environment after the binder and its ordered pattern lets.
  `extendBinder` proves that applying these writes on both sides preserves
  extension. `LocalBinders.frame` transports the updated scope to the
  suffix. The range-type case starts in a reached `any` binder.

`anyShadowsInt` checks the ordinary `bindPat` rule when a Boolean `any`
binder shadows an integer local. The new target reads as Bool. Requiring
the suffix to extend the original integer binding gives a contradiction.
At `1a8965c2`, `AnyChildren` also admitted an unrelated context where
`x` denoted the integer receiver in `any x: Bool { self }`.
`anyRejectsCapture` shows that the write destroys the receiver frame
and that this context cannot enter the new path. `anyReachesShadow`
constructs the path and post-frame for a distinct receiver, checking
that the local reads as Bool and the receiver still reads as Int.

With ICR #7 at `471ff780`, [bindersAt](../../formal/Surface/Surface/Check/Expr.lean#L2426)
writes the tuple slot before `letPatternAt`. On the translator side,
[bindPat](../../formal/Pipeline/Pipeline/Surface/Tr/Pattern.lean#L268)
uses `matchBinding` with the binder temporary. Its ordered writes treat
a path as a source name even when it spells a constructor. The
[pattern scan](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyDomains.lean#L40)
reserves constructor lookup for tests and reports `StructPattern` for
a named struct binding. `tupleBinding` relates the initial slot and
the ordered projections to the suffix frame.
The tuple map key case uses two scopes of names and bypasses this step.

The regression theorems `noMissingSelf`, `noBoolBlockAtInt`,
`noBoolResultAtInt` and `noBoolActionAtInt` exclude a missing receiver,
a Boolean block with an integer expectation or layout, and a Boolean
action with an integer return handler. The last one uses the statement
family's `noBoolToIntReturn` directly.

The checkpoint 1 examples stopped at direct statement operands and binder
subproblems. The mutual induction still needs descent into nested uses,
scope and fuel transport, general continuations, lookup agreement and
the named limit split. Reproducing the three admitted models through
`checkedSound` remains open.
