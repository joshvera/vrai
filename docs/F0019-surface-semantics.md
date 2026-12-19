# F0019: A semantics for the `.spock` surface language

Design note, rev 5. Dec 10, 2026 (rev 4: Dec 9). Pins: spock trunk `test-generation` 4ebea0c (corpus, census,
code references unless stated), vrai main efdf93b, F0018 M3 branch
`claude/project-thread-yjr7wr-m3` cb3f743. Status: S1 and S2 built (see "Status after S2"); S3 on
is a proposal. Revs 1–3 and their reviews are in `research/surface-semantics/`. See the [range length finding](review/findings.md#range-length).

## Problem

A `.spock` model means whatever `spock_types::lower` (7,101 Rust lines) produces, run by the
engine. Type checking and lowering are one pass ("The checker and the lowering, in one pass over
a file and one of its models", `crates/spock_types/src/lower.rs:1`); the parser's AST is untyped
and unresolved, and no typed AST exists between it and the IR. RFD0001 ("Types and checking",
"Values and their order", "Meaning") is informal and partial. So the surface semantics is
implicit: a lowering bug is not a disagreement with anything; it becomes the language.

| Layer | Checked by |
|---|---|
| spock_ir semantics | Lean mirror `formal/SpockIR`; walk diff vs the engine (spockir.yml at 59dfb84: 190 models agree, 0 disagree; the rest refused or timed out) |
| Typed TLA → spock_ir | F0018 M3, proved once (in progress; simulation is one-directional on errors, `m3:SimE.lean:9`) |
| Typed TLA → Composed → Velvet / Veil / Lentil | proved embeddings (F0013, `formal/Interop`) |
| `.spock` → spock_ir | nothing |

## Goal and scope

The claim this work supports: Spock's verdicts can be relied on up to the documented semantics of
its front-end and back-end languages. F0018 and the SpockIR mirror give the back end a Lean
semantics and a proved checker; this note gives the front end one, so "documented" points at a
definition that `lower.rs` is checked against. What exactly may be relied on after each phase, link
by link, is the table in "What may be relied on"; the rest of the note supports that table.

Define the meaning of a `.spock` model in Lean as `check` (typing) and `elab` (elaboration into
Typed TLA extended with the constructs the corpus needs, "TT+"), with TT+'s evaluator as the
executable semantics. Then:

1. Check `lower.rs` against it by a differential (phase A).
2. Make F0018's verified verdicts theorems about `.spock` files rather than hand-written terms,
   and give per-model translation-validation theorems about `lower.rs`'s output (phase B).
3. Reach Velvet, Veil and Lentil from `.spock` through the existing embeddings.

Out of scope: a Lean parser; proving `lower.rs`; CTL, past-time, probabilistic properties and
`random` (S2's `check` accepts them, as `lower.rs` does; `elab` rejects them); test-generation entries (`hidden`, `inputs`, `log`); engine
options. RFD0001 stays the human-readable definition. The decision below governs disagreements.

### Compatibility and language changes

Josh's decision of Dec 12 refines the Dec 10 rule on disagreements. Existing Spock behaviour
is the compatibility baseline. Lean defines the meaning used by the proofs. When they differ,
reduce the disagreement to a small model, record what the released binary does and compare
both readings with RFD0001. Identify which behaviour users depend on. Fix a defect in the
implementation, the formal definition or the documentation with a regression case.

Try intentional changes behind an experimental flag. Show the benefit on a concrete model.
For example, rejecting reuse of a stale handle prevents a workload from losing an update.
Keep that rule separate from a translator's inability to represent a particular handle layout.
If a change excludes previously legal executions, document the change in meaning. If it only
reduces the search, prove that the reduction preserves the properties being checked.

Before promotion, demonstrate failure on a model that breaks the guarantee, run the full
corpus in CI and benchmark against existing Spock on the same workload. Preserve engine
speed for the same semantics. Josh approves changes to language semantics and guarantees.
Update RFD0001 and the Lean definition together when the language changes.

### Translation proof commitments

We will prove two general results. Both remain open. Define the input language and resource
bounds independently of what the current translator happens to accept.

1. [Translation completeness (#248)](https://github.com/vrai-lang/vrai/issues/248).
   Prove that every valid model in scope translates to a well-typed model. Account for every
   requested property and fairness condition. Today's `accept_iff` includes successful
   translation in the definition of acceptance, so it cannot establish this result.
2. [Semantic preservation (#249)](https://github.com/vrai-lang/vrai/issues/249).
   Prove that the typed model and the IR preserve the source behaviour specified independently
   of translation. Relate initial states, steps, constraints, errors, deadlocks and property
   outcomes. State what transfers in each direction for safety and counterexamples.

[F0020](F0020-lowering-validation.md) already transfers safety from the IR semantics to the
typed model for validated pairs. Neither proposed result by itself verifies the Rust parser,
source graph export or execution of the binary.

### Experimental whole-model composition (#248)

[Whole.combined](../formal/Pipeline/Pipeline/Surface/Tr/Whole/Extension.lean)
proves that a graph satisfying `Whole.Valid` and `Covered Actions Tests` passes
the recording frontend, `trFull` and `accept`. The resulting typed model satisfies
[Retains](../formal/Pipeline/Pipeline/Surface/Tr/FragmentComplete.lean).
It uses the selected init and next actions, one constraint and one invariant,
their names and deadlock checking. The request plan permits an explicit true
deadlock setting or the default. It excludes other settings, even empty
fairness lists. No extra or ignored requests remain.

[Whole.Valid](../formal/Pipeline/Pipeline/Surface/Tr/Whole/Frame.lean) allows
additional files, models and specs. [Selection](../formal/Pipeline/Pipeline/Surface/Tr/Whole/Selection.lean)
uses the first file, whose path must equal the graph's entry path. The graph must
list the requested model and the entry file must declare it exactly once. The
model has no base and explicitly names one spec by an unqualified reference.
The entry file must declare that spec exactly once. The record requirement
remains one record whose only field is `n: Int`.

The recording run of `Surface.Check.checkModel` must succeed in an effect-free
context. Unit zero must match the entry path. The resolved model's identifier,
declaration span and entries must match the source, and the checker must record
the selected spec in unit zero. These checks and the request plan are independent
of translation. Deriving the checker facts from raw syntax alone remains open.
Extra helper declarations are allowed. Coverage concerns the selected bodies
and their called helpers.

The closed initializer constructs the record from an i64 literal. The other
entries take a moved receiver and have a single tail expression. The next action
can mix finite integer choices and calls to declared action methods under nested
alternatives. Calls use the `S` layout, integer literal or shifted-field arguments
and a body accepted by the scalar body builder. The two tests can independently
use scalar guards or integer membership in a filtered or unfiltered comprehension.
The entry budget is 1000, with each descent charged by the grammar. Body and
scalar builders start at depth 16. This judgment does not use the older
`Fragment.Valid` size metric. The result makes no claim about choice errors
or successor semantics. The translator and its handling of errors are unchanged.

In `formal/Pipeline`, `experimental-preservation` includes `experimental-whole-model`.
It audits the proofs, including the rejection lemmas for entry path, model name
and span mismatches. It runs the mixed example, a missing-resolution control
and a graph with sibling declarations and an imported file.
[Example.instanceOf](../formal/Pipeline/Pipeline/Surface/Tr/Whole/Example.lean)
proves the example's selection and body coverage conditional on the frontend run,
table facts and builder checks. The concrete run is an executable observation.
`whole-model-census` takes the path to `surface_ast_dump`, compares the parsed
fixture to the Lean graph and matches exported model names against the inventory.

**Inline actions (#248, experimental).** The separate
[Records.inlineComplete](../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/Inline.lean)
theorem uses the same entry, model and checker identities. A model without a
base supplies its complete behavior in unit zero. It declares init and next,
then optional constraints, invariants and deadlock, in that order. Every
reference needs a recorded site and source declaration. The checked state
type fixes the layout. The theorem requires a sound grammar and coverage
of the layout and bodies. It preserves repeated predicate occurrences,
generated checks and the deadlock setting, which defaults to true.

`experimental-whole-model` checks [two siblings](../formal/Pipeline/scripts/whole_inline.spock)
and mutations of entries, action identity, predicate order and deadlock.
The [fixture theorem](../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/InlineExample.lean)
assumes the recording check and observed table facts. `whole-model-refusals`
compares the exported graph to the Lean fixture and checks the
[inline census](research/whole-inline-frame.md). Six of the 217 models
without a spec reference reach record checks, raising the combined count
from 47 to 53 of 264. None of the six has the checked Nat/Bool layout required
by the fixture grammar. This adds no whole-model admissions to that grammar.

The experimental [checked-body scan](research/whole-bodies.md#executable-scan-and-controls)
for #440 requires a checked Boolean result for every selected invariant and
constraint. It reports Option constructors written as struct literals under
`OptionStruct`. For recorded conversions, the scan follows `natMeet` at
every destination except scalar `Nat`, even if the destination contains
no `Nat`. Each `Option` layer and the leaf consume one unit of the
64-unit allowance. The [boundary controls](../formal/Pipeline/scripts/WholeBodyLimitsTest.lean#L103)
accept 63 layers and report `NatDepth` at the local read for 64 layers.
Unrecorded destinations retain the separate `trDest` rule.

The checker records specialized action keys at the base path
and tracks conflicting ordinary and instance writes. Before root selection,
the [occurrence check](research/whole-bodies.md#occurrence-identity) requires
distinct spans per checker unit and role, including sites with no write.
`roots_spanInjective` proves that selection entails this premise.
`roots_distinctDeclarations` also requires distinct declaration keys
within each namespace, including specialized methods.
`roots_coherence` gives [fresh lookup agreement](research/whole-cache-coherence.md)
for every semantic index. Ordinary aliases and constants resolve in their
own unit with an empty substitution. Generic declarations bind their own
parameters. Concrete impl patterns resolve in the declaring unit with
only the bindings already matched for that impl. Replaying calls in the
same order can repeat a wrong choice. The [first-use control](../formal/Pipeline/scripts/WholeBodyLimitsTest.lean#L1209)
checks both the selected declaration and the evaluated initial state.

At `8f9978f3`, Rust [lowering](../spock/crates/spock_types/src/lower/generics.rs#L443)
still reads the caller's type parameters here. With aliases `X = Bool`
and `Y = Int`, `H<Int>::pick` should choose `impl H<Y>` and return 1.
Called first in `G<Int, Bool>::make`, Rust chose `impl H<X>` and returned
0, so the invariant `x == 0` incorrectly passed. Adding an unused ordinary
caller made Rust report the initial violation at `x = 1`. Lean selects
`impl H<Y>` in both orders.

A disagreement with fresh resolution prevents selection.
`roots_callable` specializes this guarantee to each callable's definition
and signature. The translator and body scan track active calls by that
resolved key. A call from `State::init` to a free function `init` enters
the helper even when it returns `Nat`. On the first recursive call the
scanner charges for translating the receiver again, unpacking the formals
and rebuilding the body under `letRec`. Only an installed signature lets
a recursive call skip the body. Exhaustion reports `BodyFuel`.

The [pattern controls](../formal/Pipeline/scripts/WholeBodyLimitsTest.lean#L69)
check both sides of the fuel boundary. In `require let Some(None) = x`,
even the nullary `None` visits its payload and the empty list of
subpatterns. Six units suffice for the pattern. At five,
the scan reports `BodyFuel` at `None`. A flat value match spends one unit
entering `trArms` before probing alternatives. An action match has already
paid that cost in `trMatchA`. Exhausting a probe stops the match even when
sequential matching could succeed.

Pattern paths in the input graph can have zero segments. After constructor
lookup, the checker and translator bind both `[]` and `[""]` to the empty
name. Both select ordered matching on a variant and stop at that arm.
A qualified path must resolve to a constructor.

For both values and actions the body scan uses the checked payload type
to distinguish a constructor test from a binding. In `Some(None)` against
`Option<Option<Bool>>`, the inner `None` tests the payload. The scan visits
a later `Some(_)` arm and reports `EmptyLiteralType` there for `{}` at
`Bool`. Against `Option<Bool>`, the same name binds the Boolean and covers
every `Some`. The [controls](../formal/Pipeline/scripts/WholeBodyLimitsTest.lean#L1592)
also exercise named fields and shorthand.

Equality and inequality use the recorded operands' layouts to select the
bitvector path. For `State { x: u8 }`, that path checks both operands at
the expected width. The scan therefore charges an extra unit on the left
of `(self, true).0 == self`. Nine units suffice and eight exhaust the
tuple traversal. The same comparison on `State { x: Int }` fits in eight.
For the bitvector layout, `self in {self}` enters the element list
directly and needs six units. An empty set still goes through expression
translation to recover its type. `self in {}` needs five units.

An alias or a conflict at a request path prevents selection. Each body
lookup uses the relevant unit, instance and span. Resolution uses a
path's span and typing uses the
expression's span. The scanner checks intrinsic dispatch independently
and applies Nat conversions before counting elements. It reports
`SiteConflict` at a reached conflicting key, `OpenEnumeration` for
an unknown required cardinality and `UnclassifiedIntrinsic` for an
unclassified call. A wildcard in a let binds `_`, including inside a tuple.
Match wildcards leave scope unchanged. Under [ICR #7](research/whole-bodies.md#ordered-bindings-and-tests-icr-7-509),
a nested let can shadow a constructor name. Guards and arms still test the
constructor. The `experimental-whole-batch` recipe
[checks every map and set key](research/whole-bodies.md#checker-write-coverage)
and requires clean and conflicting fixtures for span and bound writes.
`whole-model-refusals` checks occurrences on parser exports and checker
units, then declaration keys and cache coherence on the recording result.

The scan resolves each reached let annotation with the checker's type
arguments and `Self` binding. It compares the full annotation type with
the translator's replay because the recorded right-hand side may precede
coercion. A plain value let can recover bare `Self` from a recorded struct.
If [replay fails or disagrees](../formal/Pipeline/scripts/WholeBodyLimitsTest.lean#L1424),
the scan reports `AnnotationScope` at the annotation before applying Nat
rules, including for choices and bound actions.

The [shared reachability interface](../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyReached.lean)
for #440 is frozen at round 9. `checkedReached` derives the visits and
statement suffixes from a successful recording check. The
[Result trace](research/whole-bodies.md#companion-amendment-for-result-and-guarded-matches)
records the operand check, identical error type and success binding in a
propagating let. Guarded matches, struct patterns and propagation have
explicit scan limits. The
[checker lemmas](research/checker-lemmas.md) connect selected declarations
to completed visits. [BodySound.familySound](../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyFamilySound.lean)
uses the expression and statement inductions to prove `Records.Sound`
conditionally. They now share the proofs for predicate results, guards
and ordinary action returns. The [remaining obligations](research/whole-bodies.md#from-reached-visits-to-the-model-translators)
include the remaining binding and expression cases and a general layout
rule. The checker mode facts now follow from the recording history. This step admits no additional models.

At `3fb88152`, 47 of 264 models reached the record checks with matching checker
identities. Of those, 15 failed record count and 32 failed field layout. The
other 217 models lacked an explicit spec reference. No model qualified.

At `d909990f`, **0 of 264** corpus models qualify. The first failing
[necessary conditions](../formal/Pipeline/Pipeline/Surface/Tr/Whole/Census.lean)
were file count (43), model list (142), spec count (66) and record layout (13).
The last group contains twelve multi-field records and one record whose only
field is `pc`. No model reached body analysis. The census stops for
individual analysis if a model passes all these preliminary checks.

**Atom declarations (#248, experimental).**
[Records.atomsComplete](../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/AtomFrame.lean)
covers inline models with one or more bindings for local abstract types.
It checks the full ordered model entries. Only atom bindings are separated
when reading the requests. Each binding keeps its position, identifiers,
spans and ordered labels. The checker fixes the type ID, owner and every
label's list of type and index pairs. Distinct types can share a spelling.

[AtomDomains](../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/Atoms.lean)
gives each type the atom layout and a domain numbered from zero. The theorem
requires the ordinary numbering and excludes symmetry, constants and bases.
It still requires independent record and body coverage. The
[fixture proof](../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/AtomExample.lean)
uses recording facts to pin the initial choice and its returned field in
two siblings. A label permutation leaves the numeric domain unchanged,
so the controls check the original label order independently.

The hosted `whole-model-refusals` gate checks the 75 models whose first
extra entry is an atom binding. Of those, 55 encounter constants next and
eight reach record checks. That raises the combined count from 53 to 61
of 264. None of the eight has the fixture grammar's single atom field.
[The design](research/whole-atoms-frame.md) describes the proof boundary.

**Model-bound constants (#248, experimental).**
[Records.constantsComplete](../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/ConstantFrame.lean)
combines checked constant and optional atom bindings with independent layout,
initializer, step and predicate proofs. The [frame](../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/Constants.lean)
matches each root declaration lacking a value exactly once. It retains original
positions, source values, declaration units, binding provenance and the full
entry list. `Constants.collect` needs only the plain context, atom tables,
constant slots and value coverage, so another request frame can use it.

[BoundRead](../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BoundRead.lean)
excludes recorded type bounds with a constant dependency. These reads go
through `trBound` outside the ordinary expression walk. Look up paths in the
bound's defining unit under the caller's instance key and follow calls in
the callee's unit and instance. This includes initialized constants and
reads in helper arguments and bodies. Each recorded endpoint is a root,
even if unused. The test concerns syntactic dependencies under any caller,
regardless of which branches execute. `Bounds.scan_iff` relates a completed
scan of a root to the inductive read relation. Exhaustion stops the census.

`literalBound` derives the exact integer term and preserves the exclusive
flag. [FIFO](../spock/specs/fifo.spock#L14-L15) passes with endpoints 0
and 1. Both [Hanoi models](../spock/specs/hanoi.spock#L10-L12) read `D` and
`N`. The [helper fixture](../formal/Pipeline/scripts/whole_bounds.spock)
reads an initialized constant through two calls and shadows it in a
separate bound. It also checks the recordings for `Box { END: END }` and
`Box { END }`. Both read the constant unless a local shadows it. Shorthand
uses the field name's span in the helper's unit and instance.

[ValueCoverage](research/whole-constants-frame.md) checks all bindings in a
closed context, then visits every selected body and supported callee. The
value rules cover Boolean and integer literals, typed atom labels, finite
sets of labels and references. Body traversal also handles a single explicit
field, receivers, locals, equality, nullary pure calls and a single predicate
`let`. Unsupported forms have no rule. Each [read](../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/ConstantValues.lean)
fixes the recorded function key, unit, span, active stack and remaining fuel.
Induction gives the exact typed destination and path terms.

The [sibling proofs](../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/ConstantExample.lean)
use recording facts to derive initial fields 1 and 2 and three reads each.
The two set reads use Color indices 1 and 0, including one inside a helper.
A local named `LIMIT` contributes no constant read. `experimental-whole-model`
checks the recording and translations on both fixtures and audits the proofs.

`whole-model-refusals` checks 119 of the same 264 identities. Of 64 that
first encounter constants, 58 stop at other requests, one at ordering and
five at `BoundRead`. Of 55 after atoms, 50 stop at other entries and three
at unsupported values. Both `fifo.three_messages` and
`missionaries_and_cannibals.three_each` reach the one-integer-field check
and fail there. This raises the combined count reaching record checks from
62 to 63 of 264. No new model reaches layout or body review or gains admission.
[Issue #440](https://github.com/vrai-lang/vrai/issues/440) tracks family body rules.

**Closed assumptions (#248, #249, experimental).**
[Records.assumptionsComplete](../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/AssumptionModel.lean)
takes a checked inline frame, body coverage and uniform grammar proofs.
It retains every nullary Boolean declaration and path in source order,
including repeats. Each constraint and invariant also needs
[BooleanAt](../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodySites.lean)
for its checked state parameter, whether a receiver or a named argument.
The old assembly theorem specializes the assumption list to empty.
An [independent source traversal](../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/AssumptionReads.lean)
fixes the ordered read sites before the block grammar verifies them.
Conflicting resolutions reject the affected request or assumption read.
The [omission control](../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/AssumptionControls.lean)
shows that a grammar erasing all reads cannot cover the comparison in `one()`.

[Records.assumptionsPreserved](../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/AssumptionSemantics.lean)
equates the ordered source results with evaluation of the translated
assumptions. Safety, the global cover check and clean replay each require
all results to be true. False and runtime error remain distinct. The
[first closed grammar](../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/AssumptionBlocks.lean)
covers Boolean literals and checked integer equality with an optional
quotient on the left. Its source evaluator selects integer literals and
literal model bindings independently. Unsupported blocks yield no source
observation. These results concern assumptions only and give no action
preservation or Rust execution claim.

`experimental-whole-model` audits the proofs. `whole-model-refusals` checks
[the sibling controls](../formal/Pipeline/scripts/whole_assumptions.spock)
and [pins the ordered names and next refusals](../formal/Pipeline/scripts/whole_assumptions.tsv).
Of the 119 constant candidates, 75 pass assumption selection. Only 23 clear
request shape, then 19 stop at range bounds and four at constant values.
Three more atom models pass assumption selection. Two stop at properties
and one at record shape. The [recount](research/whole-assumptions-frame.md#recount)
adds no complete admission.

**Lexical binding (#387).** Helper arguments read the caller's locals even
after translation has introduced earlier formals. The inliner reserves a
prefix disjoint from live target names, including aliases, the receiver and
locals needed when suspended callers resume. Nested actions inherit those
reservations without inheriting the caller's source lookup table. A recursive
call unpacks its arguments from a temporary whose name contains `$`, outside
the source identifier alphabet.
Resolution and recursion still use the original function key. Quantifiers
translate their domain in the outer scope and give a shadowing binder a
fresh target. In [capture.spock](../formal/Pipeline/scripts/capture.spock),
the second argument of `fair(1, x)` must read the quantified 7.
[capture-relay.spock](../formal/Pipeline/scripts/capture-relay.spock)
reads that 7 after a nested action binds its own `x`.
[capture-recursive.spock](../formal/Pipeline/scripts/capture-recursive.spock)
returns 7 even with a formal named `__args`. The `experimental-fragment`
recipe evaluates these next and fairness actions. The Pipeline recipe
`binder-graphs` takes the path to `surface_ast_dump` and compares the corpus
against the translator at `d8c90c30`. It reports exact matches separately
from changes to bound names and checks that both captured fairness cases
fail the comparison.

The integer guard proofs distinguish a fresh quantifier binding from
locals retained in the enclosing scope. [Domains.outerRead](../formal/Pipeline/Pipeline/Surface/Tr/Domains/Universal.lean)
preserves the original target of each unrelated local using its recorded
resolution, lookup and type. The `experimental-binders` recipe checks
`all x in 0..=1 { x < y }` with an outer `x = 12`. The same translated
term returns true for `y = 2` and false for `y = 1`.

Effect substitution puts the suspended workload under handler bindings.
The translator reserves the handler's hidden names for init, next and
fairness, including nested actions. Both translation and the direct reading
check `wfB` and `fwfB` before exposing the substituted model. In
[capture-effect.spock](../formal/Pipeline/scripts/capture-effect.spock),
`experimental-fragment` checks that both readings clear node 0 while
the handler sends to node 1. It also checks that a typed collision in
either next or fairness prevents a direct reading.

**Experimental graph batches (#248).** [Whole2.combined](../formal/Pipeline/Pipeline/Surface/Tr/Whole2/Composition.lean)
runs `accept` in input order and pairs every output with the corresponding
source request. [Job.original](../formal/Pipeline/Pipeline/Surface/Tr/Whole2/Batch.lean)
uses `Whole.combined` unchanged. The second case checks each selected model
against its original graph. A claim about one model gives no guarantee for
an unchecked sibling. Files, models and specs can coexist. A model selects
one spec, possibly imported, or supplies its actions directly.

[Selection](../formal/Pipeline/Pipeline/Surface/Tr/Whole2/Selection.lean)
requires the checked entries to agree with a model without a base. The new
plan consists of qualified init and next references in order and an optional
deadlock flag. It checks the declarations, recording sites, spec lookup and
owning unit. [Kept](../formal/Pipeline/Pipeline/Surface/Tr/Whole2/Model.lean)
fixes both translated actions, deadlock, state spelling and all remaining
metadata. It allows no ignored setting or extra predicate.

[Mixed layouts](../formal/Pipeline/Pipeline/Surface/Tr/Whole2/Layout.lean)
use #379. Integers, booleans and nullary variants do not generate implicit
range predicates. The initializer currently supports integer and Boolean
literals, with one write per field in any order. Next can return the receiver.
For a single integer field it can also match the field against integer
patterns and a final wildcard. Arms can nest unbound alternatives, return the
receiver, or call a method constructing the record from an integer parameter.
This is translation coverage only. Choice errors and successor semantics
are unchanged.

[Pair.both](../formal/Pipeline/Pipeline/Surface/Tr/Whole2/Pair.lean)
covers two models using different specs from a second file. The two
initializers differ in order and values. The deadlock settings differ too.
[Plant.admitted](../formal/Pipeline/Pipeline/Surface/Tr/Whole2/Plant.lean)
covers `specs/fair_recovery.spock plant`, including all three calls to
`State::move_to`. The hand-written target fixes the initial phase at 0.
The next action tries destinations 1 and 2 in order at phase 0, moves to 3
at phase 2 and returns the receiver otherwise. The theorem fixes the
inlined bindings, both guards and their complements, disabled deadlock
checking, empty fairness and all request fields. Unused declarations
stay in the graph.
Both results require the recording checker run and explicit table facts.
The executable checks observe these inputs and the parser agreement.
None of the proofs assumes translator success.

The [controls](../formal/Pipeline/scripts/Whole2Test.lean) run with
`experimental-whole-batch` under `experimental-preservation`. For the full
census, `whole-model-refusals` takes the matching `surface_ast_dump` path
and a JSONL output path in `formal/Pipeline`. It checks the two-file fixture
and the complete plant graph against the parser and removes a helper
resolution to check that translation fails. Ten retention controls require
successful translation before rejecting changed actions, deadlock,
fairness or a sibling property against the plant target. Of 264 inventory models,
**one** survives the two-action filter and has a coverage witness. The two
imported test models are outside the inventory.

**Experimental imported refinements (#248).**
Changing a receiver mapping can leave the accepted concrete model unchanged.
[Racy.admitted](../formal/Pipeline/Pipeline/Surface/Tr/Whole/Paired/Racy.lean)
and [Peterson.admitted](../formal/Pipeline/Pipeline/Surface/Tr/Whole/Paired/Peterson.lean)
pair that model with the exact result of `trRefine st 0`. Given the
[source selection and recording facts](../formal/Pipeline/Pipeline/Surface/Tr/Whole/Paired/Frame.lean),
each theorem derives both translations. The concrete result still lists
`["refines"]` as ignored. The second translation supplies the same model,
the imported spec with its own generated checks, and the typed mapping.
This proves translation even for the racy increment, which can lose an update.

The [census](../formal/Pipeline/scripts/WholeRefinementTest.lean) in
`whole-model-refusals` counts these two witnesses separately from the
two `Whole.Records` witnesses with an empty ignored list. It checks the
input tables and exact outputs on the original graphs, removes action
and mapping resolutions, changes the mapping, and drops the request.

**Experimental stateless model (#248).**
[SumsEven.complete](../formal/Pipeline/Pipeline/Surface/Tr/SumsEven/Model.lean)
covers the original `specs/sums_even.spock mc` graph with variable integer
bound and divisor. Given a successful recording check and the
[table facts](../formal/Pipeline/Pipeline/Surface/Tr/SumsEven/Source.lean),
it proves acceptance and exact typed output. The effective model supplies
both reads of `MAX_NAT` and the two ordered assumptions. The second quantifies
over an inclusive range and calls `even` with the bound variable added to itself.
The result has no state actions, ignored requests or property errors.
This proves translation only. It does not enumerate the
range or establish either assumption.

`experimental-sums-even` audits the theorem and exercises mutations, including
a child overriding an inherited value. `whole-model-refusals` checks the
parser graph and recording facts before counting this instance separately
from the two-action filter. Synthetic models never enter the count.

**Experimental recursive assumption (#248).**
[CarTalk.complete](../formal/Pipeline/Pipeline/Surface/Tr/CarTalk/Model.lean)
uses the same stateless assembly for `specs/car_talk_puzzle.spock model_1`.
Given a successful recording check and explicit table facts, it proves
acceptance and exact typed translation of the effective tuple equality.
Both calls to `pow` inline once. Their recursive bodies unpack the argument
pair under fresh names. The exponents, expected pair, base case, decrement
and multiplication or addition can vary at fixed source sites.

`experimental-sums-even` audits both proofs. `whole-model-refusals` checks
the parser graph, recording facts and translated result, then runs mutations
including a separate selection of a modified sibling. Only the original
`model_1` counts. Its expression uses literals independently of the effective
bindings of `N` and `P`. Translation establishes neither termination nor
the truth of the equality.

The [diagnostic](research/whole_model.py) records all applicable baseline
structural refusals and feature families per model. It follows effective
settings and reachable helper bodies. The 229 spec-count refusals comprise
214 without a declared spec and 15 with multiple specs. Two more models
declare a spec but supply inline actions. Counts overlap across columns.
The old record test rejects 190 layouts and 74 record counts.
There are 168 multiple-model and 43 multi-file cases.

For planning, count each distinct feature family once and exclude the 104
models with observed ignored requests. Enumerate unions of requirements
through cost 19. An optimal bundle needs no feature outside the union of
the models it unlocks. These are projections at the diagnostic's granularity.
They do not establish sufficiency, translation cost or a theorem for the
other models.

| Families | Maximum projected models | Example |
| --- | ---: | --- |
| 7 | 1 | `sums_even.mc` (stateless) |
| 8 | 1 | `fair_recovery.plant` or `die_hard.die_hard` (stateful) |
| 11 | 2 | `hour_clock.hc` and `hc2` |
| 13 | 3 | `ab_correctness.two_data`, `asynch_interface.three_data`, `channel.three_data` |
| 15 | 4 | Previous three plus `die_hard.die_hard` |
| 17 | 5 | Add `hour_clock.hc` |
| 19 | 6 | Add `hour_clock.hc2` |

**Experimental action calls (#249).** [ActionComposition](../formal/Pipeline/Pipeline/Surface/Tr/Preservation/ActionComposition.lean)
evaluates positional integer arguments in the caller and runs one resolved helper body
in a fresh scope. The state has one integer field, `n`. Receiver methods use the Body
builder. Free actions return a parameter in a record. The source declaration at each
site must agree with the checker’s resolution and declaration tables.
[ActionForest](../formal/Pipeline/Pipeline/Surface/Tr/Preservation/ActionForest.lean)
composes these calls under nested binder-free choices and leading `require` statements.
For a selected receiver step it proves translation and equality of ordered successors
and the error bit, including overflow. The examples supply checker entries directly.
This leaves parser acceptance, derivation of those entries and recursive calls open.
The `experimental-preservation` recipe checks these proofs.

**Experimental first-match actions (#249).** [FirstMatch.dispatch](../formal/Pipeline/Pipeline/Surface/Tr/Preservation/MatchDispatch.lean)
aligns the source's first written match with the translator's branch for each
nullary constructor. The arm list must cover the tags, possibly with a final
wildcard. A selected arm that runs `require false` produces no successors and
no error. A later wildcard cannot run in its place.
[FirstMatch.preserves](../formal/Pipeline/Pipeline/Surface/Tr/Preservation/MatchPreservation.lean)
lifts this result to a single integer field and a constructor path at the head
of `S::step`. It needs matching source and checker lookups and evidence for
each arm body. The `experimental-preservation` recipe exercises real checker
recordings on synthetic two- and three-tag trees. Deriving the recordings
from arbitrary accepted graphs remains open.

The result preserves the selected body's ordered candidates and error bit.
If a nested choice mixes candidates and errors, Lean retains both in its raw
result and rejects expansion on error. Serial Spock search stops at the first
error, as described in the [scope ledger](research/scope-ledger.md). This
theorem makes no claim about serial search order.

### Experimental temporal obligations

Use `just experimental-obligations GRAPH MODEL` on the source export of one
bound model. Save stdout and use `just experimental-obligations-recheck GRAPH MODEL SAVED`
to recompute it. Replay compares the graph SHA-256 and the entire ordered
report, including positions, binder values, empty families and duplicates.
Each valuation needs its own check. Both commands require the Pipeline executable.

The [report](../formal/Pipeline/Pipeline/ObligationReport.lean) answers three questions.

* Which full-state steps count? Each weak or strong clause evaluates its
  action independently of next. Both enabledness and occurrence require
  a change of view. Occurrence additionally requires the actual target.
  `constrained` checks enabledness inside the model, while `engine` also
  counts alternatives pruned by constraints. Both follow the same legal
  edges, with implicit stuttering. `activationCore` checks whether the clause
  can be continuously enabled (weak) or infinitely often enabled (strong)
  on a fair run. A reachable enabled state alone does not establish this.
* Does every reachable prefix extend? `good` lists states admitting fair
  suffixes. `unextendedPrefix` ends outside that set. Exit zero requires an
  admitted initial state and closure in both readings. Failure, including
  a fault in any fairness alternative or view, reports `inconclusive` and
  exits nonzero. The search limit is 4,096 states.
* Does the trigger occur on a fair run? For a root state implication test
  only the initial position. For an always implication or leads-to, test
  every reachable position. The second leads-to row asks whether a later
  answer is ever owed. A prefix of state indices ends at the witness or
  trapped trigger. The report distinguishes an unreachable trigger, absence
  at initialization and having no fair run at all.

Exit zero concerns closure alone. Inspect safety and each property separately.
The property search is a graph diagnostic, including counterexample seeds
even when another prefix is trapped. Unsupported contexts have no success
verdict. The [proofs](../formal/Pipeline/Pipeline/Obligations.lean) cover
the evaluated labels, closure and state hits on the validated graph.
They do not certify the exporter, source correspondence, or the diagnostic
search. Ordinary `props`, independent safety and both refinement guards
remain unchanged. Projected fairness is experimental for ordinary
unconstrained models only. The engine comparison in
`just experimental-obligations-test` uses the release Spock CLI, source
`ast_dump`, `walk_dump` and Pipeline on the [distinguishing models](../formal/Pipeline/scripts/obligations.spock).

### C4 review cases

**Fairness.** Support weak and strong fairness with a `changes:` view
([#255](https://github.com/vrai-lang/vrai/issues/255)). The view determines both which
steps count and whether a counting step is enabled. Until the translator supports a
requested condition, report it explicitly and withhold temporal and refinement verdicts
that depend on it. This applies even when the property list is empty.

**Vacuity.** With an initial state, machine closure ensures that every legal finite
prefix extends to a fair run. Compare the [temporal cases](../formal/Pipeline/scripts/temporal.spock).
In `unclosed`, only idle steps are allowed but fairness demands a toggle. No run is fair.
The [checker reports](../formal/Pipeline/scripts/temporal.lean) "machine closure not shown".
That message alone does not prove that fair runs are impossible.
In `refuted`, the bit really does stay off, which also violates the invariant that it is on.
In `mixed`, one property holds and another is unsupported. Neither individual success
justifies aggregate success. Closure under constraints and checking whether an implication's
trigger can ever occur remain open in [#163](https://github.com/vrai-lang/vrai/issues/163).
The [temporal obligations design](research/temporal-obligations.md) gives separate
evidence requirements for counting steps, extending prefixes and witnessing triggers.

**Guards and arm order.** A false `require` disables the branch. An evaluation error
remains an error. A `match` selects the first matching pattern. If that arm executes
`require false`, a later wildcard cannot supply a successor. The
[IR proof](../formal/Pipeline/Pipeline/Lowering/SimMatch.lean) covers patterns where the
constructor alone decides the arm. The [source preservation cases](https://github.com/vrai-lang/vrai/issues/249#issuecomment-7660617212)
remain open. Agreement with the binary is empirical.

## Architecture

```text
.spock files ─Rust parser + module discovery (trusted)─▶ AST JSON + resolved file set
     (tools/spock/ast_dump.rs: a hand-written walk of spock_syntax::ast, built against the
      pinned spock in CI as ir_dump is; no spock change)
AST ─Lean decode─▶ Surface.Program ─check─▶ typed surface ─elab─▶ TT+ model (mode-indexed)
TT+ model ─ TypedTLA.eval / evalAction ─────────────────────────▶ the semantics
          ─ F0018 M3 lower (proved) ─▶ spock_ir ─ verify (proved) ─▶ verdict theorems   [phase B]
          ─ Composed.ofAction (proved) ─▶ Velvet / Veil / Lentil
```

Trusted in phase A besides Lean: the Rust parser, module discovery (`spock_syntax/src/files.rs`,
`SourceRoot`), and `ast_dump`. They are syntax and file lookup; name resolution and typing are
in `check`. `ast_dump` writes the parser's tree and nothing else: no Rust rewrite stands
between what users write and the Lean semantics (see the rule under [Maintenance](#maintenance)).

### Why elaborate into Typed TLA

- One semantics. F0018 proves Typed TLA → IR and is already extending Typed TLA. A second calculus
  would need its own lowering proof and its own bridges.
- Sugar costs no proof: an `elab` clause is a definition.
- Measured cost of a construct with an analogue: `mapOf`, 96 lines added inside Typed TLA, no
  existing line changed (`research/vrai-pipeline/add-construct.md`), plus an M3 case.

### Typing: the algorithm is the definition

`check` is a checker written from RFD0001 and `lower.rs`'s rules (expected-type
propagation, `want: Option<Ty>`, with the operand-order rules of `in` at `lower.rs:3286-3300`).
This note decides that the algorithm *is* the definition of well-typedness; no declarative judgment
is written. Two theorems keep it honest:

- `elab_hasType`: if `check` accepts, every elaborated term is well-typed in TT+, so
  `type_soundness` and `wd_adequacy` apply. `Structs.lean` already proves this shape
  (`desugar_hasType`, `eval_desugar_bisim`) for the pair/sum encoding; this generalizes it and is
  S4's exit criterion.
- Invariance under renaming of locals, which the differential relies on.

Typing is in Lean because types decide meaning: `-` and `<=` on sets versus integers, `|`, `&`,
`^` on sets versus bit vectors, constructor resolution (`resolve_ctor(.., want)`), type domains,
and `Nat` coercions, which are structural over tuples, sets and maps and placed at declared
boundaries (`lower/nat.rs:1-8`, `lower.rs:1543-1560`), so their position decides when an error is
raised.

## TT+

### Constants

Constants are checked, elaborated and evaluated first, in dependency order (with `use` givens and
model overrides), to literals. An erroring constant is a model error, as in the engine, which
evaluates every constant once at load (`compile.rs:709-731`; `Ctx.load`, `SpockIR/Eval.lean:631-635`).
`check` depends on this: IR range types are bounded by constants (`Range { lo: ConstId, hi:
ConstId }`, `spock_ir/src/lib.rs:157-163`; 113 models), while Typed TLA's `range (lo hi : Int)`
takes integers. So the pipeline is `check` with a constant evaluator interleaved, not a straight
`check → elab → eval`.

Range endpoints have a [typed identity](research/whole-bodies.md#range-bound-identity).
The checker folds an exclusive integer literal when its predecessor fits,
retains the declaring unit for constant paths and keys other computations
by span-free syntax, scoped names, type arguments and the pending adjustment.
Two uses of `Cell<0..=1 + 1>` therefore select the same nominal instance.
The retained expression keeps its original recording owner and unit for
translation and the body scan. In particular,
the upper bound of `0..2` and lower bound of `1..=1` can share the stored
value `1`. Retaining `2` and a pending subtraction there would change the
second range to `2..=1` because lower bounds take no adjustment.

### Inlined functions, an action table

`elab` inlines non-recursive `fn`s and methods by `letIn`-bound substitution (`letIn` is strict,
`Eval.lean:416-419`, so call-by-value errors are kept); constants are already literals. Measured
over all model roots (init, next, invariants, properties, fairness, constraints, step properties,
assumptions, `terminal`), against the reachable definitions, with constants inlined
(`census/inline_size_allroots.py`): median 1.4×, 90th percentile 2.6×, maximum 4.5×; the largest
inlined term is 4,100 IR nodes (3,522 among models without recursion). Not measured: TT+ size
after `elab` (domain literals, pattern tests, `checked64` checks) or kernel term size, so CI keeps
a per-model budget on elaborated TT+ size and re-checks it at each pin.

Actions are not inlined. TT+ gets an action table, referenced by id from `bind` and `enabled`,
because the IR has one (`Step::Bind` and `Expr::Enabled` take an `ActionId`): with closed action
terms, M3 would have to allocate actions while lowering, making `lowerA`/`lowerE` stateful and
`sim_a`/`sim_e` carry a context invariant. With a table, M3 maps ids to ids.

The table is a list in topological order: entry *i* mentions (through `bind` or `enabled`) only
ids below *i*. Spock already rejects an action that "reaches itself, through the actions it takes
steps of or asks `enabled` about" (`lower.rs:884-891`), so every accepted model has such an order;
`check` computes it and rejects cycles, and D0 covers the rejection. `eval` and `evalAction` are
defined by recursion on the table prefix, which is the stratification of `enabled` (level = prefix
length) at any nesting depth, with no leaf parameter on `Expr` and no mutual induction. `steps_to`
and refinement's `next_to`/`init_to` become synthesized entries, as `action_to` does in
`lower.rs:2838-2858`.

Recursive functions (tier 6) do not fit a ranked table, so `eval` carries fuel from S3 on, with a
monotonicity lemma (more fuel never changes a defined result) and meaning "the result at any
sufficient fuel" (decision 7). Planned changes to every `eval` statement, done once in S3: the
ranked table, fuel, and the mode record (below). S9 then adds functions to the table without a
further statement change. Constants may call functions, recursive ones included; they are
evaluated by the same evaluator, all of them, referenced or not, as the engine does.

### Evaluation mode

TT+'s `eval` takes a mode record: the short-circuit/exhaustive flag that F0018 plans as R1 (not
built yet: `m3:SimE.lean:15-16` is short-circuit on both sides), extended with an integer mode,
`checked64` or `math`. Under `checked64`, `+ - *`, unary `-`, `/` and `%` (including
`i64::MIN / -1` and `MIN % -1`, `compile.rs:1844`) and `sum` raise an error outside i64, as RFD0001
and the engine do (`SpockIR/Eval.lean:13`). `ToNat` of a negative errs in both modes (`assert`). A model's meaning is indexed by both flags: F0018's
symmetry-dependent short-circuit rule and the integer mode. Division and remainder already
truncate (`TypedTLA/Eval.lean:365-373`), matching Rust.

Consequence for M3: under `checked64`, integer operators get exact IR images, so `sim_e` can be
stated in both directions for them, and overflow verdicts become provable through the IR. Under
`math`, today's one-directional statement stands.

### Constructs

Every spock_ir construct the corpus uses is mapped to exactly one treatment by
`census/allow.py`; there are no unmapped constructs at 4ebea0c. A native construct needs Typed
TLA definitions, `type_soundness`/`wd_adequacy` cases, an M3 case, and, for an action, a
`Composed.denote` case and its `toTransition_ofAction` step.

| Construct | Treatment | Models |
|---|---|---|
| structs, tuples, enums with payloads (incl. `Option`), field/component access, field update paths, `match`, patterns | **native `record`/`variant`**: `record`, `field i`, `setField i`, `ctor i`, `isCtor i`, `payload` | 249 |
| action call in a step (`Step::Bind`) | **native** `Action.bind x i args k` (`i` an entry of the action table) | 207 |
| map literal with a repeated key, `Nat` boundary, `ToNat` of a negative | **native** `Expr.assert c e` | 10 |
| `len` of a set or map | **native** `card` | 102 |
| non-empty sequence literal, `push` | **native** `seqLit` | 61 |
| path update through a sequence index | **native** `seqUpdate` (error out of range) | 3 |
| map comprehension | **native** `mapOf` (on M3 already) | 138 |
| `maps(s, t)` | **native** `maps` | 53 |
| `subsets`, `x: Set<T>` domains | **native** `subsets` | 33 |
| `union_all`, multi-binder set comprehension, domains over enums with payloads | **native** `unionAll` | 45 |
| `slice` | **native** `slice` (error unless `0 <= i <= j <= len`) | 22 |
| `sum`, sequence comprehension (F0012) | **native** `sumOf`, `seqOf` | 0 |
| bit-vector casts | **native** `bvCast` | 2 |
| user `enabled(a)`, `steps_to(a, t)` | **native**, first-success (below) | 21 |
| recursive `fn` | **native** function table + fuel | 43 |
| `random` | rejected | 5 |
| non-recursive `fn`, methods, `impl`, `const`, `use` with givens, model `..base`, `spec` items, named arguments, closures in properties | elaborated (inlining, substitution) | |
| `if` step | elaborated: `any [req c A, req (¬c) B]`; `if` without `else` lowers to `Stop` (`lower.rs:5611`), elaborated as `any []` | |
| pattern matching | elaborated, first matching arm in order: an arm is a test (`isCtor`, equality on literals, tuple/record components, or-patterns as a disjunction) and a binding of `payload`/`field` projections taken only under the test. Exhaustiveness is static (`spock_ir/src/lib.rs:300`), so there is no runtime no-match case. | |
| type domains | elaborated to the type's values in RFD0001 order: `Bool`, ranges and atom types as literals/`rangeSet`; enums without payloads as literals; enums with payloads and structs via `unionAll` of comprehensions; `Set<T>` via `subsets`; `Map<K,V>` (any set of keys, RFD0001) via `subsets`, `maps`, `unionAll`; `Int`/`Nat` domains rejected | |
| `remove` (`mapOf` over `mapDom m` minus the key), `!=`, `>`, `>=`, `subset`, `has_key`, exclusive ranges, `elements`, `min`/`max` (only on `Set<Int>`, `lower.rs:2981`), multi-binder quantifiers, non-empty map literal (with `assert`) | elaborated | |
| range-typed fields | elaborated to synthesized `type_ok` invariants checked before the model's own (RFD0001 "Types") | 113 |
| `require let` | elaborated: `req (isCtor ..)` plus projections | 12 files |
| fixed-width integers other than casts | Typed TLA `bv*`; the typed translator diffs them against `SpockIR.eval` (M3 `lowerE` refuses them) | 4 |
| user effects (`interface`, handlers; user-effects rev 9) | see "Effects" | 0 |
| derived fields (F0012) | elaborated as the defining expression at each use | 0 |
| `within(k)` | rejected in phase A | 4 files |
| `inductive` (RFD0009 `spock prove`), `expect`, `view` | `inductive` and `expect` configure other commands and tests and do not change a model's behaviours, so the semantics ignores them; `view` is rejected until view certificates need it | 4, —, 0 |

### `enabled` and `steps_to`

In a model without symmetry the engine's `enabled` stops at the first successor, and an error
after it is not raised (`SpockIR/Eval.lean:14-17`, `firstOk`). Under a symmetry every branch runs,
so a later error is raised (`compile.rs:1298-1304`: the early exit is emitted only when
`self.permuted.is_none()`). Unlike quantifiers, which are exhaustive only over domains that visit
permuted atoms (`compile.rs:2441-2446`), `enabled` is exhaustive whenever the model declares a
symmetry. `evalAction`'s error flag is OR-ed over all branches (`Actions.lean:69-72`), so TT+'s
`enabled` is a mode-indexed evaluator: first-success in short-circuit mode, all branches in
exhaustive mode, with a lemma relating each to `evalAction` (all agree when nothing errs).
`steps_to(a, t)` is `enabled` of a synthesized entry `bind x a (req (x = t) (ret x))`, as `lower.rs:2838-2858`
synthesizes it. Neither is `TypedTLA.Temporal.Enabled` ("some distinct successor exists",
`Temporal.lean:40`); the names stay separate.

`enabled` takes a table id, so `Expr` does not become mutual with `Action`; evaluation is
well-founded by the table order (above). First-success depends on branch order, so `elab`
preserves the engine's: `any` arms as written, `oneOf` and quantifiers in value order, `match`
arms as written, and `bind` successors in the callee's order. The `enabled` lemmas rely on it.

### Model entries and refinement

`init`, `next`, `invariants`, `assumptions`, `deadlock` map to F0018's `Model`. `constraints`,
`step_constraints`, `step_properties` and `terminal` (19 models at 4ebea0c; F0018's "no corpus
spec sets it" is stale) need `Model` and `Safe` extensions (F0018 cost table: 50–100 lines each).
Temporal properties and weak/strong fairness, including `changes:` views, map to
`TypedTLA.Temporal`, with RFD0001's `[P]`/`<<P>>` rule for step predicates.

Refinement (`refines s via f`, 28 models) is defined as Spock checks it, on reachable steps: the
mapped initial states are initial states of `s`; for every reachable step `u → v`, `f v = f u` or
`f v` is a successor of `s.next` at `f u`; and `s`'s fairness holds of the mapped behaviour. The
step condition is `f u = f v ∨ enabled(next_to(f u, f v))` with TT+'s mode-indexed `enabled`, as
`lower/refine.rs:98-113` builds it, so TT+ and the engine agree in both modes: without symmetry,
an abstract action that errs after a matching successor passes. Whether it should be reported
instead is question 5, a change to spock as well as to TT+. D1 checks `lower.rs`'s lowering of the
step condition pointwise; the init and fairness parts are temporal properties, checked only by D1b.
`Refinement.lean` states a mapping
over all states (`:27-30`); the reachable-step version implies behaviour inclusion by restricting
to the reachable set. That lemma is proved in S7, not assumed.

### Effects

Handlers are resolved syntactically in `elab`. A handler operation is a Spock action (user-effects
rev 9: `interface` declarations, handler structs, `type Net = Bag;`), so an operation call
elaborates to a `bind` of the handler's action, like any action call, and the result is an
effect-free TT+ action that M3, the checker and the differential consume. The Composed reading is
kept as a theorem rather than a pipeline stage: with `elabP m` the `Prog` whose `op` nodes are the
interface operations, `ofAction (elab_h m) ≈ handle h (elabP m)` up to `Act` equivalence
(`handle : Handler E σ ε → Prog E σ ε α → Act σ ε α`, `Composed/Effects.lean:110`). That is the
bridge to the effect theorems (`handle_bind`, `Refines`, `soundness`). Both sides must agree on
how a sub-action's result is passed: `ofAction` has type `Act Val Unit Unit` and `ret` is
`Act.set` (`Composed/TypedTLA.lean:29-55`), so `denote` of `bind` saves the caller's state, reads
the callee's result from the state, and restores it. `elabP` is uncosted while no model uses
effects. TT+ actions reach Composed
by `ofAction`; each native action constructor (`bind`) needs its `denote` case and
`toTransition_ofAction` step. Effects are designed here and built after they land on spock trunk
(0 corpus models use them today).

## Semantic decisions made explicit

The note follows RFD0001, and the engine where RFD0001 is silent; each is a recorded choice.

1. `Int` is checked i64 (RFD0001 "Types"); `math` mode is available for F0018 runs and labelled.
2. `&&`, `||`, `==>` short-circuit left to right (RFD0001 "Meaning"); quantifiers short-circuit in
   value order, except F0018's exhaustive mode over atom-holding domains in symmetric models.
3. An error in any successor makes the step an error (the engine drops partial successors; S4
   cites the line at the pin).
4. Errors (RFD0001's list plus the ones `lower.rs` adds): overflow, division by zero, missing map
   key, sequence index out of range, `head`/`tail` of empty, `choose` with no element, `min`/`max`
   of an empty set (via `choose`; RFD0001's list omits it), duplicate map-literal key, `slice` out
   of bounds, `update` of a sequence out of range, `ToNat` of a negative, bit-vector traps.
5. Deadlock is judged before constraints; a constraint-failing state is checked but not explored.
6. Type domains enumerate in RFD0001 value order, which fixes `choose` over them.
7. Recursion has no depth bound in the meaning: a recursive call means its value at any
   sufficient fuel. The engine's 100,000-frame bound (`vm.rs:497-498`) is a limit, and the
   differential treats it as inconclusive, as the walk diff does.
8. `enabled`, `steps_to` and refinement's step condition are first-success without symmetry and
   exhaustive with it (above).
9. Constants are evaluated once, before anything else; an erroring constant fails the model.

### Experimental integer collections (#249)

The [collection proofs](../formal/Pipeline/Pipeline/Surface/Tr/Collections/Image.lean)
use the finite interval binder's ordered enumeration and lexical extension.
For a single named integer binder, the source image keeps each selected body
value in order. A failed filter or selected body fails the image. Sets sort
and deduplicate the result. A map comprehension with the binder as key pairs
each distinct key with its own unfiltered value, including repeated values.
An integer sequence literal evaluates every element and retains positions
and duplicates. Indexing starts at zero. Missing keys, negative positions
and positions at or beyond the length give evaluation errors.

The theorems assume the scalar layout, local checker facts and bounded scalar
derivations in related environments. They connect the source operations to
the typed translator and evaluator. Frontend acceptance, IR lowering and
engine execution remain separate obligations. The Pipeline recipe
`experimental-preservation` runs `experimental-collections` for the concrete
translation controls and axiom audit.

### Explicit initialization (#170)

For `pipeline verdict`, a checked model without declared or inherited behavior checks its
assumptions alone. The translator carries this decision into `Meaning`, as Rust lowering does
into the IR. For a model with a spec, the translator resolves the spec through the checker's
import aliases and uses the action keys recorded in the spec's unit. A missing resolution
stops translation, even if the entry file defines actions with the same names.

A stateful check reports `empty_init` if no candidate is generated or none passes
the constraints. Assumption failures, initialization errors, undefined constraints and broken
invariants on excluded candidates take precedence. The differential counts matching hard
errors separately from safety agreements. Before comparison, it checks that only models
marked `assumptions_only` by `pipeline census` return `no_states` with a Boolean assumption
result. A stateful `safe` verdict requires a positive distinct state count. Violations fail
the run even if every engine times out. A backend timeout prevents agreement. Any
disagreement observed on another backend still fails the comparison unless explicitly
allowed, and the report records which backends timed out.

The Rust and Lean checkers accept the bare expectation `expect = empty_init;` on stateful
models. The explicit search reports the typed cause `empty_init` for either empty case.
The differential reads this cause independently of the diagnostic wording. The Lean
expectation grader matches that outcome only for this expectation with no unchecked
requests. The raw `pipeline verdict` still exits 150. The focused cases run in
`just init-constrained-diff`.

## The differential

For Spock 0.18, `Check.checkStatic` widens static typing for the 13 models in
`fee_split_rational`, `fp_drift_vs_rational`, `protocol_frames`, `quorum_rational`,
`token_bucket_rational` and `wait_for_deadlock`. D0 and D0.5 check the scalar types,
contextual decimal literals, operations and relation endpoints used there. An accepted
type says nothing about rounding, arithmetic results or the edges a closure reaches.

Proved and certified scope is unchanged. Proof and contract entry points keep the
narrow checker. The new scalar types have no proof layout, and the existing erasure
and certificate refusals still apply.

The [refusal ledger](../ci/elab_refused.txt) records those 13 models and the seven
below. None earns agreement credit. CI flags a listed model if it becomes comparable
or disappears from the corpus.

| Experimental-language exclusions | First proof translation refusal |
| --- | --- |
| `escrow_ghost` · `conserved_escrow`, `leaked_fee` | Struct destructuring in a `let` binding |
| `generic_pipeline` · `calibrated_batch`, `unclipped_gain` | Generic function `map_seq<A, B>` |
| `order_pipeline` · `unchecked_discount`, `validated_orders` | Struct destructuring in `let` (experimental in Spock) |

**Concrete translation needs a bound (`MAX_ATTEMPTS`).** The
[`ddmin_unbounded` model](../spock/specs/ddmin.spock#L579) leaves constants symbolic.
The concrete translator checks every file-level constant and stops at `MAX_ATTEMPTS`.
Rust takes the inductive proof path and finds integer overflow in `State::subset_hit`.
The expression `(idx + 1) * best_len` can exceed the signed 64-bit range before
division. The model deliberately leaves sizes unbounded. It does not declare an
expected overflow.

The temporal inventory keeps all 29 models added in Spock 0.18. For the 13 static-only
models, `trcensus` uses `checkStatic` to resolve requests and compares their names with Rust
IR. Only ordinary `accept` can supply a translated model. For the seven without concrete IR,
`unlowered` pins both refusal messages and lists named safety requests from the source
without giving either checker credit. Imports, spec expansion, laws, temporal requests
and refinements cannot use that path. A missing IR for a successfully lowered model still
fails. The four inline temporal requests in `ddmin` run through both CLIs. The
pointwise diff translates each inline formula by its position among all requests,
compares its shape and evaluates its predicates against the IR. This does not prove
eventual completion. Lean's temporal verdict still refuses the inline request.

Phase A (no M3 dependency):

- **D0, acceptance (one-sided).** On the corpus, Rust accepts ⇒ `check` accepts the model, marking
  out-of-scope properties (CTL, past-time, probabilistic, `within`) unsupported rather than
  rejecting the model. Rust's other
  rejections (about 257 sites) are classified as typing, static semantics, or lint (an irrefutable
  `require let`, `lower.rs:4136-4141`; the temporal level check; symmetry validity); only the
  first two are gates, checked on the 102 tests in `crates/spock_types/tests` plus type-directed
  mutants of corpus models (swapped operand types, a dropped field, a wrong constructor).
- **D0.5, types per surface expression (diagnostic, not a gate).** A span does not determine a type
  in Rust's IR: synthesized nodes reuse source spans, and a module instantiated twice lowers one
  expression twice. Even the outermost node per span leaves 249 ambiguous spans in 74 models (rev 3
  review, `d05.py`). D0.5 keys on (instance path, enclosing user definition, span), skips
  synthesized functions and model fields, compares types structurally after resolving ids (range
  types by evaluated bounds, `Nat` as `Nat`), and reports the count of expressions without a
  unique IR image, with a ceiling in CI. It localizes overload and constructor-resolution bugs;
  D1 catches those that change a value.
- **D1, pointwise meaning.** On the states the engine's walks reach (`walk_dump`) plus sampled
  well-typed states: initial sets, successor sets, error flags, invariants (including synthesized
  range invariants), step properties, and refinement's step condition, compared between TT+
  `eval` of `elab(model)` and `SpockIR.eval` of Rust's IR through `enc`. `elab` keeps field order,
  so the state map is the identity on names. A disagreement is in `lower.rs`, `check`, `elab`, a
  TT+ native's `eval`, the decoder, `ast_dump`, or `enc`; the triage records which.

Phase B needs more of M3 than its cases for the natives. Today `lowerModel` emits an untyped
program: empty `tys`, `types` and `consts`, no properties or fairness, two actions and two
functions (`m3:Pipeline/IR/Model.lean:60-78`), and M3's `Model` has `assumes`, `init`, `next`,
`invs`, `deadlock` only (`m3:Pipeline/Model.lean:25-30`). D1b needs M3 to gain:

- a typed emitter: the type table, the state struct, a type on every node, spans and `files` (the
  Lean codec writes neither, `SpockIR/Json.lean:11`);
- lowering of constraints, step properties, `terminal`, `type_ok`, temporal properties, fairness
  and symmetry; these are tested by D1b, not proved, until F0018 extends `Model`;
- the action table (above), so `bind` and `enabled` lower id to id;
- R1, the evaluation mode, on both sides of `sim_e`/`sim_a`.

Proved: expressions, actions, invariants, assumptions and deadlock through M3. Tested only: the
other model entries and the emitter's types.


- **D1b, whole graph.** Lower `elab(model)` with M3's `lowerE`/`lowerA`, serialize with SpockIR's
  JSON codec (round trip 248/248 on main), load it into the pinned engine through a small loader
  next to `ir_dump`, and run both programs: verdicts (temporal included), distinct and generated
  counts, and reachable-state fingerprints must agree. This covers whole reachable graphs,
  temporal properties and symmetric models at engine speed, and runs the proved lowering on real
  models. It is "lower that and compare the IR", compared by behaviour rather than text.
  (The 248/248 SpockIR JSON round trip and the 190-model walk agreement are `spockir.yml` results
  recorded in project notes at a83e130 and 59dfb84; S1 links the runs.)
- **D2, translation validation.** For models within F0018 `verify`'s reach, a theorem that Rust's
  IR and M3's lowering of `elab(model)` have the same reachable graph under `enc`. For a passing
  model the existing simulation direction suffices. For an erroring one it does not: engine limits
  (set size 2^24, `subsets` over 20 elements, recursion depth) and M3's own guards make the IR err
  where TT+ does not, in either integer mode, so error verdicts stay inconclusive through the IR.

A syntactic IR diff is not a gate: M3 already emits guards `lower.rs` never does
(`m3:Lower.lean:106-111`), and equality would force M3 to copy `lower.rs`'s choices. A normalized
structural diff may help localize a D1 disagreement.

Unchecked for now (to be closed, see "Closing the refusals"): CTL, past-time and probabilistic properties; `random`; bit-vector
models (until `SpockIR.eval` and M3 cover them); temporal verdicts (fairness and refinement's init
and fairness parts included) and symmetric models until D1b; models where `SpockIR.eval` is not
validated by the walk diff (D1 then compares two Lean evaluators; S4 reports how many of the 184
tier-4 models are inside the walk diff's 190); which error a failing evaluation raises (D1 compares
the flag).

The differential is a command as well as a CI job: `spockir surface <file.spock> <model>` runs D0,
D1 and (in phase B) D1b on a user's own model, against the pinned spock, and reports agreement, a
disagreement with the first differing state, or the constructs and properties that are out of
scope.

## What may be relied on

The claim is per link. "Proved" means a Lean theorem; "tested per model" means the differential
runs on the model being checked; "corpus" means tested on the 252 corpus models only; "trusted"
means neither.

| Link | Today | After phase A | After phase B |
|---|---|---|---|
| `.spock` text → AST (parser, module discovery, `ast_dump`) | trusted | trusted; round trip on the corpus | same |
| AST → meaning (`check`, `elab`, TT+ `eval`) | does not exist | the definition; `elab_hasType` proved | same |
| `lower.rs` (AST → IR) | trusted | tested per model on safety behaviour at walk and sampled states (D1), types as a diagnostic (D0.5) | tested per model on the whole reachable graph and temporal verdicts (D1b); a theorem for passing models within `verify`'s reach (D2) |
| IR meaning (`SpockIR.eval`) vs the engine | corpus: 190 models agree on walks | same | engine runs on both IRs (D1b) |
| TT+ → IR (M3) | proved for Typed TLA's fragment, in progress | same | proved for TT+ expressions, actions, invariants, assumptions, deadlock; tested for the other model entries |
| verdict (`verify`) | proved, hand-written terms | same | proved for `.spock` models within `verify`'s reach |

Coverage of every model, not only the ones run, would need the lowering itself proved. One open
option, not a target: ship the proved Lean lowering (`check`, `elab`, M3, compiled) as the
production front end, keeping the Rust engine, JIT and search. Lowering runs once per model at
load, so search speed is unaffected by where it runs. The open costs are bundling a compiled Lean
artifact with spock, and M3's extra guards (`m3:Lower.lean:106-111`) running inside the search.
D1b records engine time on both IRs beside the counts, which measures the second. Rust search
performance is a hard requirement (Josh, Dec 9): `lower.rs` stays the production path, and
the option is parked as issue #40.

After phase A, a user may rely on: `lower.rs` agreeing with the documented meaning on safety
behaviour at the tested states of their model, against an IR mirror tested against the engine.
After phase B: whole-graph and temporal agreement for any model in scope, and per-model theorems
for passing models small enough for `verify`.

## Corpus fit

252 models (216 `specs/`, 36 `examples/`) at 4ebea0c, from an allowlist over every IR construct
(`census/allow.py`, which also walks properties and fairness; `tiers.py`, `modelfeat.py`;
output `census/allowlist-output.txt`). A model
fits a tier when every construct it uses is in Typed TLA, an `elab` clause, or a native of that
tier or below. "Fits" covers the state machine, invariants and assumptions; properties are
counted separately.

| Tier | Adds | Models | `specs/` |
|---|---|---|---|
| 0 | Typed TLA + `elab` | 0 | 0 |
| 1 | action table + `bind` (functions inlined) | 1 | 1 |
| 2 | records/variants | 60 | 39 |
| 3 | `assert`, `card`, `seqLit`, `seqUpdate` | 75 | 41 |
| 4 | collections: `mapOf` 130 → `maps` 151 → `subsets` 168 → `unionAll` 178 → `slice` 184 (`sumOf`, `seqOf` +0) | **184** | 150 |
| 5 | `enabled`/`steps_to` | 202 | 168 |
| 6 | recursion | 245 | 211 |
| 7 | bit-vector casts | 247 | 213 |
| — | `random`, not covered | 5 | |

Of the 184 tier-4 models, 54 have only invariants, deadlock and assumptions; 16 use constraints,
41 step properties, 19 `terminal`, 13 symmetry, 83 temporal properties, 57 fairness (5 strong),
17 refinement, 2 bit vectors; 22 use CTL or past-time properties (out of scope), so 162 have every
property within TT+. Fits but not yet checkable: the 2 bit-vector models (no D1 or M3 route) and,
until S7, the refinement condition of the 17 refinement models. Eight of the 21 `enabled` models
use it only in synthesized helper predicates or a fairness property; they stay in tier 5 until the
census separates them.

## Plan and cost

Supersedes F0018 M5 (its premise of a resolved AST in Rust does not hold) and takes the
census-ordered part of M6. Estimates are judgement, not measurement.

| Step | Content | Days |
|---|---|---|
| S1 | `ast_dump` + file set, Lean `Surface` AST and decoder, round trip on 252 models | 2–3 (done) |
| S2 | `check`: modules and givens, names, typing, `Nat` coercions, exhaustiveness; D0, D0.5 | 8–12 (done, without the effect checks) |
| S3 | the one `eval` statement change (ranked action table, fuel, mode record with `checked64`), records/variants (with `cmp_enc` order cases), `bind`, `assert`, `card`, `seqLit`, `seqUpdate`, with metatheory | 10–15 |
| S4 | constants first; `elab` to tier 3 with all model entries (constraints, step properties, `terminal`, `type_ok`); `elab_hasType`; the effect discipline as part of the meaning (`formal/Discipline` on every effects model, operation marks recomputed in Lean); D1 in CI on the walk-diff harness | 9–12 |
| S5 | collections (tier 4) | 3–5 |
| **Phase A to tier 4** (184 models with D0, D0.5, D1; refinement's condition excepted) | | **30–45** |
| S6 | M3 for D1b: cases for about 12 natives, typed emitter, model-entry lowering, action table, R1; D1b loader and job | 20–30 |
| S7 | temporal properties, weak/strong fairness (`changes:` views, the `[P]`/`<<P>>` rule) and symmetry declarations elaborated into `TypedTLA.Temporal`; refinement on the mode-indexed `enabled` and its inclusion lemma | 7–11 |
| S8 | `enabled` evaluators (first-success, exhaustive) and their lemmas; its M3 case | 4–6 |
| S9 | recursion: functions in the table (fuel is in from S3); tier 6 | 4–8 |
| S10 | `bvCast` and bit-vector support in `SpockIR.eval` and M3; tier 7 | 3–5 |
| **Total** | | **68–105** |

S6 is on F0018's critical path too (M3 is its long pole); it is budgeted here so it is not
orphaned, and is done with that thread. Phase A delivers the check on `lower.rs` on its own; phase
B can be cut back to D1b on tier 2 if the total is too high.

Stop rule: after S4, if triaging D1 disagreements on the 60 tier-2 models takes more than 5 days,
or more than 20 `elab` clauses change after first green, stop and revise the design before S5.

## Rev 5: S3 and S4 on the Pipeline elaborator (Dec 10)

Since rev 4, `formal/Pipeline` (F0018 M5–M13) built most of what S3 and S4 proposed, without a
type check: `Surface/Elab.lean` elaborates the parser's tree into Typed TLA extended with
sequences (`seqSingle`, `seqSlice`), recursion (`letRec`, depth `SpockIR.maxDepth`), checked
64-bit integers and an evaluation mode (M9), constraints, step properties and `terminal`
(`SafeC`, M10) and the effect form (`elabFx`, M11), and every verdict is a theorem `OfElab file
model P`, tested by a pointwise diff against spock's IR (130 of 130 models agree). TT+ as a
separate calculus is therefore dropped: S3 and S4 extend that elaborator and its verdicts. This
revises the architecture above (the TT+ natives, the ranked action table and fuel in `eval`
are not built); the semantic decisions stand.

Decisions (Josh, Dec 10): Lean may accept more than Rust's effect checks. For disagreements see
[the Dec 12 decision](#compatibility-and-language-changes). Integers are checked 64-bit (as M9 does); the differential compares behaviour,
not IR text (as Pipeline's diff does); effects are in the meaning now; a refinement step whose
abstract action matches and then errs is rejected, in both evaluation modes (the engine rejects
it only under symmetry today, so spock changes too); a type named only in declarations no model
reaches is not refused.

| Step | Content |
|---|---|
| S3a | Rust: refuse interface and carrier types only in reached code (decision 7). |
| S3b | Temporal properties: elaborate every `properties` entry into `TypedTLA.Temporal`; verdicts for the shapes the checker decides (`always`, `eventually(always)`, leads-to, under the model's weak and strong fairness); past-time and branching properties listed as unsupported, not ignored. Exit: the 9 in-scope temporal survivors of `ci/elab_mutants_expected.txt` are killed. |
| S3c | Effects: the discipline as a hypothesis of `FxSafe` and `FxRefines`, decided on `elabFx`'s output (a translation of `FAct` into `formal/Discipline`'s terms, or `FAct` lowered to IR with operation marks and the existing translator), so a verdict about a model that breaks the discipline proves nothing. Operation marks are then computed in Lean, not read from spock's IR. |
| S4a | `check` gates the elaborator: `OfElab` requires `Surface.check` to accept the model, and the two AST mirrors (`formal/Surface` with spans, `Pipeline/Surface/Ast` without) become one. Coordinated with the thread merging Leo's syntax changes. Owned by the `elab_typed` work (S4e, below); `Elab.lean` stays with S4d. |
| S4b | Refinement: reject an abstract step that matches and then errs, in Pipeline's `Refines` and in spock (decision 6). |
| S4c | Liveness across handlers. Liveness transfers to a conforming handler for a driver that serves the model's fairness actions (`Served` relative to `ModelCan`, `EffectSubstHidden.lean`); implemented, see below. |
| S4d | Widen the elaborator by census: bit-vector casts, the remaining scope limits. |

### Status of S3 (Dec 10)

- **S3a** (a8bd637). spock's type rules for interfaces and carriers, and its typed effect check,
  look only at what a model reaches.
- **S3b**, implemented. `Pipeline/Temp.lean` is spock's `Temporal` without past, branching and
  probability; `Pipeline/Props.lean` gives it a meaning on fair behaviours (`Temp.Sat`, with
  spock's `[A]`/`<<A>>` reading of step predicates) and a checker for eight shapes, each goal a
  theorem (`checkProp_sound`): `□p`, `□[A]`, `p ~> q`, `□◇q`, `□◇<<A>>`, `◇□p`, and at the start
  `p ⇒ ◇q` and `p ⇒ □q`. Liveness goals are `fair_exit` certificates on a region with untrusted
  SCC ranks. `elab` elaborates every `properties` entry; one it cannot read is listed with the
  reason, never dropped. `ElabProps` (Surface/Verify) asks `SafeC`, no constraints, machine
  closure (sub-action rule, else the exact test) and every property; it is proved of
  `hour_clock` `live`, `scheduling_allocator` `three_clients` and `token_ring` `six` (46,656
  states, 14 s compiled). The diff compares the IR's temporal formulas with `elab`'s, leaf by
  leaf. Exit met: the 9 in-scope temporal mutant survivors are killed (hour_clock 19/19,
  scheduling_allocator 38/38). Corpus against `spock check` (`ci/props_expected.txt`): of 91
  models with temporal properties or liveness configs (21 more have over 10^6 states and are not
  run), `props` proves 66 properties in 44 models, reports 6 as not shown, all of which `spock
  check` reports violated, and disagrees with spock on none. 25 properties use operators outside
  the eight shapes (past, branching, `possibly`) and 5 have no checked shape. CI runs the 83
  models that take under 30 s (55 properties proved, 3.3 min). Not done: liveness under
  constraints (refused), refutation of the new shapes, `within`, past and branching operators.
  The range fix: `len` of a set or map, `flatten` and a union's outer binder enumerate the
  type's values only for closed types (Bool, atoms, sets of those) and otherwise take the
  cardinality of the computed set; before, a range-typed set's `len` counted the whole range
  (found by the lowering check of PR 67).
- **S3c**, implemented as a source check, not as a translation into `formal/Discipline`. The
  effect form (`elabFx`) reads the workload over one ambient handle. That reading is the
  source's meaning only when the source uses its handle linearly; before S3c, `elabFx` accepted
  40 of spock's negative effect test models and `fxcheck` proved 31 of them safe, for instance
  an action that operates on a handle it already used, or drops the handle an operation
  returned (in spock the copy keeps the old handler state, so the meanings differ).
  `Surface/Handles.lean` now decides the discipline inside `elabFx`: one live handle, used only
  as the receiver of an operation the interface declares, renamed by `let`, or put back into
  the state; a used name is used up; every path yields the live handle; a state that holds it
  is read only through its other fields and functions; only `init` makes a handle. A model that
  fails it has no effect form, so every `ElabSafeFx`/`ElabRefinesFx` theorem carries the
  discipline as a hypothesis. Operation names come from the interface declaration, never from
  spock's IR. The commit rule stays semantic (`FxModel.Committed`, per reachable state). Result
  on spock's 135 effect test models (`ci/discipline_expected.txt`): 31 newly refused, all of
  them models spock refuses; 9 spock refuses are still accepted (5 commit cases decided per
  state, 3 interface types named where no handle moves, 1 action yielding the state and two
  values); no model spock accepts is newly refused. Deviation from the S3c row: the check is on
  the source and follows `formal/Discipline`'s `WT` for one handle; it is not proved equal to it.

**S4b**, implemented (Dec 10). Before, `Refines` read the spec's `next` as the successors it
lists and was silent on its error flag (`Model.view` dropped it), and spock's step check,
`f(self) == f(next) || enabled(next_to(f(self), f(next)))`, stopped at the first branch that
matched. A spec whose other branch errs at the image was accepted by both. Now `ImagesOk M A f`
(`Pipeline/Refine.lean`) states that the spec's `init` does not err and that its `next` does not
err at the image of any reachable state, matched or not; `ElabRefines` includes it, and both
routes prove it (`checkRefine_imagesOk`, `IR.verifyRefineIR_imagesOk`): `Model.view` answers
`init` and `next` only where they do not err, as the IR's view already did. Spock checks the
same statement: each refinement has a predicate of the image, `enabled(next_any(image)) || true`
(`Refinement::images`), which the engine checks at `f(state)` after the invariants, once per
distinct image a worker meets (values are interned, so equal images have equal words), and its
`init_to` and `next_any` run every branch (`Refinement::exhaustive`, as `enabled` under a
symmetry). The step check keeps stopping at its first match. Deviation from the S4b row: the
check is per state, not per step, and so also refuses a spec that errs at an image the model
only stutters at; that is the cleaner statement and the same in Lean and spock. Evidence:
`ci/errs/counter.spock` (and spock's fixture `refine_spec_errs.spock`) has a spec that errs at
every image, one that errs only where the model stutters, and a clean one: spock and `pipeline
refine` refuse the first two and accept the third; before, spock accepted all three. The 23
corpus refinements keep their verdicts. Cost: none measured. Checked once per state, it cost
about 10% on ewd998 N=3 with its refinement (1,520,618 states, 8.1 s against 7.3 s); once per
image (Josh's choice, Dec 10) it takes 7.0 s against 7.0 s, and the other refinements show no
change. Not covered: `spock prove` and the GPU backend do not check `images`.

### S4c: liveness across handlers (implemented, Dec 11)

Purpose: say what a liveness verdict about a model with effects gives for a handler other than
the model's own. The proof checks liveness on `F.subst` (the model with its own handler
substituted); spock does the same. Before S4c, `FxRefines.transfers` gave the safety part of a
refinement only, and no temporal property was stated of the effect form. Code:
`formal/Pipeline/Pipeline/FxLive.lean`, `FxModel.lean` (labels), `Surface/Verify.lean`,
`Proofs/ElabFx.lean`; one hypothesis weakened in `formal/Composed/Composed/EffectSubstHidden.lean`.

Decision (Josh, Dec 11): `Q := ModelCan`. The driver's obligation is stated relative to what
the *model's* handler can do, so no `Reflects` obligation falls on the handler; the driver's
own `WF`/`SF` with `Reflects` per handler (the TLA reading) is not built.

Proved, for a driver behaviour `b` under a handler `h` over any state type that conforms to
the model's (`F.Conforms R h t₀`), and a view `v` of the driver's worlds:

    FxProps.transfers : FxProps F → F.Conforms R h t₀ → FxModel.Sees R v → F.Behavior h t₀ b →
      F.Served R h v b → ∀ φ ∈ F.props, φ.SatOn F b

    FxRefines.transfers_fair : FxRefines F A f → FxFair F → F.Conforms R h t₀ →
      FxModel.Sees R v → F.Behavior h t₀ b → F.Served R h v b →
      ∃ α g, A.FairBehavior α ∧ StutterMap g ∧
        ∀ n, evalM F.cfg .empty (Model.env (b (g n)).1) f = .ok (α n)

- `F.Served R h v b`: for each fairness action `i` of the model, `Served` (weak) or `SServed`
  (strong) of the label `fair i`, relative to `ModelCan R (hdOf F.cfg F.ops) id (.fair i)`: if
  the model's handler could take `fair i`, changing its world, from a world related to the
  driver's from some point on (infinitely often, for strong fairness), a step of `fair i` that
  `v` sees follows.
- `φ.SatOn F b`: `Temp.Sat` of `φ` on the workload's states of `b`. The conclusion is exact,
  not up to stuttering, because the properties are stutter-invariant; the refinement's image
  is a fair behaviour of the spec up to stuttering (`StutterMap g`: monotone, onto, steps of
  at most one).
- `FxProps F`: the link's hypotheses, `FxFair F`, every property guarded, and each property
  lifted to the paired states (`Temp.fx`) holds of every fair behaviour of `F.subst`.
  `verifyFxPropsK`/`N` decide it with S3b's checker.

The work list, as built:

1. Labels. `FxModel.emodel` has `fair i` per fairness action. `FxModel.fair_iff`: `WF`/`SF` of
   `fair i` (a step that changes the world) under the model's handler is `WeakFair`/`StrongFair`
   of the `i`-th fairness action of `F.subst`; `fairOn_iff` per declared condition.
2. Lockstep instance. `FxModel.served_subst`: a served behaviour has a fair behaviour of
   `F.subst` with the same workload states up to stuttering and related handler states.
3. Stuttering. `Temp.sat_stutter`, `Temp.sat_stutterRefines`: `Temp.Sat` is invariant under
   stuttering for formulas whose step predicates all stand under a temporal operator
   (`Temp.guarded`). `Temp.fx`, `fx_sat`: the property on `F.subst`'s pairs is the property on
   the workload's states.
4. `FxRefines.transfers_fair`, from 2 and `Refines`.
5. Evidence, kernel-checked (`decide +kernel`, Lean's three axioms): `token_ring.spock` `live`
   over every served handler (`tokenRingLive_transfers_fair`); the negative
   `tokenRingLive_needs_served`: under `Lossy` itself, which conforms, the behaviour that sends
   the token and then never delivers is not served and maps onto no fair behaviour of
   `ring_spec::main`. `tokenRingLive_arrives_transfers`: `FxProps.transfers` on `live` with the
   property "no holder leads to one holder".

Deviations from the proposal:

- **Sub-action hypothesis** (`FxFair.sub`, `Model.FairSub`): at the reachable states of
  `F.subst`, every step of a fairness action is a step of `next`. The matched behaviour takes
  the model's `fair i` where the driver took a step of `fair i`; a simulation matches each run
  on its own, so without the hypothesis that step need not be a `next` step. Decided per
  reachable state (`fairSubOn`); it holds of `live`. The proposal did not have it.
- **The view.** The proposal wrote one `v` for both sides. The model's view must be the whole
  world, or fairness of `fair i` is not `F.subst`'s condition (a fairness action that changes
  only the handler's state is the counterexample). The driver's view is any `v` with
  `Sees R v`: worlds with the same workload state whose handler states relate to one handler
  state of the model look the same. `Prod.fst` always qualifies. For this,
  `hidden_served_subst_seg`'s hypothesis that the views agree on related worlds became: a
  step the driver's view sees is seen by the model's. `hidden_served_subst` and
  `hidden_served_substH` are unchanged.
- **Guarded formulas.** `Temp.Sat` is not stutter-invariant for a step predicate at the top
  of a formula (it reads the first step). `FxProps` asks `Temp.guarded`; every shape S3b's
  checker decides is guarded.
- **Strong fairness** is `SServed`, weak `Served`; the proposal wrote `Served` for both.
- **The fairness actions' syntactic check** is a separate `F.fwfB`, not part of `F.wfB`, so
  `FxSafe` and `FxRefines` are unchanged.

Not done:

- No corpus model with effects declares a temporal property. `elabFx` fills `FxModel.props`
  and `Surface.ElabPropsFx` states `FxProps` of a file, but it is proved of none; the
  `arrives` property is built in Lean from `live`'s invariant. No `pipeline` command, no CI
  row, and `fxdiff` does not compare the properties.
- `Served` is an assumption about the driver and its scheduler that no finite log refutes;
  nothing establishes it. spock can at most report starvation in a trace as a warning (not
  built).
- Handlers with hidden steps (`FxModel` has none; `hidden_served_substH` applies when it gets
  them), liveness under constraints, liveness on symmetry representatives.
- The driver's own `WF`/`SF` plus `Reflects` (`hidden_fair_subst`) is not instantiated.

Base: vrai 9ca873a, branch `s4c`; Lean 4.36.0. spock, TLC and Apalache are
not involved: the statements are about `elabFx`'s output and are checked by Lean's kernel.

### Elab encodings the lowering check needed (implemented, Dec 11)

Purpose: the lowering check (F0020) proves that where spock's IR answers, `elabModel` agrees.
Three encodings of `elabModel` erred where the IR answers; each is changed so that an IR
answer is an answer of `elab` with the same value. The corpus census (258 of 285 models) and
the diff do not change: no corpus model reaches the cases.

- **Set operations.** `len` of a set or map, `subsets`, `flatten` and `maps(D, R)` were
  recursive functions over the set (`Surface/SetOps.lean`, removed), one call per element, so
  a set of more than `recDepth` (100,000) elements erred; spock's sets hold 2^24. They are now
  constructors of Typed TLA, `setCard`, `powerset`, `bigUnion` and `setMaps`, evaluated on the
  set's list of elements (`TypedTLA/Eval.lean`: `flattenSets`, `powersetVals`, `mapsVals`),
  with no bound of their own. `len` no longer enumerates a closed element type. Each has a
  typing rule, cases in `type_soundness` and `wd_adequacy`, a theorem that states its members
  (`mem_flattenSets`, `mem_powersetVals`, `mem_mapsVals`), an IR lowering (the builtins `len`
  behind a check that the value is a set, `subsets`, `unionAll`, `maps`) and a case in `sim_e`
  (`sim_setCard`, `sim_powerset`, `sim_bigUnion`, `sim_setMaps`). `recDepth` bounds only the
  model's own recursive functions, as before.

- **`lo..<n`.** It was `lo..=n-1`, and for an `n` that is not a literal `n - 1` is a checked
  subtraction, which errs at the least 64-bit integer, where spock's `RangeSetExcl` is the
  empty set. As a set it is now `lo..=n` without `n` (`rangeExcl`: `setDiff` of the `rangeSet`
  and `{n}`; a literal `n` whose predecessor is a 64-bit integer is still decremented in
  place). As a type, whose bounds are closed, `lo..<n` has no value when `n` evaluates to the
  least 64-bit integer (`exclBounds`); spock errs there, on the constant `n - 1` of the type.

- **`sum x in S { e }`** over a closed set was the right fold `e1 + (e2 + (.. + 0))`. spock
  adds from 0, one summand at a time in the order of the set's values, and checks each
  partial sum (`compile.rs`, `SumOf`; `SpockIR.evalF`, `sumOf`), so under checked integers
  the two differed: on the summands -1, `i64::MAX`, 1 spock answers `i64::MAX` and the right
  fold errs. It is now the left fold `((0 + e1) + e2) + ..` over the elements in the order of
  their values (`closedElems`), with spock's partial sums. Not done: a sum over a set that is
  not closed, or with several binders, is rejected as before.

Evidence: `ci/overflow/overflow.spock` has the models `below_least` (`0..n` at the least
64-bit integer), `partial_sums` (the summands -1, 1, `i64::MAX`) and `set_sizes`. spock's IR
answers on each. Before the change the diff reported `elab errs, spock does not` on the first
two; now it agrees on all three, and `overflowBelowLeast`, `overflowPartialSums` and
`overflowSetSizes` (`Proofs/Mode.lean`, kernel) prove them safe. A set of 200,000 elements,
more than `recDepth`, has its `len` (checked by the diff on a model outside the corpus).

### S4e: `check` accepts ⇒ `elab` is well typed (in progress, Dec 11)

Purpose: the exit criterion of S4 ("Typing: the algorithm is the definition"), so that the
documented front-end semantics is one object: a model `check` accepts elaborates to a
well-typed Typed TLA model, and `elab` fails on it only at a stated limit. Josh chose the
universal theorem (Dec 11) over a per-model check of `elab`'s output.

**The target (implemented).** `HasType` has no rule for `call`/`letRec`, and the Pipeline
evaluates with `evalM`, so the judgment is `HasTypeM Φ Γ e τ` (`TypedTLA/TypingM.lean`):
`HasType` with a function context. `type_soundnessM`/`action_type_soundnessM`: at every
integer mode and recursion depth, a value of a well-typed term has its (widened) type.
`Model.Typed M S` (`Pipeline/Typing.lean`) types every part of a model with states of type `S`;
`Typed.reachable`/`reachableC`: every reachable state has type `S`; `Typed.inv_bool` and
friends: a predicate evaluates to a Boolean or errs. So on a well-typed model no error is a
type error.

**A proved checker (implemented).** `infer`/`checkAction` (`TypedTLA/TypeCheck.lean`) are
structural, with hints for the nodes whose operands do not fix their type (empty literals,
`inl`/`inr`, `letRec`); `infer_sound`, `checkAction_sound`, `Model.typeCheck_sound`. Hints come
from untrusted unification (`TypedTLA/TypeInfer.lean`); `Model.typeOf_sound`. The census runs it
on every model `elab` accepts and fails on one that does not check: 244 of 244.

**Finding.** `payloadAt` (a constructor's payload, used only under `isCtor`) returned `false` in
the other constructors' branches, so 26 corpus models were ill typed in dead code. It now
returns `unreachable` (`CHOOSE x ∈ {} : TRUE`, of every type; it errs if evaluated). The
pointwise diff agrees on all 26. Rule for `elab`: a dead branch is `unreachable`, never a
literal of another type.

**The theorem, in two parts.**

- (A) `elab_typed`: `elabModel f m = ok M → ∃ S, M.Typed S`. A statement about `elab` alone:
  `elabE` returns its `Ty`, and the invariant is `HasTypeM ⟦Φ⟧ ⟦cx⟧ t ⟦ty⟧` with `⟦·⟧` the
  layout (records → pairs, variants → sums, atoms → `atom`, ranges → `int`). Where `elab` today
  combines operands whose types it has not checked (it trusts `check`), the clause gets the
  check and a refusal; part (B) shows the refusal never fires on accepted input.
- (B) `elab_total` (as first stated; replaced by one-pass acceptance, below): `check f m = ok → elabModel f m = ok _ ∨ elab's error ∈ Limits`, where
  `Limits` is fuel and the constructs `elab` does not model (the census's rejection reasons, a
  closed list). This relates the two algorithms and needs both on one AST (S4a) and `check`
  total (its definitions are `partial`, opaque to proofs).

**Order.** S4a first: `Surface.File` (with spans) becomes the only tree; Pipeline's tree is
`erase` of it (a total function), so `Elab.lean` does not change and the census compares
`erase ∘ Surface.decode` with Pipeline's decoder on the corpus until the latter is removed.
Then `check` fuelled and structural, D0 unchanged. Then (A) by induction on `elab`'s fuel, then
(B) by induction on `check`'s.

**Progress.** S4a (implemented): `SurfaceErase.file` (`Pipeline/Surface/Erase.lean`, total)
maps `Surface.File` to Pipeline's tree after the effect rewrite; `pipeline erasediff` finds it
equal to the decoded dump on 152/152 corpus files and 203/203 `tools/surface/cases` (CI step in
`pipeline.yml`). `check` total (implemented): no `partial` remains in `Surface` outside the
JSON decoder. Every recursive function takes fuel `checkDepth` (100,000, in `Syntax.lean`) and
errs at zero; `repeat`/`while` loops run at most `checkDepth` rounds and err if they do not
finish; the effect rewrite returns a subtree deeper than `checkDepth` unchanged. D0, D0.5 and
D0 on the cases print byte-identical reports before and after.

**Decision (Josh, Dec 11): `elab` reads `check`'s types.** `check` with `record` keeps one type
per expression, keyed by unit and span (`St.tyAt`; two expressions of a unit at one span with
different types are an error, never seen: 91,306 typed spans in 317 corpus models, and no two
expressions of a parser tree share a span). `Pipeline/Surface/Front.lean`'s `lay` is a `check`
type in `elab`'s layout; `pipeline frontdiff` (CI) finds it equal to the state type of `elab`'s
model on 282 of 290 corpus models both accept, and on the other 8 `elab`'s type is `lay`'s with
parts no term fixes read as `bool` by `typeOf`'s defaulting. Next: `elab` takes each node's type
from this table instead of inferring it, and checks every typing step locally, so that (A) holds
by induction without a hypothesis about `check`; (B) is then that `check`'s table passes those
local checks.

Implemented form: a translator `Pipeline/Surface/Tr/*` beside `elab`, over `Surface.Syntax`.
`check` also records what each name resolves to (`St.resAt`: local, constant, atom, constructor,
function), each binder pattern's type (`St.patTy`), each function with its unit (`St.fnDefs`)
and each range bound's expression (`St.boundExprs`). Each translation step returns a `Tm Φ Γ τ`,
a Typed TLA term with its `HasTypeM` derivation, and each step of an action a `Ta Φ Γ τ`, an
action with its `HasActionTypeM` derivation, so (A) holds by construction for whatever the
translator accepts. `trModel` assembles whole models (assumptions, `init`, `next`, the
declared-types invariant, invariants, fairness, constraints, step constraints and properties,
the terminal predicate, and models without states) with `Model.Typed` built from the parts'
derivations; `trModel_typed` states it, on the standard axioms. `check` also records the unit
that declares each type (`St.typeUnits`), since `elab` reads a struct of a used file as opaque.
`pipeline trdiff` (CI) compares every part of every model `elab` accepts with `elab`'s, up to
the names of bound variables, and fails unless each model is translated, typed and equal:
on the corpus 290 models (1,769 parts), and 244 on the exporter's graphs, all equal. Atoms are
numbered from 0 per type, as `elab` without symmetry blocks. `Tr/Alpha.lean` proves that
equality up to bound names keeps typing (`alphaEq_typed`, `alphaEqA_typed`), so
`elab_typed_of_tr` makes `elab`'s own model well typed wherever `trdiff` finds it equal to the
translator's (`Model.alpha`, the check `trdiff` runs): today every model `elab` accepts. `trFull` (`Tr/Full.lean`) gives the rest of `elab`'s result: temporal properties as `Temp`
with a typing (`TempTyped`, `Tr/Props.lean`), the `Stab` and leads-to predicates, the names
lists and the ignored settings; `trdiff` compares all of it (corpus: 115 properties, all
equal). `trRefine` (`Tr/Refine.lean`) gives each refinement with its spec and mapping, typed
(`refine_typed_of_tr`), and `Tr/Sym.lean` the model and refinements under a `symmetry`
setting; `check` records the refinements (`St.refined`), and the translator numbers atoms by
block (`St.atomBases`).

The effect form: `FActTyped O Φ Γ a τ` (`Pipeline/FxTyping.lean`) types an action with
operations, an operation `n` by `O n = some (a, r)`, its argument and result types, and
`FxModel.Typed F W H O` a model with effects: the workload at state type `W`, in which a handle
is `preE`, a Boolean; each operation's handler action from `hV : H, aV : a` to `H × r`. It is
stated per operation, not as `Model.Typed` of `F.subst`, since the handler's state is `preE`
before `init`. `trFx` (`Tr/Fx.lean`) translates the effect form from `check`'s tree: `check`
records the bound interfaces (`St.effects`); the workload is read with the handlers' structs
laid out as Booleans (`St.opaqueTys`) and their actions as operations (`St.fxOps`), which the
step algebra builds as `FAct.op` (`Alg.op`); each handler action is read with its own struct
in the clear. The handle discipline is `elab`'s (`Handles.check`). `trFx_typed` holds by
construction, and `elabFx_typed_of_tr` (`Tr/FxAlpha.lean`) types `elab`'s effect form where
`trdiff` finds it equal: 34 corpus effect forms and 41 of spock's effect test cases (CI), all
equal. Where Rust rejects, the translator differs from `elab` on one case,
`t_field_map_key_iface`: `elab`'s declared-types invariant ranges over a map's keys that are
handles and reads the handler's fields from them, where the translator, correctly, has none.
Not covered: two fields of one interface (`ok_same_iface`), which `FxModel` (one handler
state) does not express.

Josh decided (Dec 11) to replace `elab` by the translator, with the verdicts that ran `elab` in
the kernel moved to compiled checking, since `check`'s string-keyed hash maps do not reduce in
the kernel. That cutover is done (below), and so is (B), in the form below.

**Map literals (#493).** A repeated key fails when the literal is evaluated, even
if both entries have the same value. `trEntries` tests the evaluated key against
the domain of the partial map before evaluating its value. It omits the test
for keys visibly distinct from all previous keys (unequal integer, Boolean or
atom literals, opposite sum injections, or a variable and a match that swaps
its two tags). An explicit `update` still replaces
an existing entry. `just map-literal-test` compares both cases with Spock and its IR.

**Translation fuel (experimental, #249).** Temporaries that used to depend on fuel now
use lexical depth and a role prefixed by `$`. All generated variables use
[one encoding](../formal/Pipeline/Pipeline/Surface/Tr/Base.lean#L29).
`generated_ne_source` proves that their dot-free names cannot equal a
scoped local, even for identifiers supplied directly in a graph.
`generated_ne_state` covers the reserved names `self` and `next`.
Flat matches use `$m` for the remaining sum and `$p` for a bound payload, so source locals
named `__m` or `__p` remain visible in arm bodies.

For patterns in expressions and steps the translator and the body scanner
use `Cx.lookupCtor` at the checked type and the source unit. An exact name on
that type takes precedence. Otherwise the checker resolves the original path,
including imported, aliased and generic constructors. An identifier containing
`::` is a single name. A unique global hit must belong to the checked type,
and its declaration index determines the fields. A failed lookup for a
positional or named pattern cannot stand for an empty payload.

For a variant literal the checker records the constructor owner and index
at the path span. Both consumers use `Cx.literalCtor` to check the owner
against the literal type and retrieve the indexed payload. Inferring a
literal can select the global constructor `leaf::A` even when its type
declares a different constructor whose single identifier is `"leaf::A"`.
An explicit type can select that second constructor.

Flat dispatch checks that each constructor path ends in the resolved
declaration's name. Other spellings and whole-value bindings, including
those inside or-patterns, use ordered matching. This keeps a later wildcard
from taking the place of the selected arm.

Inside a positional or named payload, the field type determines whether a
bare name tests a constructor. For example, `Failure(Off)` must skip
`Failure(On)` when the field has type `Off | On`. Flat dispatch defers to
ordered matching for these tests. `just variant-binder-test` compares both
steps and predicates with Spock IR, including the transition from `On` to
`Off`, and checks that the VM and Lean both report the failing invariants.

A speculative match or comprehension retries only after a completed refusal. Exhaustion
propagates, so increasing the budget cannot switch one successful translation to another.
For a flat expression match, `matchChain` walks the constructor list structurally. Each
branch gets the same budget. In both expressions and steps, `fieldLets` builds payload
projections without spending the arm body's fuel. At the 1,000 units used by `stepIn`,
a wildcard match still fits after 496 ordinary lets and a `Some(y) => 1 + 1` arm fits
after 495. The `experimental-preservation` recipe also checks generated matches against
the budgets accepted at `1943249e` before the fuel changes.

An empty `any` action spends one unit entering `trA` and one entering
`trAny`, even with no binders or arms. At the production budget it fits
after 997 guards. After 998 the scanner reports `BodyFuel` at the action.

In a set comprehension or a tuple-keyed map, `trUnion` can enumerate an
outer expression binder's type in addition to translating its domain.
The scanner checks this separate path for closed types. It charges one
unit for Bool or atoms and two per enclosing set. The final binder,
Boolean quantifiers and `any` skip this enumeration.

For a type binder, the scanner follows the calls that build the domain.
`typeDom` dispatches to `tyDom` for sets and maps. Each element, key or
value starts again at `typeDom` with the same remaining budget as its
siblings. A `Set<Set<Bool>>` therefore needs six units at `typeDom`.
In the two-binder `experimental-whole-batch` fixture it fits after 986
guards. At 987 the scanner reports `BodyFuel` on the first binder.
Tuples and records visit fields through `tyVals`. Options and variants
also enter `variantVals` before visiting payloads. Range bounds inherit
the binder budget through `trBound` and `trAt`. The generated state check
still starts each `trBound` with 1,000 units.

`Tr/Fuel.lean` proves that increasing fuel preserves the exact `trBlock` and `trBlockA` result
for every success and every refusal except exhaustion. This includes the `blockTr` action
specialization. For a recorded `Body` with its `Layout`, `Body.uniform` gives one action for
all sufficient depth and fuel pairs. In related environments the ordered rows and error bit
are stable, including on arithmetic errors. The independent source evaluator also reports
depth exhaustion as an error, so this depth claim requires a sufficient starting depth.
The minima in `Body.budgets` are for derivations. The translator may succeed earlier.

**The cutover (implemented, Dec 11).** The typed translator is the only front end; `Elab.lean`
is deleted. A `Frontend` (`Surface/Meaning.lean`) carries what a verdict reads of a file (the
model, effect form, refinements, the diff's reading, the symmetric model and refinements,
rankings), and `Tr.Frontend.tr` fills it from a source graph. `Surface/Verify`'s statements
take a `Frontend`. Every theorem that named a model of a `.spock` file (the showcase verdicts,
`Proofs/ElabRefine*`, the symmetry verdicts, the F0017 certificates of ewd998 and lock_hs, the
non-vacuity checks) states its input as a source graph (`Surface/GenG`, the exporter's JSON
as a string) read by `Tr.Frontend.ofJson`, and is proved by `native_decide`;
`scripts/axioms.lean` lists them as compiled. What `elab` shared with the lowering check moved
out of it: the front end's limits (`Surface/Limits`), a model's entries (`Surface/Entries`)
and the encoding's term builders (`Surface/Encode`). The CI tools (`ci/elabdiff.py`) read one
source graph per file (`elabdiff.py graphs`); `pipeline frontdiff` and `pipeline trdiff`,
which compared the translator with `elab`, are gone, and `typed_of_tr_alpha` /
`fxTyped_of_tr_alpha` state their typing results for any model equal to the translator's up to
bound names. The pointwise diff against spock's IR (`elabdiff.py diff`), the census, the
refinement, effect, property and verdict checks, and the lowering check (F0020) run on the
translator's models. Census at cutover: 288 of 288 corpus models (`elab` accepted 269).

**Part (B), one-pass acceptance (decided and implemented Dec 11).** The original
proposal would have required a proof that the preliminary checker alone guarantees
translation up to stated limits. Instead, `Tr.accept` (`Tr/Accept.lean`) runs the
checker, translates its state and checks handle discipline on the steps. Failure at
any stage refuses the model. `accept_iff` characterizes this pass. `check_of_accept`
recovers the checker state and translation from acceptance, `accept_typed` establishes
part (A), and `tr_meaning_of_accept` identifies the ordinary model returned by
`Frontend.meaning`. [F0028](F0028-translation-completeness-plan.md#the-248-statement)
proposes a separate completeness theorem starting from the non-recording check.

Whether this acceptance agrees with Rust is a separate empirical question. CI compares
the corpus (`pipeline trcensus` and `elabdiff.py census`) and spock's check cases
(`elabdiff.py trir`, with refusals in `ci/tr_refused_cases.txt`). The latter permits
up to 29 cases rejected by Rust's effect checks that the one pass does not mirror.
`surface d0` compares the preliminary checker with `lower.rs`.

**Temporal coverage.** Acceptance gives a typed model for safety. The translator records
unsupported properties in `TFull.propErrs`. When `trFair` cannot translate fairness (for
example, a `changes:` view), `fairOf` uses an empty list and `ignoredOf` flags fairness.
`ElabProps` requires no property errors and neither setting ignored, as well as `SafeC`,
no state or step constraints, machine closure and satisfaction of every translated property.
`checkElabProps_sound` proves this about the front end's reported meaning. It gives no
guarantee about Rust's lowering or verdicts.

`pipeline props` can show a supported property alongside an unsupported one, or prove
termination despite an invariant violation, with aggregate `ok: false`. If fairness is
ignored or machine closure is unproved, the report explains why
and withholds individual successes. For each checked property, `goalDefined`
requires Boolean state predicates on all searched states and Boolean step
predicates on every explicit next edge, under each instantiated binder.
An undefined trigger or target makes that property `not shown` with a reason
and blocks aggregate success. A defined sibling can still hold.
A failed proof attempt supplies no counterexample.
`pipeline verdict` still checks safety independently. To reproduce from `formal/Pipeline`,
export `scripts/temporal.spock` with CI's `surface_ast_dump` to `graph.json`, then run
`lake env lean --run scripts/temporal.lean graph.json`.

**Experimental projected fairness ([#255](https://github.com/vrai-lang/vrai/issues/255)).**
For ordinary, unconstrained models, `just experimental-fairness-views GRAPH MODEL`
checks properties with each `changes:` closure compiled into the fairness action.
A return counts only when the source and successor views differ. Both enabledness
and occurrence use that action. Search and legal transitions still use full states.
The default commands, effect models and refinement keep their existing refusals.

Before reporting any property or aggregate success, including with no properties,
the experimental route checks each instance at every searched state against the
original action and the separately evaluated view. An error in any branch or
evaluated view, including at a successor outside the search, blocks the verdict.
`FairViews.checkedAt_sound` relates the validated ordered list to the Lean
counting relation. This is finite validation. It does not prove Rust equivalence.
`just experimental-fairness-views-test` compares property outcomes with Spock
and scans the corpus, alongside the label comparisons in
`just experimental-obligations-test`.

**S4d on the translator (implemented).** `pipeline trcensus` runs `Tr.accept` on the
exporter's model entries. It reports refusals and ignored settings and checks how often
Lean accepts a model Rust refuses. `elabdiff.py trir` runs `pipeline trirdiff` on
accepted check cases with IR. It counts inconclusive comparisons separately.
Before the cutover, on 263 models spock lowered, the translator accepted
259 and `elab` accepted 244. The 15 beyond `elab` agreed with spock's IR at every compared point. Beyond
`elab`:

- settings that do not change the transition system are listed as ignored, not refused:
  `hidden`, `inputs`, `environment`, `log`, `view` (5 models with the cases);
- `random x in s { e }` is the choice `oneOf x s`, then the outcome; the probability
  properties are not modelled (5 models);
- a `match` as a step on a value that is not a variant, or with literal or nested patterns,
  is read arm by arm, each arm under its pattern's condition and the later arms under its
  negation (4 models);
- `steps_to(a, t)` is `t`'s value, then `enabled`'s reading of `a` with each step's value
  compared with it (1 model);
- a derived field is its method, as in `elab`;
- `Nat` as a scalar (RFD0018; 2 models, and `ci/nat/boundaries.spock`, which makes each
  conversion fail on its own). `Nat` is laid out as `int`, and its declared-types invariant
  is `0 <= x`. A value that meets a declared `Nat` (a struct's or a constructor's field, a
  parameter, a function's result, a constant, an annotated `let`, `to_nat()`) goes through
  spock's checked conversion: `let x = e in if 0 <= x then x else` an error. The translator
  converts at every such place whatever the value's own type, which is spock's answer
  because a `Nat`-typed value is never negative. `Nat` inside an option, a tuple or a
  collection is refused (spock rebuilds such a value part by part where it meets a declared
  type, and `check` does not record where), as are a recursive function and an action's
  result over `Nat`.

**Guarded match expressions (#158).** In the ordinary typed translation,
`checkMatch` checks the Boolean guard and body under the pattern bindings.
Only unguarded arms count toward coverage. `trGuarded` binds the scrutinee
once and tests arms in source order. `trAlternatives` selects the first
matching alternative before evaluating its guard. A false guard skips
the entire arm, an error propagates, and a missed pattern masks the guard.
This uses the existing pattern and type layouts. Default Spock rejects
guards in action bodies, including let initializers, so Lean does too.
The compact effect and contract paths still exclude guarded matches.
`just match-guards-test` compares refusals, reachable steps and predicates
against Spock's lowerer and IR, and checks the defined example against the VM.

**Result and struct patterns (#158).** The checker interns each built-in
`Result<T, E>` as the ordered variant `Ok(T) | Err(E)`. For a function-body
`let x = e?;`, the typed translation evaluates `e` once. Only `Ok` runs
the rest of the function. `Err` returns the same payload immediately, even
when the function changes the success type. Destructuring an earlier let
keeps its bindings in scope and continues checking for later `?` bindings.
The checker requires identical error types. Named struct patterns use
declaration indices for projections and coverage, so fields can be omitted
with `..`, renamed or reordered.
The flat matcher checks the payload type before binding a name. For example,
`Err(Zero)` tests the constructor `Zero` with the nested matcher. Treating it
as a variable would also catch `Err(Negative)`.

In a `let` or domain binder, a bare name always introduces a local, even
inside a tuple or struct. For example, `let (Wrap, _) = pair;` binds the
first component even if `Wrap` is also a constructor. Match arms and
`require let` still test constructors.

Spock gates struct `let` patterns on `experimental-struct-lets` (the CLI's
`experimental-compat-profile` feature; `experimental-upstream` implies it). The profile prints a warning
that execution under it is unverified, and the default build is unchanged. Both default
checkers refuse the whole `order_pipeline` file because one action uses
that feature. The experimental `pipeline verdict --experimental-struct-lets`
enables the same binding form for a safety comparison. `just result-patterns-test`
compares both `order_pipeline` models with the opted-in VM and checks ordinary match
patterns, error propagation and refusals against the default build.

Refused: a constant whose value needs itself (spock refuses it; it was a `letRec` that never
returns). Bit vectors: `u8`..`i64` lay out as Typed TLA's `Ty.bv`. An unsuffixed literal takes
the expected fixed-width type; `+ - *` are checked `bvArith`, `/ %` `bvDivRem`, `& | ^ << >>`
`bvBitwise`, `wrapping_*`/`saturating_*` their modes, `to_<ty>` the checked `bvCast` (from `Int`
or another width) and `to_int` `bvToInt`. `SpockIR.eval` runs `spock_ir::bitvec`'s operations on
`Val.int`, and the IR reading retypes an integer at a fixed-width position. `ci/bitvec/ops.spock`
puts every `u8`/`i8` operation at the type's bounds; its 58,146 states agree with spock's IR,
errors included. On `tools/surface/cases` the translator
accepts 29 models that spock refuses, all by spock's effect checks, which `check` does not
mirror. The plain translator reads a model with effects with its handler substituted, as
`elab` does, and refuses it where the effect form's handle discipline (`Handles.check`) refuses
its steps (`Tr.disciplineOf`; 68 accepted before). State predicates are not held to the
discipline: the plain model reads a handler's fields there, as spock does. The 29 left are
the commit rule (6; decided per reachable state, F0019 S3c), a handler per key (9), handles
swapped between two handler fields (8), an operation the trait lacks (2), a handler built
outside `init` (2), a handler read in a derived field (1), and an interface as a map key (1).

### Closing the refusals: every feature spock accepts gets a Lean verdict (plan, Dec 11)

Decision (Josh, Dec 11): Lean may not refuse a language feature that `lower.rs` accepts. This
reverses "Unchecked, by design or for now" above for CTL, past-time and probabilistic
properties. Lean's search limits (states, time) are a separate, scale gap: a model past them gets
`unknown`, not a refusal.

**Dec 11 inventory.** The typed translator over 590 `.spock` files (corpus, `tools/surface/cases`, spock's
`tests/` and `examples/`, `ci/`, `research/`): 554 models, 341 that spock accepts. It reads 537;
of the models spock accepts it refuses 17. `pipeline props` on the 537: 434 searched, 93 past
30 s or 10^6 states, 10 with an erring step (`unsafe` belongs to `pipeline verdict`).
52 properties have no Lean
meaning, 14 are read but not a shape the checker decides.

| Gap | Models / properties | Close by | Owner |
|---|---|---|---|
| User generics: generic structs, aliases, variants, impls, turbofish, impls on built-in types | 3 cases (0236–0238) | Monomorphise in the translator from `check`'s instances (PR 110 records them) | F0019 |
| Pure traits, laws, trait bounds | 3 (`garage` fixtures) | As generics; each law is an invariant of the generated `M_laws` model (the pure-trait desugar, PR 124) | F0019 |
| An action called inside an expression | 5 | First-success call as in `enabled` (S8): the action's result, or no successor | F0019 |
| `Nat` inside an option, tuple or collection | 1 | A `type_ok` check where spock rebuilds the value at a declared type | F0019 |
| A recursive variant (`Chain`) in the state | 1 (case0072) | A recursive type in Typed TLA (open; the abstract type `Who` there already reads as atoms) | F0019 |
| `sum` over a set that is not closed | 1 (`derived/lease`) | `sumOf` over any finite set value | F0019 |
| A read action returning `-> (S, T)` (`check`) | 3 (`effect_cases/ok_r_*`) | Port spock's read-action rule into `check` | typed translator |
| Past time: `once`, `historically`, `since`, `prev_distinct` | 17 properties | History fields added to the state (the standard compilation); the past formula becomes a state predicate | F0019 |
| Branching: `possibly`, `inevitably`, `potentially_always`, `always_branch`, `possibly_fair` | 14 | Fixpoints over the finite reachable graph, each with a certificate (witness paths, SCC ranks) | F0019 |
| Qualitative probability: `almost_surely`, `positively_all`, `positively_exists` | 13 | Graph algorithms on the Markov chain of `random` choices (almost-sure reachability via bottom SCCs); qualitative only, as spock | F0019 |
| `within(k)` and other shapes the checker does not decide | 21 | A general LTL check: tableau product with the model, fair-SCC certificate (the Lasso plan, `engine-proof`) | F0019 |
| `expect` | 44 models | Compare the verdict with the expected outcome | F0019 |
| `rankings`, `inductive` (`spock prove`) | 25 | The obligations as `Pipeline` VCs (F0017) | later |
| `hidden`, `log`, `view`, `inputs` | trace settings | No effect on `check`; recorded as such, not refused | — |

Refinement, symmetry and effect forms are the typed translator thread's port (S4e).

**Status (Dec 11, implemented).** The rows owned by F0019 down to `sum` are closed, as is the
read-action rule (typed translator). Generic impls and pure-trait instances inline by instance
key (`Cx.key`; `check`'s per-instance maps), so `Lww<Bool>::merge` and `Bool::merge` are distinct
callees. `Nat` nested in an option, tuple, set or map's values reads as
`let x = v in if natParts(x) then x else unreachable`, where `check` records the expected type
(`wantAt`). `sum` over a set that is not closed is a `letRec` fold; a binder over a map type
ranges over `UNION {[D -> V] : D \in SUBSET K}`. Over 609 files the translator reads 582 of 583
models `check` accepts; the one left is case0072's recursive variant. `trdiff` agrees on every
model `elab` also reads, and `trir` on the 59 case models beyond `elab` (121,570 comparisons).

**Impl selection (#487).** Resolve the call's type arguments in the caller. Resolve a
concrete pattern in the declaring module with only the impl parameters bound by earlier
arguments. The caller's type parameters and `Self` cannot change which method gets cached.
For example, given `type X = Bool`, `impl H<X>` still matches `H<Bool>` when the first
call comes from `G<X>` specialized at `Int`.

Discovery and lowering match constructor arguments and tuple components from left to right.
In `impl<X> H<(X, Bool), X>`, the first tuple component binds `X` and the second argument
must equal it. Once all parameters in a pattern are bound, resolve the whole pattern in
the declaration. A bound parameter takes precedence over a selective import even inside
a tuple or alias argument. The alias body uses its own declaration scope.
Given `type Row<U> = Seq<U>`, the pattern `Cell<T, Row<T>>` matches
`Cell<Int, Seq<Int>>` because the first argument binds `T` before `Row<T>` expands.

**Ledgers.** `elabdiff.py trir --refused LEDGER` holds the translator's refusals against a
ledger (`ci/refusals.py`): `ci/tr_refused.txt` for the corpus (empty) and
`ci/tr_refused_cases.txt` for `tools/surface/cases` (case0072). CI fails on a refusal not
listed and on a listed model the translator now reads. Properties without a Lean meaning
(the rows from past time down) are not yet in a ledger; `pipeline props` reports them.

## Status after S2

Built against the `spock/` copy in this repository (it carries the effects front end), not spock
trunk. Code: `formal/Surface` (Lean, about 3,600 lines), `ast_dump` in
`spock/crates/spock_types/examples`, `tools/surface/`, CI job `.github/workflows/surface.yml`.

- **S1.** `ast_dump` serializes `spock_syntax::ast` with serde plus the file set of each model,
  and, per model, `lowered` (null or `lower.rs`'s first error) and with `--types` the IR type of
  every node with a source span. The Lean decoder round-trips every file (161/161).
- **S2.** `check` (`Surface/Check/{Base,Expr,Model}.lean`) ports `lower.rs`'s checking pass for
  pass, without producing IR: model resolution and inheritance, givens, type and constant
  ordering, expected-type propagation, `compatible`/`needs_coerce` and the structural `Nat`
  coercions, constructor resolution, method typing (bit vectors included), patterns and
  exhaustiveness (Maranget's usefulness algorithm), actions and step blocks, temporal shape
  checks, fairness, refinement, and model settings. Each alternative of an or-pattern must
  bind the same names once each, with the same types. An outer local cannot supply a missing
  binding, even when the guard or body could read it. Error selection copies `lower.rs`: one error
  per constant, function and action, the first by (file, span). `Surface/Effects.lean` ports the
  handler substitution (interfaces resolved to handler types, operation paths renamed).

Not mirrored, so `check` accepts a superset of what `lower.rs` accepts in these places (D0 is
one-sided, so this cannot fail it):

- the effect checks after substitution: opacity, linearity, `commit`, handler conformance and the
  typed effect checks;
- `order_consts` ordering constants through functions (2 test cases);
- `probability_model`, the shape of a `log` call chain, branching and past-time depth bounds,
  and `MAX_EXPR_DEPTH`.

Results. CI runs every row, fails on a D0 failure or a D0.5 difference, and requires a minimum
number of compared models and expressions per row so an empty or broken dump cannot pass:

| Check | Input | Result |
|---|---|---|
| D0 | 283 corpus models | 283 agree (all accepted) |
| D0 | single-edit mutants of every corpus entry, seeds 1–30 (`tools/surface/mutants.py`): 4,830 mutant files, 848 rejected by the parser, 6,969 models | 0 failures; 1,717 accepted by both; 5,244 rejected by both, 5,220 with the same first message; 8 accepted only by `check` |
| D0 | 233 sources from `crates/spock_types/tests` (`tools/surface/cases/`, a snapshot with a model block added where a test supplies none; 30 fail to parse, 232 models) | 0 failures; 29 rejected by both, 18 with the same first message; 83 accepted only by `check` (87 before Rust accepted the 4 cases below) |
| D0.5 | corpus | 74,577 expressions same type, 0 differ, 6,207 without an IR node at the span |
| D0.5 | mutants | 414,847 same, 0 differ |

Every case accepted only by `check` is one of the unmirrored checks above. Of the 24 differing first
messages on mutants, most are a different first error of the same model (for example "is an
action: bind its state…" reported before another error), and three are messages `check` words
more briefly than `lower.rs`; none is an acceptance difference. The mutants are skewed toward
type mismatches (56% "expected X, found Y"); exhaustiveness fires 8 times, and ambiguous
constructors and negative `Nat` literals never, so those rules rest on the corpus and the test
sources. Expressions without an IR image are flattened updates, `self` and blocks. `check`
takes about 0.3 s for the whole corpus.

Limits of S2 as a base for S3 and S4:

- `check` returns its state, not a typed tree: constructor resolution, coercion placement and
  operator choice are computed and discarded. S4's `elab` needs them, so `check` will emit a
  typed AST (or `elab` re-derives them; the first is planned).
- D0.5 compares types before coercion, so where `ToNat` goes is not tested until D1.
- Every definition is `partial def`, opaque to the kernel, so `elab_hasType` cannot be proved about
  `check` as written. Either `check` becomes fuelled and structural, or the theorem is stated over
  `elab`'s output (a typed tree checked by a total checker). To decide before S4.
- No Lean unit tests; all evidence is differential.

Effect discipline (decided Dec 9, Josh): Rust's effect checks are not ported. `docs/discipline.md`
already makes the Lean checker in `formal/Discipline` (`WT`, `SCommitted` on IR actions,
`accepted_discipline`) the normative discipline, with Rust's checks a fast first pass. In S4 the
surface meaning of an effects model is `check`, then that checker on every action, then a Lean
recomputation of the IR's operation marks (`Action.op`) from the calls into the bound handler's
operations, so no mark is trusted. Until phase B the checker runs on Rust's IR; a model Rust rejects
has none, so there the two can be compared only where Rust accepts.

Measured (`research/surface-semantics/effect-checks-vs-discipline.md`): of the 87 test models Rust
rejects and `check` accepts, with Rust's effect checks off, 74 lower; `formal/Discipline` refuses
70 and accepts 4. Rust now accepts those 4 too: renaming a handle or the state with `let`
(`let b = a`, `let s = self`; the old name is used up) and actions no model reaches. Rust remains
stricter where an alias is dead and the old name is used instead (`l_alias_*` cases): Lean accepts
those, since the handle is used once.

Constraint semantics for S4 is adopted
from `formal/SpockIR/SpockIR/Constraint.lean` (PR 41) so the two layers agree: a state
constraint guards the successor, not the source; an excluded successor is checked for invariants
but neither stored nor expanded; a step constraint drops the step, not the state; initial states
are filtered by state constraints only; constraints run in list order and an error is a search
error.

## Maintenance

- **Lean reads the parser's tree.** Every Rust rewrite or desugar that decides what is accepted
  or what a program means is ported to Lean and runs there on the raw tree; `ast_dump` only
  serializes the parse. Today that is the pure-trait desugar (`spock_types::pure` →
  `Surface/Pure.lean`) and effect traits read as interfaces (`effects::traits::lift` →
  `Surface/Effects.lean`). `ast_dump --rewritten` adds Rust's rewritten tree, and
  `surface rewrite` fails CI unless Lean's equals it on the corpus, the check cases, and their
  pure-trait mutants. A new rewrite in the Rust front end needs its Lean port in the same
  change. Lean must not refuse a language feature spock accepts.
- The spock pin moves deliberately. A CI job builds `ast_dump` at the pin and runs D0, D0.5 and
  D1. The number of models `check` accepts is a ratchet: it may not fall without an explicit
  change to the expected count. Any D1 disagreement fails the job.
- A new surface construct costs an `elab` clause when it is sugar (tens of lines), or a TT+ native
  (about 100 lines with an analogue, 250–400 without) plus an M3 case.
- A meaning change in `lower.rs` appears as a D1 disagreement at the next pin bump and becomes a
  recorded decision, which is the point.
- Cost: a second front end for a language that changes weekly. The AST is 804 lines of Rust types;
  most churn is sugar.

## Risks

- `check` is the largest unknown: `lower.rs` interleaves inference with lowering, so its rules are
  read out, not ported.
- S3 changes every `eval` statement once (ranked action table, fuel, mode record); fuel's
  monotonicity lemma is the riskiest part. S3 should not start before this shape is accepted.
- Records/variants change the value representation, which F0018 lists as non-local (`Order.lean`,
  `cmp_enc`, `Canon`, `evalX_equi`).
- Kernel-sized terms: `checked64` adds a check per arithmetic node, and inlining grows terms up to
  4.5× (CI budget above). F0018 may run `math` mode when an M1 run shows no overflow.
- `elab` remains a definition; `elab_hasType` and the differential are its checks.

## Questions for Josh

1. Resolved Dec 12. See [Compatibility and language changes](#compatibility-and-language-changes).
2. `Int` as checked i64 in the meaning (recommended, RFD0001), with `math` as a labelled mode?
3. Compare behaviour (D1 now, D1b once M3 covers the natives) rather than IR text, as recommended?
4. Effects: designed now, built after `interface` lands on spock trunk (recommended)?
5. Should refinement report an abstract action that errs after a matching successor? Today the
   engine passes it without symmetry and reports it with symmetry; rev 3 copies the engine.
   Recommended: report it in both modes, as a spock change made together with TT+.

## Shortcuts

Deliberately deferred work. Each one has an open [`shortcut`](https://github.com/vrai-lang/vrai/issues?q=label%3Ashortcut) issue that says what was skipped, why, the risk and what closes it. This is not the semantic scope (see "What may be relied on").

- [#158](https://github.com/vrai-lang/vrai/issues/158): the ordinary typed route handles guarded
  match expressions within the supported pattern fragment. Higher-order closures,
  `?` outside unannotated function-body name bindings, generic functions, ghost-field semantics, floats, `Char` and `String`
  remain open. Static checking alone supplies no executable layout.
- [#175](https://github.com/vrai-lang/vrai/issues/175): no temporal claim inventory across the corpus yet (requested claims, omissions, slow models), and no new temporal operators.
