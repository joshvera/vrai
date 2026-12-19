# F0019, #440. Statement induction

[BodyStmt](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmt.lean)
uses the actual checker runs underneath [the proposed statement](whole-bodies.md).
The `experimental-whole-batch` recipe builds it and checks all 761 named
theorems with [the axiom audit](../../formal/Pipeline/scripts/WholeBodyStmtTest.lean).
Theorems `valueInduction` and `actionInduction` prove
statement composition conditional on the indicated child hypotheses.
The selected run supplies the let lookup equations. Neither induction
asserts whole-model soundness.

## Resume after the F0029 investigation

The code head is `3444d35ea` on `codex/induct-stmt`. The last trace7c
READY was `97898726c`. The two later commits, `c1c1ad5c8` for local
projections and `3444d35ea` for tuple elements, are unreviewed. Focused
Lean checks passed for `BodyStmtDefinition`, `BodyStmtMatch`,
`BodyStmtSpread`, `BodyStmtProducts`, `BodyStmtMeet` and
`WholeBodySoundTest` (216 markers, 829 axiom reports).

`BodyStmtFamily.statementCases` still takes `OtherRhs`, shared
`Expressions`, `Picks.Expressions`, `Picks.KeyChildren`, `Invoke.Cases`,
`Branches.Forks` and `Branches.Leaves`. The tuple work extends the
constant definitions used by match scrutinees under `OtherRhs`.
If the current proof continues, next extend `Paths.LocalUse.value`
to binary operands reading an earlier let, accounting for checker
operand order and the other operand's interval.

With typed evidence, reuse the statement inductions, `LocalBindings`,
layout and translation lemmas, `IfRows.translate` and the executable
controls. Have each checked occurrence supply the resolved binder,
operand order, checked type and conversion choice. Use those facts
in place of reconstructing visits and slot survival from spans.
Still prove that successful checking produces the evidence and
that translation respects its scope, layout and fuel.

## Interface change request for #440, folded exclusive map keys

ICR #11 was accepted and applied in `f7fce1bb`. The reproducer below describes the earlier scanner.

At `9233bea9` (whole-bodies `4e7e9f1b`, ICR #10), `Picks.KeyObservations`
is false. The scanner accepts a selected initializer whose map draw
exhausts translation fuel. This blocks `ActionLetChildren.draw`.

### Reproducer and controls

Let `B = 9223372036854775808`. The initializer draws
`let m = one_of(maps((B-1000)..<B, {1}))` and returns `State { x: 1 }`.
Both bounds are integer literals in the graph. The upper bound exceeds
the signed 64-bit maximum by one. The next action returns its receiver.

All six graph controls below passed `Check.checkModel g "demo" true`,
`roots`, `stateOf` and `entryAt` for both selected actions under
`lane_lean.py`. The only requests are `State::init` and `State::next`,
with no effects. The first five rows use exclusive upper bounds.

| Lower literal | Upper expression | Enumeration | Quoted keys | Scan | Init and whole model |
| --- | --- | --- | ---: | --- | --- |
| B − 1001 | B − 1 | closed 1000 | 1000 | bodyFuel | out of fuel |
| B − 1000 | B | fallback | 1000 | success | out of fuel |
| B − 1000 | negation of literal −B | fallback | 1000 | success | out of fuel |
| B − 1000 | block returning B | fallback | 1000 | success | out of fuel |
| B − 1 | B | fallback | 1 | success | success |
| B − 1000 | B (inclusive) | fallback | not closed | success | success |

[Observation.step](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyValues.lean#L135)
evaluates both endpoints. `checked B` fails with `integer outside checked range`.
[Enumeration](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyValues.lean#L268)
maps that failure to fallback, so [picks](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyLimits.lean#L304)
skips the key budget. But [rangeExcl](../../formal/Pipeline/Pipeline/Surface/Tr/Cx.lean#L296)
sees the **translated** upper term `.intLit B` and replaces it with
`.intLit (B-1)` before evaluation. The resulting inclusive range is closed.
[trOneOfMaps](../../formal/Pipeline/Pipeline/Surface/Tr/Expr.lean#L1286)
enters `trPicks` with 998 fuel and 1,000 keys. Both `stepActOf` and
`trModel` return `translator: out of fuel`. Even the one-key case refutes
[`Observed`](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtKeys.lean#L66),
which rules out fallback for nonempty quotable results.

### Proposed fix and impact

Recommend a scanner-only fix in the contextual range observation. For an
exclusive range, propagate an uncertain upper endpoint failure as
`.unknown` unless the scanner can establish that translation still evaluates
that endpoint. This gives the existing `openEnumeration` limit instead of
silently accepting fallback. Retain ordinary inclusive behavior. To preserve
coverage, count a provably folded literal using its predecessor when that
predecessor fits, and keep the conservative case for other possible folds.
A check on the surface literal constructor alone misses the negation and
block controls. Apply the rule inside `observe` so nested ranges use it too.

The large exclusive cases must produce a named limit. An exact count
would give `bodyFuel` at unit 0, `State::init`, span `⟨11030,11038⟩`,
and keep the one-key example accepted. Conservative rejection can lose
coverage for small ranges. Changing `rangeExcl` instead would change existing
translation behavior. No change to selection, judgments or graph inputs
is needed.

<details>
<summary>Lean fixture using the WholeBodyLimits graph helpers</summary>

Use the [imports and helpers through graph](../../formal/Pipeline/scripts/WholeBodyLimitsTest.lean#L58)
inside `namespace WholeBodyLimits`. The control uses the model, provenance,
limits and entry imports.

```lean
private def foldedGraph (keys : Expr) : Graph :=
  let vals := Expr.mk (.set [.mk (.int 1) ⟨11042,11043⟩]) ⟨11041,11044⟩
  let maps := Expr.mk (.call (ref "maps" 11025) [.mk none keys,.mk none vals]) ⟨11025,11045⟩
  let pick := Expr.mk (.call (ref "one_of" 11018) [.mk none maps]) ⟨11018,11046⟩
  let draw := Stmt.let_ (.mk (.path (path "m" 11014)) ⟨11014,11015⟩) none pick ⟨11010,11047⟩
  let tail := Expr.mk (.struct (path "State" 12000) []
    [(ident "x" 12008, some (.mk (.int 1) ⟨12011,12012⟩))] none) ⟨12000,12014⟩
  graph (ty "Int" 45) none [] (initBody := some (.mk [draw] tail ⟨99,12016⟩))

#eval show IO Unit from do
  let top : Int := 9223372036854775808
  let lit (i : Int) : Expr := .mk (.int i) ⟨11036,11037⟩
  let neg := Expr.mk (.unary .neg (lit (-top))) ⟨11035,11037⟩
  let nested := Expr.mk (.block (.mk [] (lit top) ⟨11034,11038⟩)) ⟨11034,11038⟩
  for (label,hi,width,incl) in [("below",lit (top-1),1001,false),
      ("limit",lit top,1000,false), ("neg",neg,1000,false),
      ("block",nested,1000,false), ("small",lit top,1,false),
      ("inclusive",lit top,1000,true)] do
    let keys := Expr.mk (.range (.mk (.int (top-width)) ⟨11030,11031⟩)
      hi incl) ⟨11030,11038⟩
    let g := foldedGraph keys
    let st ← IO.ofExcept ((Check.checkModel g "demo" true).mapError (·.msg))
    let .ok rs := roots st | throw <| IO.userError "selection failed"
    let r := rs.initial
    unless r.key == "State::init" && rs.next.key == "State::next" &&
        rs.tests.isEmpty && st.effects.isEmpty do throw <| IO.userError "unexpected requests"
    let c := Pipeline.Surface.Tr.Cx.forCall st r.unit r.key r.fn.name.text
    let (_,ty) ← IO.ofExcept (Pipeline.Surface.Tr.stateOf st)
    for root in [rs.initial,rs.next] do
      let _ ← IO.ofExcept ((entryAt st root.key).mapError (·.msg))
    IO.println s!"{label} {repr (scan st)}"
    match enumeration c keys with
    | .error e => IO.println e
    | .ok (.closed n) => IO.println s!"closed {n}"
    | .ok (.fallback msg) => IO.println s!"fallback {msg}"
    let .ok ⟨.set .int,a⟩ := Pipeline.Surface.Tr.tr 998 .empty (fun _ => none) c keys
      | throw <| IO.userError "no keys"
    match Pipeline.Surface.Tr.closedElems (Φ := .empty) (Γ := fun _ => none) "maps" .int a.e with
    | .ok ks => IO.println s!"actual {ks.length}"
    | .error msg => IO.println msg
    let init := Pipeline.Surface.Tr.stepActOf st ty (r.fn,r.unit,r.key) (fun _ => none) false
    match init with
    | .ok _ => IO.println "init ok"
    | .error msg => IO.println s!"init {msg}"
    match Pipeline.Surface.Tr.trModel st with
    | .ok _ => IO.println "translated"
    | .error reason => IO.println reason
```

</details>

## Contextual key observations, ICR #10

Fixed in whole-bodies `4e7e9f1b`. The evaluator and its equations are
public. The following records the original proof interface gap.

At `abf252ab` (whole-bodies `676d0923`, including ICR #9), the statement
proof needs a way to induct on the **source** observation of each key
expression. This is a proof interface gap. The receiver fix passes and
I found no new soundness counterexample.

### Counterexample to induction on the public projection

The [statement control](../../formal/Pipeline/scripts/WholeBodyStmtTest.lean)
compares two integer endpoints in the same context at the same span.
`BodyLimits.enumeration` returns the same error for `0` and `9`. Placing
each in the same inclusive range with lower endpoint `0` gives different
results, `.closed 1` and `.closed 10`. Translation and `closedElems` return
one and ten keys respectively. Thus equal child projections do not give
equal parent observations. The control runs in `experimental-whole-batch`.

There is also no parameter for a receiver, lexical values or remaining
observation depth in [`enumeration`](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyValues.lean#L268).
It always starts at 1000 with empty locals and no receiver. In the ICR #9
method below, evaluating the receiver node in isolation loses precisely
the input supplied by the caller. Lean rejects references to the private
`BodyLimits.observe` and `BodyLimits.checked` from the statement module.

### Requested change and impact

Please expose a proof interface in `BodyValues` for the existing observation
result (integer, Boolean, atom, count, unquotable, failed or unknown),
indexed by depth, context, local values, optional receiver and expression.
Provide its constructor equations, including the block and call transitions,
and the projection to `enumeration`. Publishing the existing evaluator and
the helper equations it uses would suffice. This keeps a single evaluator.
No changes to execution, limits, selection or the checked judgments are
needed.

[`Picks.count`](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtKeys.lean)
already proves the bound on quoted keys given agreement on the evaluated
values. The open `Picks.KeyObservations` case needs the contextual facts
to prove that agreement for nonempty quotable sets. The statement proof
handles empty lists, free variables, symbolic choices, the last value visit
and fuel for earlier picks. The same observation equations can support
the quantifier lane's map binders.

## Receiver shadowing in map key counts, ICR #9

Fixed in whole-bodies `29260370`. The scanner keeps the receiver separate
from lexical bindings. Rerunning the graph below reports 1,000 keys and
`bodyFuel` for both large cases. The small case counts 46 and translates.
The table below records the original failure.

At `ebd21964` (whole-bodies `3e2eb2f3`), the scanner accepts a selected
initializer whose first and only statement runs out of translation fuel.
This blocks `ActionLetChildren.draw`. The `Picks.Terms` bound requires
fewer than 998 closed keys here. The scanner counts one and the
translator enumerates 1,000.

### Reproducer

In model `demo`, constants `a` and `b` denote distinct atoms of `Tag`.
The initializer draws `m` from `one_of(maps(a.keys(), {1}))` and
returns `State { x: 1 }`. The method binds a local named `self` to `b`,
then compares the **receiver node** `.selfValue` with `a`. The true
branch returns the inclusive range from 0 to `hi`, the false branch
the singleton range from 0 to 0. This is a graph input. No source
parser is needed.

I ran these cases with `lane_lean.py` using the
[graph helpers in WholeBodyLimits](../../formal/Pipeline/scripts/WholeBodyLimitsTest.lean#L19).
All three passed `Check.checkModel g "demo" true`, `roots`,
`entryAt` on both selected actions and `stateOf`. The requests are
`State::init` and `State::next` with no predicates or effects.

| Local | hi | Scanner count | Closed keys | Scan | Selected init and whole model |
| --- | ---: | ---: | ---: | --- | --- |
| `self` | 999 | 1 | 1,000 | success | both out of fuel |
| `test` | 999 | 1,000 | 1,000 | `bodyFuel` | both out of fuel |
| `self` | 45 | 1 | 46 | success | both succeed |

Renaming just the binder to `test` gives the expected diagnostic at
unit 0, `State::init`, span `⟨11030,11038⟩`, with detail
`closed map keys at zero remaining fuel`. The smaller range isolates the
wrong count even when translation succeeds.

<details>
<summary>Lean fixture in namespace WholeBodyLimits</summary>

```lean
private def keyCall : Expr := .mk (.method (ref "a" 11030) (ident "keys" 11032) []) ⟨11030,11038⟩

private def shadowGraph (shadow : String) (hi : Int) : Graph :=
  let decl := Item.type ⟨ident "Tag" 10, [], .atoms, ⟨5,14⟩⟩
  let tags := ModelEntry.atoms (ident "Tag" 403) [ident "A" 410, ident "B" 413] ⟨398,416⟩
  let ca := Item.const ⟨ident "a" 355,ty "Tag" 358,none,⟨349,362⟩⟩
  let va := ModelEntry.const (ident "a" 425) (ref "A" 429) ⟨419,431⟩
  let cb := Item.const ⟨ident "b" 366,ty "Tag" 369,none,⟨363,373⟩⟩
  let vb := ModelEntry.const (ident "b" 435) (ref "B" 439) ⟨432,441⟩
  let local_ := Stmt.let_ (.mk (.path (path shadow 510)) ⟨510,514⟩) none (ref "b" 517) ⟨506,519⟩
  let cond := Expr.mk (.binary .eq (.mk .selfValue ⟨525,529⟩) (ref "a" 533)) ⟨525,534⟩
  let range (o : Nat) (h : Int) := Expr.mk (.range (.mk (.int 0) ⟨o,o+1⟩)
    (.mk (.int h) ⟨o+4,o+7⟩) true) ⟨o,o+7⟩
  let body := Expr.mk (.if_ cond (.mk [] (range 540 hi) ⟨538,548⟩)
    (some (range 555 0))) ⟨521,563⟩
  let fn : FnItem := ⟨false,.fn,ident "keys" 461,some ⟨.move,466,470⟩,[],
    applied "Set" 475 (ty "Int" 479),.mk [local_] body ⟨500,565⟩,⟨458,565⟩,[]⟩
  let impl := Item.impl { ty := ident "Tag" 450, typeParams := [], traitPath := none,
                          traitArgs := [], tyArgs := [], span := ⟨445,568⟩, items := [fn] }
  let vals := Expr.mk (.set [.mk (.int 1) ⟨11042,11043⟩]) ⟨11041,11044⟩
  let maps := Expr.mk (.call (ref "maps" 11025) [.mk none keyCall,.mk none vals]) ⟨11025,11045⟩
  let pick := Expr.mk (.call (ref "one_of" 11018) [.mk none maps]) ⟨11018,11046⟩
  let draw := Stmt.let_ (.mk (.path (path "m" 11014)) ⟨11014,11015⟩) none pick ⟨11010,11047⟩
  let tail := Expr.mk (.struct (path "State" 12000) []
    [(ident "x" 12008, some (.mk (.int 1) ⟨12011,12012⟩))] none) ⟨12000,12014⟩
  graph (ty "Int" 45) none [decl,ca,cb,impl] (initBody := some (.mk [draw] tail ⟨99,12016⟩))
    (settings := [tags,va,vb])

#eval show IO Unit from do
  for (x,hi) in [("self",999), ("test",999), ("self",45)] do
    let g := shadowGraph x hi
    let st ← IO.ofExcept ((Check.checkModel g "demo" true).mapError (·.msg))
    let .ok rs := roots st | throw <| IO.userError "selection failed"
    let r := rs.initial
    unless r.key == "State::init" && rs.next.key == "State::next" &&
        rs.tests.isEmpty && st.effects.isEmpty do throw <| IO.userError "unexpected requests"
    let c := Pipeline.Surface.Tr.Cx.forCall st r.unit r.key r.fn.name.text
    let (_,ty) ← IO.ofExcept (Pipeline.Surface.Tr.stateOf st)
    for root in [rs.initial,rs.next] do
      let _ ← IO.ofExcept ((entryAt st root.key).mapError (·.msg))
    let init := Pipeline.Surface.Tr.stepActOf st ty (r.fn,r.unit,r.key) (fun _ => none) false
    match init with
    | .ok _ => IO.println "init ok"
    | .error msg => IO.println s!"init {msg}"
    let .ok a := Pipeline.Surface.Tr.tr 998 .empty (fun _ => none) c keyCall
      | throw <| IO.userError "no keys"
    let .ok ks := Pipeline.Surface.Tr.closedElems (Φ := .empty) (Γ := fun _ => none) "maps" .int a.tm.e
      | throw <| IO.userError "no quotes"
    IO.println s!"actual {ks.length}"
    IO.println s!"{x} {hi} scan {repr (scan st)}"
    match enumeration c keyCall with
    | .error e => IO.println e
    | .ok (.closed n) => IO.println s!"closed {n}"
    | .ok (.fallback msg) => IO.println s!"fallback {msg}"
    match Pipeline.Surface.Tr.trModel st with
    | .ok _ => IO.println "translated"
    | .error reason => IO.println reason
```

</details>

### Cause and requested change

[The checker](../../formal/Surface/Surface/Check/Expr.lean#L882)
reads `.selfValue` from the method receiver. The
[translator](../../formal/Pipeline/Pipeline/Surface/Tr/Expr.lean#L1091)
keeps that receiver in `Cx.self`, separate from ordinary locals.
[BodyLimits.observe](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyValues.lean#L99)
instead puts the receiver into the local association list under
`"self"`. The binding prepends `("self", B)`, so the observer takes
the false branch. [The picks scanner](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyLimits.lean#L304)
then budgets for one iteration. Starting at 1,000, `trBlockA` passes
999 to `trOneOfMaps`, which passes 998 to
[`trPicks`](../../formal/Pipeline/Pipeline/Surface/Tr/Expr.lean#L1302).
The actual key list cannot fit.

Please carry the receiver separately in the observer. Preserve it
through blocks and branches, reset it at constants and receiver-free
calls, and install the actual receiver on method entry. Read
`.selfValue` only from that slot. Keep lexical lookup for ordinary
paths, including a path named `self` and its receiver fallback.
No graph restriction or translator change is needed. Recheck other
uses of `observe`, including range bounds. Both large cases should
report `bodyFuel`, and both scanner and translator should count 46 in
the small case. This change belongs in the reviewed limits implementation.

## Calls with no dispatch write

[StmtReached.inherited](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtReads.lean)
cuts the committed action at the let. A specialized hit must come
from an earlier statement, a child check, a later statement or the
tail. Each source subtree has zero occurrences of this resolution
key. The specialized table must therefore miss. Only an ordinary
fallback read remains in `Sites.Inherited`.

[`Apart.statement`](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtApartStmt.lean)
reduces both earlier and later statements to expression checks.
[`Apart.action`](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtApartAction.lean)
separates a probe's own write from checks of its receiver, type arguments
and actual arguments. The gate follows a refutable guard, a draw and a
bound action in one specialized state. It checks all four function
writes and excludes resolutions at the pattern and `one_of` spans.

[`Apart.tail`](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtApartTail.lean)
follows the checker fuel for steps, blocks and branches. The loop for
`else if` retains the occurrence bound on its current expression.
The control checks both conditions, both then blocks, the domain of
an `any` binder and both alternatives. `Sites.Change` now requires an
actual value expression run with a missing resolution site.

[`Sites.noChange`](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtReads.lean)
proves by induction on checker fuel that expressions cannot supply
a specialized target for a disjoint resolution site.
[`Apart.simple`](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtApartExpr.lean)
rules out literals, paths, fields, indexing, projections, unary
operations, ranges, tuples, sets, sequences, map literals, set and
sequence comprehensions, blocks and quantifiers. The sequence control
checks that a later call supplies the element type for an earlier
`None`, with separate constructor and function resolutions.

[`Apart.method` and `Apart.call`](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtApartDispatch.lean)
also exclude method and function calls. A method can use a fallback
receiver or a built-in. A named call can check an action inside
`enabled` or `steps_to`. The control checks that `enabled(tick(read()))`
records the action and argument while leaving the built-in site empty.

[`Apart.fields`](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtApartFields.lean)
uses membership in the checked field list for explicit values. Shorthand
fields use the path checker. The same module covers the two paths
through map comprehensions. [`Apart.guarded`](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtApartMatch.lean)
and `plainMatch` follow indexed arms even if inference changes their
order. Controls check the domain and value of a map, then a struct
update with a guard, both arm bodies, a scrutinee and a base call.

[`Apart.binary`](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtApartBinary.lean)
carries the operand bounds through left-chain flattening and uncoerced
pair checks. [`Apart.conditional`](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtApartIf.lean)
keeps the bounds for the current expression and every collected branch.
The gate checks an empty first set, a later chain of unions and a final
block. The nested conditional receives a type and no function resolution.

[`Sites.outside`](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtSites.lean)
reserves the callee key across the caller's entire source unit.
It separates all signatures, impl arguments and struct fields,
including the signature of the action itself. The gate records an
ordinary function in an unused sibling's return-type bound. Its
path can coexist with inferred `Some` only at a distinct resolution
span, even when the expression spans stay distinct in both runs.

[`Sites.directNeighbors`](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtOrdinary.lean)
cuts the recorded visits at the exact checker index. For a direct
action, the charge for its tail expression rules out a second
ordinary visit to that body in the same unit. Other direct bodies
have no occurrence of the selected resolution. The gate checks
both preceding and following siblings with distinct expression
spans and an aliased callee path.

[`Sites.instanceNeighbor`](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtHeaders.lean)
separates direct visits from methods classified for instantiation.
The positive filter result survives from either registration branch
to the final environment. A direct occurrence would need a negative
result at the same impl, since a second owner would duplicate the
resolution. The gate contrasts concrete, generic and built-in impls.

[`Registry.Sources.visits`](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtRegistry.lean)
transports a method property through the direct pass and both drains,
given its establishment in setup and preservation by visits and lowering.
`Sites.neighbors` uses this for the impl filter. The gate stamps a
built-in action, checks the queue depth boundary and reads its nested
call from the instance table after the visit.

[`Log.advance_stampImplAt`](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtLogStamp.lean)
preserves the origin of each pending method, even when checking
an earlier signature queues more work. Generic and built-in lookups
supply the actual registered impl. Visits and model lowering now
preserve the same property. The gate looks up the second method
of a pair and checks that a second lookup leaves exactly the two
original visits in declaration order.

[`Sites.sources`](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtRegistration.lean)
derives the initial registry from the recorded declaration pass.
Type and constant setup preserve the empty registry. Both registration
branches use the actual source item and positive test, and the later
passes preserve this evidence. Thus `Sites.neighbors` requires no
separate registry, stamping or lowering assumptions. The gate checks
that an alias registered through the type-name table is absent from
ordinary headers and queued only on demand.

[`StmtReached.ordinaryWriter`](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtReads.lean)
uses the same committed visit for the prefix, the source reservation and
the ordinary lookup. [`Sites.writer`](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtTransfer.lean)
locates a transition that installed the target in setup, model lowering,
the selected action or another visit. The last case carries the direct
body exclusion above. This identifies the source checks for
`LetLookups.valueCall`. The gate lets a model lookup write an action
at the empty inferred-`Some` path and checks rejection only for a
collision in the same unit.

[`Sites.Installs.atVisit`](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtInstall.lean)
locates a visit's ordinary change in the checked block or an ordinary
receiver lookup. A receiver that names an alias can run a range
endpoint before the block. The control observes this ordinary write
and checks that the occurrence walk rejects a collision with the
selected action. `Sites.Installs.note` ties the actual function write
to its unit, span, recording flags and target.

[`StmtReached.localWrite`](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtReads.lean)
cuts the selected action at the checked prefix and suffix. For a skipped
dispatch any ordinary target introduced in that block must come from
a disjoint statement, tail, annotation, receiver or argument, or from
instance setup during the probe. Each case retains checker progress from
the block entry. The gate checks the ordinary writes before, inside and
after a let and in its tail while the inferred `Some` site stays empty.

[`StmtReached.ordinaryWrite`](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtReads.lean)
combines those cuts for the inherited fallback. [`Sites.Ready`](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtReady.lean)
recovers the committed declaration indexes and impl sources at model
lowering, receiver lookup and block entry, including visits popped from
either queue. The evidence follows the actual prefix to each candidate
write. An unselected block needs the span exclusion only when its
recording owner is ordinary and the unit matches.

[`Ordinary.step`](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtOrdinaryStep.lean)
follows the checker at arbitrary fuel. It rules out a function write at a
reserved ordinary resolution key when the input syntax is disjoint.
Declaration tables carry the same evidence at each declaration's home.
This covers lookups from instance bodies that return to the ordinary
unit. The selected action may contain the call, so the proof tracks only
table provenance across that block and watches the key again when
checking disjoint children. Formula registration retains the check that
the item is not an action.

[`StmtReached.noInherited`](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtReads.lean)
starts with the resolved files and carries the ordinary exclusion across
setup, each committed visit, model lowering and both queues. At the
selected block, `Sites.LocalWrite.excluded` checks each candidate against
the table evidence after its actual prefix. This proves
`LetLookups.valueCall` under root selection. The gate checks that the
checker accepts a parameterless formula function and rejects an action
with the same return type and body.

[BodyStmtInline](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtInline.lean)
recovers the scan for the actual receiver and arguments of a bound
action. `StmtReached.boundLayouts` derives the result and parameter
layouts, including the receiver. `InlineScan.checks` also rules out a
receiver mismatch, a Nat result and an active call. The gate varies
only the receiver type to check the missing-layout diagnostic.

[BodyStmtArguments](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtArguments.lean)
assembles `inlineA` from the receiver, destination terms and callee
block. `Calls.probeInputs` recovers the actual receiver and argument
checks. `StmtReached.boundArity` combines their count with the committed
declaration, so zipping the argument terms cannot drop a parameter.
`InlineScan.room` proves enough fuel remains for every binder.
The gate checks that a variable receiver stays in place and a computed
receiver gets one temporary before the explicit argument.

[BodyStmtPicks](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtPicks.lean)
assembles `one_of(maps(keys, vals))` on both translation paths.
`StmtPath.pickFresh` excludes every pick from the caller's live names.
Quoting the keys again after extending the environment preserves their
count. The closed loop builds the map from its typed picks before
resuming the suffix. Symbolic domains resume directly under a map
binder. `Picks.Terms` still requires the two set terms, sufficient fuel
for the actual key count and repeated value-set terms in the extended
environments. The gate exercises zero keys, two keys and a symbolic set.

[`Picks.checkedDraw`](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtInputs.lean)
derives the scope and layout of a checked choice. For `maps` the key and
value expressions have no expected type and the second starts where the
first ended. [The slot proof](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtDrawSlots.lean)
follows each through its siblings, the recording wrappers and the rest
of the committed action. The control checks a map with integer values
at a Nat destination and rejects a named argument. Lexical restoration
uses the expression lane's proofs from `b2618d92` with the local
`BodyExpr.Preserves` definition.

[`rhsChildren`](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtFamily.lean)
uses the checker run to recover the RHS layout, scope and scan. A Nat
destination spends two fuel units before its value visit. Only the
value translation is needed from the child. `Destination.natLayout`
excludes the bit-vector set shortcut in `trAt`, including through
singleton tuples. `Destination.natReady` derives the typed visit. Scalar and
nested conversions use the recorded want slot when present. The first
unannotated predicate let is an existing expression root. At any suffix,
[`rhsLeafReady`](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtLeaves.lean)
uses the surviving type slot and receiver scope for uncoerced leaves.
The scanner excludes stopped leaves and supplies the digit check for
`BodyExpr.parsedMagnitude` (from induct-expr at `4f902717`). The control
checks `-1_2i8` and the checker-accepted but digitless `-__i8`.

[`rhsValue`](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtMeet.lean)
proves the recorded conversion at the surviving source slot. Every suffix
starts with an unset conversion marker. The recursive call installs the
marker at its own span and spends one fuel unit. When the target matches
the checker expectation, the checker trace supplies its layout. The
receiver controls cover Int to Nat and Set Int to Set Nat in both ordinary
and instance recordings, failing at three fuel and succeeding at four.

Outside `BodyExpr.ValuePath`, `OtherRhs` supplies only `RhsWork`. Plain
and marked leaves need no recursive translation.
[`Paths.plain` and `Paths.generic`](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtPaths.lean)
read the resolution at the path span and the type at the enclosing span.
`RhsSuffix.during` preserves the recorded payload through the remaining
statements and both queues. The scanner checks the selected table for
conflicts. The caller history excludes an instance shadow of an ordinary
write. Locals use the lexical frame, including the receiver fallback.
`StmtPath.noModelConst` excludes the model-constant atom branch.
Nullary constructors use the checker index, the retained declaration and
the registered bounds for singleton global keys. For a constant, only
`Paths.ConstantChild` remains. It supplies the value's destination
translation in its own unit with the constant on the stack.

The gate checks a converted local in both value and action blocks. It
needs three fuel and fails at two. A second local name at the same
address gives `siteConflict` under either owner. The gate also checks
a recursive constant stack, a singleton constructor at index one, and
a generic constructor at two fuel on the initial and cached instances.

[`Quantified.rhsBoolean`](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtQuantified.lean)
uses `BinderPath.quantified` and `BodyQuant.quantify` for both `all`
and `exists_`. The statement prefix preserves the empty recursion
stack. After charging any conversion, the scan supplies room for
the checked binder prefix and the remaining Boolean block. `checkedDomains`
selects the scanner entry at the exact prefix length. `BinderScan.domain`
uses that entry for the checked layout and domain, including Boolean
type domains. `quantNameBinding` and `tupleBinding` then install the
locals. `DirectDomain` eliminates the operand hypothesis for Boolean
type domains, unmarked literal set trees, unmarked local set paths
and unmarked singleton sets containing a local read.
`BinderPath.Path.along`
identifies the value visit after its checked prefix. `RhsSlots` protects
its nested recordings, which `BodyQuant.DomainIH.literalSet` uses for
the actual translation environment. The gate checks an integer set of
sets after a Boolean binder in ordinary and instance modes, and rejects
an integer element reusing the first binder's Boolean element span.

For a local set, `Quantified.domainLog` follows the checked binder
prefix and singleton run, then uses that binder's actual accumulator
for the suffix. `Quantified.localDomain` recovers the whole set layout
from the scanned type slot and reads the resolution at the path span.
The gate uses a third binder to shadow the set name after the read.
It covers both named and tuple binders in both recording modes and
rejects a body read of a different name at the domain's path span.

For `{x}`, `Quantified.singletonChildren` uses `BodyQuant.ElementCheck`
to identify the sole operand check. Whether inference checks it early
or the loop visits it directly, the read starts in the binder prefix
and ends at the exit of the set body. `BodyQuant.setAtTrace` then
translates the set. The gate checks a binder reading the previous
`x` before shadowing it and rejects conflicting local names at one
path span.

The statement path and preceding record fields preserve the caller's
recording mode. For an ordinary owner, `Slots.tablesAt` excludes
specialized pattern entries. `BinderPath.Loop.afterDomain` then
locates the exact write, so the binder no longer assumes pattern
history. The gate accepts matching writes at a shared pattern span.
Conflicting writes retain the last ordinary or the first specialized
type and the scanner reports `siteConflict` in both cases.
`StmtPath.binderSpace` tracks tuple alias targets under every function
prefix. `Quantified.prefixSpace` carries this through each translated
binder. A tuple consumes the current binder temporary, and `slotDepth`
distinguishes all deeper ones even if the next binder renames its scope.
The gate reads both a shadowed name and the second tuple's synthetic
slot after a source binding named `(tuple)`.

`Quantified.scopedBlock` spends one step on the expected Boolean type
and one on the empty statement list. With one typed Boolean binder and
a literal tail, both quantifiers succeed at six fuel and fail at five.
`Quantified.directTail` also translates a local Boolean path visible
after the last binder. Both cases require an empty conversion slot.
The two scope exits preserve the selected resolution history.
`Paths.localValue` uses that history for both spread bases and
quantifier tails. The final state, unit and key agree even when the
translator renames the binder scope. In both recording modes the gate
checks that the inner path span retains the local name and rejects a
second name at the same span with `siteConflict`.

`Quantified.statements` reduces a nonempty body to `Nested.Children`
using the final binder frame and the original scanner context.
`booleanValues` derives the result layout from the tail check. A tuple
binder followed by a named let and a tuple let evaluates both
projections at twelve fuel. The scanner and translator reject eleven.
The child obligations still include the lets' reads and translations,
their scope extensions, and the remaining domain and tail expressions.

The one-binder set fixture needs eight fuel.
The second fixture adds a binder whose domain reads the first and
needs nine. Both reject one less in the scanner and translator.
The checker also rejects the second binder alone and a non-Boolean
body. `fieldTerm` uses the same proof one scanner level deeper.
The two-binder override on a computed spread evaluates in ordinary
and instance contexts. Reusing its Boolean tail span for the base
match's integer scrutinee fails the check.

For a selected predicate whose first let projects the last named
binder of an unfiltered set comprehension, `checkedLocalProjection`
uses `BodyQuant.checkedProjectionInputs` for the checked run and
translated prefix. All domains here are literal set trees. The last
source write supplies the checker type. The last translation step
gives a local table hit even for `self`, and the scope relates it
to the checked layout. The gate evaluates singleton and shadowing
projections for `x`, `self` and `(tuple)` in both recording modes.

`checkedProjectionRead` uses the committed entry to recover the
projection visit, including the checker's scope exit and the rest
of the predicate. The expected-type scan has `996 - bs.length`
fuel. After spending one step, the value scan still covers the
conversion charge and two steps for a local read. The resolution
at the inner path span agrees with the final binder. With an empty
conversion slot at the outer expression span, `projectionTerm`
also proves the expected-type translation. The projection alone
succeeds at three fuel and fails at two. The gate also rejects a later projection recording a
different name at the same inner span.

`projectionInterior` recovers the projection occurrence and uses
the shared recording frame through every literal domain, the local
read and both enclosing recording steps. An unhinted visit preserves
any old destination. The gate checks an empty slot and a prior Nat
destination separately. Its replay uses distinct outer spans because
the two sets have different types. `projectionPlain` uses the shared
`BodyQuant.firstLetReads` to resume the walk across the remaining
pattern and statements. A later Nat conversion keeps its own slot
without marking the set or its projection in either recording mode.

`checkedProjectionUnion` derives both empty destinations and proves
translation of the whole initializer. The proof uses
`BodyQuant.setComprehension` and supplies `projectionAtPrefix` for every
terminal prefix reached by the binder loop. The checked local fixes
the result layout even if it shadows a binder of a different type.
The gate binds `x` over both Booleans, `y` over `{false}` and `x`
again over `{7, 8}`. Projecting `x` yields `{7, 8}` in both recording
modes. The scanner and translator accept this fixture at ten fuel
and exhaust at nine.

The projection can name any binder in the list. `namedLocal` follows
the checker through later domains and writes, allowing the type to
change on shadowing. `namedTranslated` recovers the corresponding
table hit once the unprocessed suffix no longer binds the name.
The gate reads the first Boolean through two later writes, then
changes the middle binder to shadow the first and checks that the
result changes from true to false.

`checkedProjectionSuffix` carries the named let into the predicate
suffix. `readyNameSuffix` identifies the result layout using the
initializer's surviving type write and advances the actual checker
run past the let pattern. The remaining statements have 997 fuel
and see the bound set. The gate binds the result to the projection
variable's own name, copies that set in a second let and checks
both successful and unsuccessful membership in both recording modes.

`checkedProjectionBlock` combines this let with the recursive translation
of its reached suffix to obtain a Boolean block at 999 fuel.
`checkedProjectionReturn` handles the empty statement suffix using
`BodyExpr.Cases` in the context after binding the set. The same membership
control runs with a direct read of the bound set and checks that the
absent second let has no type recording.

[`rhsMatch`](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtMatch.lean)
uses the checked prefix and optional action probe to establish valid
indices at the initializer. The scrutinee is checked without a hint,
so its surviving type write gives the exact dispatch type. The
`ValueArms.entered` proof from `54c42c15` supplies a checker window for
each source arm, including nested recordings. The gate evaluates both
branches when a later arm binds the scrutinee and supplies the type of
an earlier empty set. It checks ordinary and instance recordings.
Both the ordinary and conversion-marked paths use these child results.

`MatchRhs.replayClear` and `replayMember` recover the scanner's replay
check for every source arm before dispatch, including arms after a
wildcard. A passing plan requires agreement with recorded pattern
roles at the sites the scanner checks. This does not require stable
constructor tables across declarations. The control changes a later
binding to a constructor in the recording and checks for
`patternReplay` at that span in both recording modes.

`Guard.Observed.path` identifies the selected role at a replayed path.
A recorded binding gives a constructor miss. A recorded constructor
gives the same index and the translator's payload table at that index.
These implications use the recorded role as a premise. Connecting that
read to the original write still requires recording survival. The tests
check `leaf::A` with and without a global key, then add or remove the key
or change its index. Each changed decision fails replay at the path span.

`Guard.Observed.first` identifies the selected slot after an observation
when it was empty on entry. `retains` preserves every occupied key.
`selected` shows why the ordinary case also needs absence of a masking
specialized write. Repeating the check after adding the key leaves the
original role in the same mode. Switching modes selects the specialized
role, whichever check produced it.

`Guard.Observed.shortWrite` extracts the actual bare probe, role write
and checked pattern result. Given an initially empty slot, its survival
to replay and the checker mode, `shortBinding` recovers `Guard.Lookups`
for a short path that bound a name. The control fills an empty variant
with constructors A and B. Replay accepts the local named `local` and
rejects the old binding of `A`. For a constructor hit, `shortLookups`
also needs payload agreement at that index.

[`Guard.Observed.survives`](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtRoleFrame.lean)
applies the shared committed-interval frame to the selected role.
Both expression recording steps preserve the role table. A pattern
write can miss the watched address, repeat an existing observation,
or be masked by an existing specialized role. `bindingOfIntervals`
takes the prefix from recording start and the suffix from the original
binding, then derives vacancy and survival at that path.

Constructing those intervals for the entire schedule remains open.
`BodyRecordingVisit.Passive` currently admits every change preserving
`tyAt`, `wantAt` and `monoWant`. Clearing only `patternRoles` preserves
all three but loses the binding. The control checks a narrowed literal,
a Boolean and another binding between recording and replay, then clears
only the roles and verifies the failure span. The shared traversal needs
to distinguish neutral changes from explicit role writes.

`repeatedShort` extends the suffix interval through a second check of
the same path at the same recording key. `specificSurvives` tracks the
specialized key independently so an ordinary fallback cannot conceal
a change in which table is selected. The gate checks `None` as a binding
at Bool and a constructor at Option Bool in both orders. An intervening
Boolean and a disjoint binding leave the first observation visible,
and replay of the other role fails at that span.

`MatchRhs.replayBinding` specializes this argument to an arm of the
checked match. The checker's row prefix restores the incoming frame,
and the scan supplies replay for the source arm even if an earlier
wildcard stops translation. Only the two recording intervals are
needed to connect a short binding in that row to its guard lookup.

`pathOfIntervals` and `MatchRhs.replayPath` also handle constructor hits,
including qualified paths. The prefix ends at the actual probe result
so it includes any resolver work before the role write. The successful
lookup uses only the allocated scrutinee row. A short miss uses the
original state. The control replays both spellings of `Mode::Quiet`,
rejects a reversed tag order and checks the binding of a fresh name.

[`Guard.Observed.Children`](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtRoleChildren.lean)
projects replay onto the positional zip and the named sites in source
order. The named case covers explicit and synthesized shorthand paths.
Structs use their own fields without a constructor role. Tuple and
alternative replay descend at the same one-step fuel cost. The control
erases one child at a time while retaining the parent role, and checks
the rejected span in both recording modes.

`positionalVisit` identifies the state after the field checks and
before the parent's write. `writtenRole` uses that state and the
two intervals to recover the original index. `positionalOfIntervals`
requires agreement on the fields at this index and recursive cases at
the actual child prefixes. `Children.lookups` supplies the successful
checks and replay to those cases. `tupleLookups` uses the same argument
without a constructor lookup.

`namedChecks` projects a successful named-field loop to those same
child checks with both endpoints unchanged. `namedVisit` locates the
parent write after the loop. `namedOfIntervals` handles the variant
branch given the checker and translator struct misses, the selected
payload agreement and the same interval and child premises. The gate
removes both child roles and checks which one fails first when the
named fields reverse declaration order. A duplicate is rejected at
the second field.

`throughParent` composes the interval for later siblings with the
enclosing constructor write and the remaining suffix. `payloadBinding`
uses it for a short binder at a distinct span. The shared-span control
shows why the order matters. The child records first, so the child alone
replays and the enclosing constructor fails at the same span.

[`siblingWindows`](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtRoleSiblings.lean)
derives the two intervals for each short path from intervals outside
the whole list. It follows the actual child checks in order. Earlier
probes extend the prefix and later ones precede the suffix. Only path
spans must be distinct among these siblings. Wildcards write nothing.
`bindingChildren` discharges the recursive cases when each such path
misses the final constructor lookup. The control puts a binder between
two siblings and reuses its span for two wildcards. Reusing the first
binder's span at a different type instead fails replay.

`tupleBindings` uses the intervals outside the tuple directly.
`payloadChildren` also extends the parent's vacancy proof through its
children, and carries each child through the parent's final write.
`positionalBindings` and `namedBindings` therefore need intervals only
up to the resolver result and from the parent result onwards. They
retain the selected field agreement and require the parent span to
differ from the binding spans.

[`positionalPick` and `namedPick`](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtRoleProbe.lean)
supply the binder shapes and misses from a successful `patBinds` call
at a valid unit, given distinct probe spans. Named fields reuse
`MatchRhs.asPositional`. `singletonMiss` compares the original field path
with the path rebuilt from the identifier, both at the final state.
The control separates all three spans and checks that both probes bind
`local` and reject the nested constructor `None`.

[`selectedArmRoom`](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtRoleSites.lean)
follows the reached suffix to its committed source declaration. The
pattern budget there covers every source arm. `positionalDistinct`,
`tupleDistinct` and `namedDistinct` project this budget onto the probe
spans. The named case charges a shorthand field at its identifier.
The source walk also charges wildcards, even though they have no role
write. The shared-wildcard fixture exercises the local checker lemma.
The occurrence control separately verifies that selection rejects
parent and sibling span collisions for all three forms.

`MatchRhs.replayPositional`, `replayNamed` and `replayTuple` combine
this separation with the row's actual pattern check and the arm plan.
The constructor cases take a successful flat pick at the checked
fields. The tuple case takes the child shapes and final misses directly.
They recover the recording context from the checked row and use only
the intervals outside the sibling list. For both constructor forms,
`observedExports` also derives the lexical writes from the same sibling
windows. It exposes the checked scope before those writes so the caller
can reinstall them at the arm entry, even for a temporary scope.

`Guard.resolvedFields` derives payload agreement at the recorded
index from the allocated scrutinee declaration. `ArmIndices.scrutinee`
projects this declaration from the checked row. The proof allows
the constructor registry to grow. For a named pattern, a successful
constructor table read also rules out both struct branches via
`Guard.namedMisses`. The control appends another variant and registers
its constructor, then changes the original payload type and checks that
replay rejects the shorthand field.

The flat pick uses the translator's actual constructor and fields.
`positionalShape` uses the arity check and `namedShape` uses each
successful field probe. These give the syntax of the checker children
before their types are compared. `parentRead` can therefore recover the
parent's index first. `pickedFields` combines that replay with the
distinct tag names and the actual constructor selected by flat dispatch,
so both exports use exactly the fields consumed by the translator.

`MatchRhs.leafWrites` composes these results at an immediate flat arm.
It derives the positional or named visit from the check. Path arms
use `noBinding` with the replayed lookup, and wildcard arms export
the original scope. `LeafIntervals` states the remaining outside
observations only at actual checker results.

`leafBody` follows a reached flat constructor through its actual arm
pick and checked row. `FlatAt.member` recovers the corresponding table
entry and `FlatChildren.install` supplies the exported frame to the body
induction hypothesis. Both the existing flat proof and the replay proof
use this installation step. The latter still needs the outside intervals
and the recursive body translation.

[`BodyStmtRolePattern`](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtRolePattern.lean)
states `WalksPatternRoles`. The shared
`Passive` permits updates that replace the role table. Its use in
pattern, scope and resolver traversal prevents applying it directly.
`RolePassive` adds preservation of that table. For the statement policy
`rolePassive` proves this condition and `apartWrite` covers every
disjoint write. Given the traversal rule and the resolver hypothesis,
`apartVisits` carries the interval across checked later alternatives,
including entry and exit of their temporary scopes.

`BodyStmtRolePattern` uses the shared lexical traversal for the
constructor probe and checks the committed role update separately.
Tuple and positional children follow the zipped input. Alternatives
check their first branch in the current scope and their tail in fresh
scopes. An empty list uses the checker's default wildcard.
`structSources` identifies every checked struct row with a source
field, including shorthand. `namedRoles` covers the struct and variant
loops. `patternRoles` proves the traversal rule by induction on checker
depth. Each recursive call inherits only the writes charged to its
own subpattern.

`ReplayAt.alternative` and `Sibling.Route.replayed` descend from the
selected arm to a leaf. Each expansion spends a level in both the
occurrence walk and replay scan. Skipping a queue entry spends neither.
The gate checks nested flat dispatch at three and two fuel, then erases
the later binder's observation and checks its exact span in both modes.

`Sibling.Route.visitAt` retains a `Descent` through the actual checker
states. A later branch carries the earlier visits, temporary entry,
checked alternative, exit and remaining visits. `routeWrites` applies
leaf replay in that scope and reinstalls the writes at the original
arm entry using the checker's agreement on names. `RouteIntervals`
asks for outside intervals only along a checked descent to a leaf
with a successful pick. `leafBody` now covers these alternatives too.
Within one group, `separate` spends the selected occurrence and rules
out that role on both sides. Given the traversal and resolver premises,
`branchIntervals` then frames the earlier checks and later checks,
including entry and exit for a temporary scope. The selected check
itself only has to preserve the active sources and recording mode.
For nested groups `descentCharge` lifts the cost of a watched leaf
site to the original arm. `descentIntervals` composes both sides along
the actual checker path, passing the active state down to the leaf.
`positionalCharge` and `namedCharge` account for the constructor and
all fields read by a successful probe, including shorthand fields.
`bareInterval` handles a short name. A caught resolver error restores
the entry state, so only a successful lookup contributes writes.

`ArmIntervals.route` derives `RouteIntervals` from the outer arm.
`leafBody` takes an active focus with resolver walks and the intervals
before and after the entire pattern for each charged site. No caller
has to supply an interval inside a selected alternative.

`armSeparation` uses `armOrder.perm` and `Operand.focusByRole` to
exclude writes to the selected role from the scrutinee, the chosen
body and all other arms in checker order. This is a fact about the
source walk.

[`BodyStmtRoleArms`](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtRoleArms.lean)
uses that separation at actual checker visits. `ArmCalls.sibling` follows
entry, pattern, body and exit. `earlier` and `later` apply this step to
the checked prefix and suffix with their actual inferred expectations.
The expression premise is restricted to disjoint bodies of source arms.
The pattern walk follows from `patternRoles`. `AliasIntervals.resolve`
uses the actual checker depth and the shared declaration traversal to
preserve active sources. `namedRoleMiss` rules out a role change on a
scalar fallback, a direct type definition or an alias cache hit. Only
successful uncached alias visits that fill their key can change the
role table. The recursive type proof below handles these visits.

`Alias.Targets.chain` follows the checker loop through consecutive
bare aliases. `Alias.probe` proves that a successful bare probe has
no state effect. For a terminal target, `Alias.declared` identifies
the actual declaration state, and `Alias.Targets.visit` carries both
expression and pattern support into that state. Only its successful
`tyAt` interval needs a recursive type proof.

`Alias.Bounds.type` proves tuple and range cases and rules out a
successful function type. `Bounds.endpoint` opens the fresh constant
body and keeps the role observations when the checker restores the
caller and records a bound. The second endpoint starts in the first
endpoint's output state.

`Alias.path` follows the checker through substitutions, built-in type
arguments and both local and qualified lookups. `Alias.trait` uses the
selected local implementation. A qualified name enters the alias loop
directly. A local name first obtains its key. Both recurse on smaller
checker depth, retaining both source checks at the declaration home.
The control for `Result<any Witness, lib::B>` checks the two binding
observations at distinct units.

`Alias.genericAt` visits arguments before the instance cache check.
On a miss, `Alias.instanceAt` selects the struct, alias or variant row
from the checker tables. `SiteWalk.declaration` switches to its unit
and actual type substitution, then restores the caller. Named fields
and positional payloads use the recursive type proof. The gate primes
the instance with recording off. With recording on, the cached alias
leaves both pattern slots empty. A second alias for the same instance
records the argument alone. The expression checks inside alias
resolution come from the disjoint integer bounds.

`Alias.supportedIntrinsic` handles nested matches in those bounds by
induction on checker depth. `ArmCalls.whole` visits the scrutinee and
all arms in inference order. `unitPattern` permits coincident pattern
spans in another unit while tracking resolver calls back into the
watched unit. The gate checks that the second unit records the binding
and leaves the caller's slot empty. `Alias.supportedBounds` derives
the endpoint walks from table support and the depth limit. The
`Branches` definition enumerates every `ExprKind` without a default
case at recursive depth. `nonValueRoles` covers impossible value checks,
including `try_` in expression position and generic paths with no member.

[BodyStmtRoleCall](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtRoleCall.lean)
covers direct arguments, parameter checks and the action probes used by
`enabled` and `steps_to`. `callBranchRoles` checks the receiver and argument
depths for a method in probe position. The gate checks an ordinary function
and both probes on a hinted empty set. A target at a shared pattern span
preserves the first binding. A distinct span records the target type.
The gate also checks that `enabled` rejects an ordinary function.

[BodyStmtRoleMethod](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtRoleMethod.lean)
follows receiver-first dispatch. `methodBranchRoles` checks the three
argument depths. The starting node of `reachable` is a direct expression,
a parameter goes through `callArgsAt`, and an impl fallback first enters
`selfCallAt`. The gate checks a sequence push, an implicit self call and
a reachability query, including source order, distinct recording sites,
named argument rejection and the method reference.

[BodyStmtRoleImpl](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtRoleImpl.lean)
covers the registration steps shared by calls and methods. `Bounds.matchHead`
checks concrete patterns in the impl's unit and recurses on paired
arguments. `Bounds.stamp` registers the parameter and result types under
the matched substitution and queues the body. `Bounds.ensure` and
`Bounds.pureMethod` recover both kinds of support from the selected impl.
The gate checks a mismatch that still records a bound, a successful
signature with a nested substitution, scope restoration, and cache hits
that neither record patterns nor queue a second body.

[BodyStmtRoleStruct](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtRoleStruct.lean)
proves `Alias.structSteps` for both field loops. Shorthand uses
`Bounds.readPath` directly. Explicit values use the declared field type,
and a spread follows the fields with the struct owner as its hint.
`Bounds.instantiate` supplies the type argument and declaration checks
for generic structs and member paths under the two source supports.
`structBranchRoles` checks the remaining child premises for a literal
without type arguments. The gate shares a pattern slot between a field
and the base to expose their order, separates the slots to verify both
writes, and checks rejection of a constructor spread before a bad field.

`Alias.reference` covers local and atom resolution and uses the existing
alias intervals for constructor probes. `Alias.constantType` uses the
constant's declaration unit on a miss. The gate distinguishes a cold
imported range from a primed type with no recorded patterns and checks
rejection of a cycle on a miss.

`Alias.genericMember` separates instantiation from nullary member
lookup. For alias bounds the existing argument and payload walks now
supply the instantiation interval from both source supports. The gate
checks an imported variant with range matches in both units, the
constructor recorded on the path and rejection of a payload constructor
or missing member.

`Alias.binderSteps` follows the binder loop with both accumulators
and the enclosing sequence flag. The domain check precedes the
binder type note and local name writes, including tuple components.
`Alias.quantSteps` then checks the scoped block with a Boolean hint
except in sums. `quantBranchRoles` checks both domain depths and the
predicate depth. The gate checks a typed Boolean binder followed by
a set domain that matches on that binder, then another match in the
predicate. Only the two matches install roles.

`Alias.comprehensionSteps` reuses those binder checks for sets and
sequences. The optional Boolean guard runs before the projection.
`comprehensionRoles` checks the domain depth and the element hint for
each container. The gate gives the guard and projection a shared
pattern site so their first write reveals the order. An empty projected
set needs the hint, and a sequence domain works only on the sequence
route. A read after scope exit checks that the binder did not escape.

`Alias.mapSteps` distinguishes the single path key from the tuple route.
The former receives the hinted domain type without a key expression
check. The latter checks the key under the original binders, closes that
scope and binds the projections for the value. `mapBranchRoles` and
`tupleMapBranchRoles` check the child depths and hints. The gate checks
the differing key stamps, a later domain reading an earlier binder,
the projected value's pattern type and scope exit.

`Alias.guardedSteps` uses the selected index to recover the source
pattern even when a later arm seeds inference. It follows each guard
and body inside the pattern scope, then uses the checker's coverage
test on unguarded rows. `guardedBranchRoles` checks the Boolean guard
hint. A shared pattern slot in the first guard and second body records
Bool with a result hint and Int without one. The gate also rejects
guard-only coverage, a read after scope exit and an action-context guard.

`Alias.Branches.intrinsic` uses the same induction for the initializer's
scrutinee and arm bodies. It asks for the scrutinee without a hint and
the arm bodies for every hint. The control
`nestedBranchRoles` places a match in both positions. Literal leaves
leave no expression obligations. `Alias.supportedCalls` combines the
pattern separation for those visits with the expression separation
that `Want.separated` derives from the selected initializer.

Tuples follow the checker's zipped expectations and ranges visit both
integer endpoints. `BodyExpr.componentRun` and `BodyExpr.indexRun`
supply the actual receiver and key visits. `indexedBranchRoles` checks
that a range paired with an indexed read using a projected literal key
needs no additional child premise, including for the collection path.

`SiteWalk.unary` covers the fixed-width literal probe and ordinary
operand evaluation. `BodyExpr.fieldRun` identifies the receiver visit.
Stored fields stop there. For derived fields, `SiteWalk.note` preserves
the pattern table through the function resolution write.
`unaryFieldRoles` checks signed `-128i8` and a negated receiver field.

`Want.siblingSteps` and `Want.mapSteps` carry both conversion and pattern
observations through the same checker schedules. Sets and sequences
visit a selected seed before the loop and reuse it at its index. Map
rows visit the key before the value. `collectionBranchRoles` covers a
map with nested sequence and set values. A checker-only control makes
two patterns share a slot so the first type reveals the visit order.
The later seed records Bool with no hint. A declared element type puts
the Int pattern first, as does the map key. This collision is outside
the selected inputs.

`Want.membershipSteps` follows the literal probe and the two context
orders. `Want.pairSteps` handles both sibling orders for equality,
inequality and `<=`. The right operand can stop after its intrinsic
stamp, as can a literal probe on the left of membership.
`stampInterval` uses the actual successful suffix for those writes.
`probeBranchRoles` checks the distinct depths and the literal hint.

`Want.binaryOrder` selects the same checker schedule for conversion and
pattern recording. `Want.pairedRun` recovers the output state after
one arithmetic pair. `Want.chainSteps` follows `ChainLeaf` visits
along a flattened left spine and the final right operand. Implication
checks both operands directly. `chainBranchRoles` distinguishes a single
addition from a repeated one by the head call's checker depth. The gate
checks three match operands for each logical and arithmetic operator.

`Want.typedSteps` covers subtraction, union, intersection and
concatenation using the checked `TypedOp.Spine`. `TypedLeaf` tracks
the extra inference step for the first pair without a collection hint.
Later operands use the accumulator depth in either mode.
`typedBranchRoles` checks those depths on a union with three calls.
The gate checks all four operators with three match operands, with
and without a hint.

`Alias.valueBlock` follows scope entry, each let and the tail through
scope exit. `Alias.letNames` proves that irrefutable binding preserves
the watched pattern slot. `Alias.supportedBranches` uses `Bounds.type`
at smaller depth for annotations in both the caller and declarations.
Type arguments retain the caller's mode. An alias target switches to
its declaration unit with recording owner cleared. The gate checks
both routes on the same range in specialized and synthetic callers.
`blockBranchRoles` checks the child depths and the
tail hint. The gate observes two match bindings across a tuple let and
an annotated let, checks that the let names have no match entries and
checks that the tuple name leaves scope.

For a complete conditional, `Alias.conditionalSteps` follows the
checker's flattened rows, including any branch checked early to infer
a type. `BlockInputs` supplies the same let and tail checks for each
then block as for a standalone value block. `ifBranchRoles` checks that
an empty block around the final else costs no extra step.
`Alias.closeIf` preserves the pattern slot through all nested type
stamps. The gate uses a common pattern span to distinguish an early
branch or final else from a direct visit to the first condition.

For a range alias `A` with lower bound `match true { x => 0 }` and
upper bound `1`, the checker can resolve `A::K` to no constructor and
still record `x`. The enclosing expression span says nothing about that
binding. `MatchSteps.calls` asks for support in the final
tables at the watched pattern span. `finalTables` transfers support from
the end of declarations to the final state. `Log.available` tracks each
spec in the file or in the installed table. A fresh registration preserves
that set, and a duplicate key fails before the update. `Sites.Ready.final`
locates generic and builtin impls after both queue drains.
`pathLocated` follows the selected visit through earlier statements.
`backedAtRhs` carries support into the initializer after its annotation
and any negative action probe. This removes the `MatchSteps.backed`
premise. `scopedRole` preserves support even across the
selected pattern, whose own writes are allowed. `Backed.named` uses
the shared slot traversal for subsequent lookups. The negative control
reproduces the write, and `excludesAliasCollision` proves that a binding
at the watched span in the same unit violates the alias premise.

`Observed.neighbors` uses the pattern key in the same visit-order
argument used for resolutions. Each other block has a different key,
and every other ordinary block at the selected unit has a disjoint
pattern walk. Generated siblings can reuse syntax under their own key.
`aroundJobs` cuts the shared recording schedule at the selected visit
and handles queue pops and the final effects update. It still needs
the intervals for setup, model lowering and the other jobs.
`Log.VisitRoute` preserves the owner input, mark, block run and scope
restoration. `aroundBlock` uses that route for the selected job and
both lists of neighbors. The job wrappers are discharged, leaving the
neighboring block runs under the shared declaration support premise.
`ownerAtVisit` checks the receiver at full checker depth, including
uncached alias targets. `expressionFocus` keeps the unrelated expression
slot inactive by choosing a different unit and a specialized owner.
Declarations reset the owner at home. The pattern address stays fixed.
`annotationInterval` and `expressionInterval` therefore need only the
actual pattern-site support and the checked call. The extra three steps in `Bounds.type` count
the enclosing calls in the proof. The checker and scanner limits are
unchanged.

`neighborFunction` uses disjoint body sites for a neighboring ordinary
function. `LocalChecks.function` handles both an ordinary value block
and a propagating Result block. In the latter, the checker visits the
operand of `?` at full depth and binds the success value directly.
The control checks a match in that operand with and without propagation.

`LocalChecks.actionBlock` splits the occurrence scan into the statement
list and the terminal step. `actionLine` retains the guard pattern visit
for `require let`, visits only the argument for `one_of`, and keeps the
probe effects on both the action and value paths. With the same `None`
pattern on an Option argument, the guard records a constructor and an
ordinary let binds a local name. `LocalChecks.actionTail` derives the
terminal step by induction on checker depth, including choice bodies,
conditionals and every scoped match arm.

`aroundNeighbors` derives both intervals outside the selected block from
final table support and the setup and lowering intervals. `localLive`
requires disjoint source sites only for ordinary writes or writes under
the selected key in the watched unit. `markedOwner` recovers the other
key from the committed job for queued instances and synthetic copies.
Their syntax can repeat. Inside a declaration the checker resets the
owner, so the proof uses support at the declaration's home again.
The control checks both sides of a constant conditional, then repeats
their syntax under other owners with occupied and empty ordinary slots.

Inside the selected block, `LocalChecks.remaining` follows the checked
suffix after the let, given a disjoint pattern scan. `beforeMatch` checks
the annotation and derives that a match cannot dispatch as an action.
`installed` carries the observation through the actual binding writes.
`matchLetRoom` spends the single pattern occurrence on the initializer.
`MatchCut.binding` uses the remaining zero budgets for the annotation
and suffix. `MatchCut.before` extends the split through each earlier
checked statement. The control overlaps each neighboring pattern in
turn and keeps a same-span expression throughout.

`ArmCalls.around` cuts the schedule at the selected pattern. The
scrutinee and earlier rows precede entry. The body, exit, later rows
and exhaustiveness check follow the pattern. `ArmIntervals.ofSchedule`
connects these two pieces to the intervals outside the match.
`selectedSlotRoom` recovers the occurrence budget of the whole
initializer. The slot and schedule use the enclosing match span.
`rowFacts`, `replayTuple` and `leafBody` take the plan span separately
so `Inputs` can use the scrutinee span even when the two spans differ.

`replayFlatHeads` installs the selected payload in every reached
constructor branch. It uses `checkedRow` with the schedule's own end
state. The only declaration comparison beyond that point is the row
for the scrutinee type. `FlatChildren` receives the body's checked
indices without any equality of constructor tables across declarations.
`MatchIntervals` collects the traversal and outside intervals
for each source arm. The checker's two recording wrappers
are covered by the committed expression trace.

`Inputs.replay` applies the recursive hypotheses to the scrutinee
and checked arm schedule. Both dispatch paths get their scoped body
translations. `MatchIntervals.row` projects the same recording
intervals for flat and ordered arms. `replayOrderedHeads` uses the
actual scan at each reached leaf. It gives the recursive body its
checked indices without requiring constructor registry agreement.
At a reached let, `rhsRaw` now uses `Inputs.translateLet` for the
match initializer. Both conversion branches of `rhsValue` pass the
same committed visit and fuel bound. Matches nested in struct fields
still use the registry proof through the general `rhsMatch` entry point.

For a value or action let, `Inputs.replayLet` derives the slot, depth,
scope, checked arm visits and type row agreement. It
uses the actual annotation and, for actions, the negative dispatch
probe. `scheduleSize` keeps the scrutinee's allocated index in bounds.
The declaration comparison uses the checked suffix of this callable.
The recursive inputs and `MatchIntervals` remain hypotheses.

`Inputs.translateLet` applies dispatch and gives the translation
equation for the initializer in both statement modes. It derives the
checked scrutinee type, layout and arm plan from the selected scan.
The result read follows from slot survival and the supplied layout.
The conversion marker, caller frame, fuel bound and recursive translations
remain inputs. The selected job supplies the outer recording intervals.

`Want.activeAt` recovers the active recording state immediately after
the annotation and action probe, before checking the initializer.
`Inputs.translateLet` uses this state for the scrutinee and every arm.
[BodyStmtRoleSource](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtRoleSource.lean)
charges a pattern site to the source function of the committed visit.
`matchAssignmentApart` uses that charge to separate a constant value
from the arm, including values supplied by a model or an import.

For each charged pattern site, `MatchSteps.calls` requires support in the
final tables and two recording intervals, one from recording start to
match entry and one from match exit to the final state. `backedAtRhs`
derives entry support. `backedAfterRhs` recovers support at the actual
initializer output from its retained indexes and declaration origins.

`MatchCut.intervals` splits the committed block at the initializer.
`MatchCut.along` follows the reached path back to the selected root.
`matchIntervals` combines these results to derive `MatchSteps.calls`
from `PhaseInputs`. The request carries a `MatchJob` recovered at the
root of that path. It ties the initializer cut to the recorded block,
visit index, unit and key in the same checker run. A source charge
alone would include unvisited fairness functions. The gate checks an
init match-let alongside a named fairness function whose closure has
its own match. Only referencing the function in the model's fairness
setting records that second binding. The selected arm's entry slot is
empty and its read at initializer exit survives to the final state.

`LocalChecks.behavior` follows both model action settings. A generic
reference can check range bounds in its arguments and during method
registration. The proof uses three levels above `checkDepth` in the
induction bound to cover both full-depth checker calls. Checker fuel is
unchanged. `SiteWalk.actionsOf` covers the plain paths in action lists.
The gate compares an ordinary initializer with a cold generic reference
whose range argument records a binding.

For formula closures, `LocalChecks.liftFn` and `LocalChecks.liftAction`
follow the parameter checks and the fresh body. The action uses
`actionBranch` at full checker depth. The gate exercises both bare
and block-wrapped matches, checks the outer scope after each call,
and requires failure without the captured local.

`SiteWalk.inUnit` frames both unit switches around a supported visit.
`LocalChecks.names` reuses the action binder walk for formula domains.
The gate checks a domain that matches on an earlier typed binder in
two different units and rejects the reversed order.

Pattern support for signatures leaves formula bodies unconstrained.
`Model.Registry` keeps their support separately. `Model.Walk.bind`
uses the suffix to recover duplicate-free callable order at the
intermediate state, then applies `BodyRecords.FormulaLog.progress`.
`Model.fairness` follows imported paths and calls, lists, quantified
domains and both primitives under that registry. The gate checks both
closure writes with `changes` first, and rejects a nonempty argument
list on a named fairness call. `Model.lowering` composes these visits
with the other model settings and temporal formulas.

`Model.registryAtModel` supplies the initial registry for the charged
visit. An imported body has a different home. For a distinct local
function, the paid pattern rules out another occurrence. Queued
methods cannot occur in the direct headers. For the direct function
itself, charging its tail expression distinguishes a checked block
from a formula body even when the pattern has no resolution site.

`Model.readyAtModel` observes the unit just beyond the file array to
recover the mode after direct visits and the first queue drain. No
assignment or checked body can have that home. `Model.modelInterval`
uses the registry, that mode and the duplicate-free exit order from
the selected run. `Model.lowering` supplies the walk for
`Check.lowerModel false`. The adapter `Model.phaseInputsOfSetup` uses
the source charge for declaration setup and the committed job for the
model interval.

`Model.temporal` covers the recursive formula cases under
`TemporalCall`. Registered references switch units. Quantifiers use
`Walk.scope` to restore locals while keeping both operand intervals.
The gate checks two predicate closures under universal and existential
quantification and verifies the caller's scope depth.

`Model.temporalCall` discharges `TemporalCall`. Arithmetic on formula
fuel follows the checker. Probability operators descend directly to
the single positional predicate inside `eventually`. An empty call
can instead enter a registered formula at its own unit. The gate
checks all three probability operators, the selected match write,
same-name registered formulas, invalid arguments, and bounded calls.
`Model.temporalAt` now requires only the final declaration support.

`Model.properties` follows inline properties and registered formula
references in order. `Model.fairnessList` checks the fairness entries
in the selected settings. Both restore the caller's temporary body.
The control checks the order and units of an imported fairness
property and an inline probability assertion, plus the diagnostic
when that assertion appears inside `always`.

`Model.findSpec` recovers support from the active specification table.
`Model.specSettings` carries that support through successful settings
collection. `Model.countedFairness` follows the loop used by refinements.
The control checks two numbered fairness obligations in the spec unit
and rejects a duplicate fairness setting.

`Model.refinement` checks behavior and counted fairness in the spec
unit and qualifies the refinement map in the caller's unit. The
registration write preserves the watched slot. `Model.suffix` composes
properties, model or spec fairness, refinements and the final expectation.
The control uses distinct unit prefixes and both recording modes. Its
property expectation fails when the refinement is removed.

`Model.entries` and `Model.selectSpec` recover supported settings and
the unchanged state from the successful checker prefix. Refinements use
the same spec lookup and collection results. `Model.behaviorChoice`
covers imported and local behavior and stateless allocation. The gate
checks the selected action keys and fairness slots, all three conflicting
settings and the synthetic state for assumptions alone.

`Model.lowering` follows the checks between behavior selection and
the model suffix, including the action settings and five predicate
lists. The control reaches an
inline probability predicate after the setting checks, preserves a
prior binding and rejects a one-state step constraint.

`BodyCharge.file` separates signature and field types from the
selected pattern even when they belong to the same declaration.
`BodyCharge.initial` recovers pattern support at the source state,
including givens in importing files and inherited model settings.
The gate moves only a range-bound pattern onto a match-let site,
once in an alias and once in a parameter type.

`Registration.schedule` cuts the committed run at all eight declaration
passes. `Registration.Runs.tables` propagates source support through
the header tables and transfers it across constant definition. Five
passes preserve the full pattern table. `Runs.constantInterval` follows
the two committed constant loops, using the declaration unit for the
type and the assignment unit for the value. A control checks both
units with matches in the type bound and the supplied value.
The gate checks a constant match that
binds during setup, leaving the selected site empty until init runs.
Moving only the constant binder to the init site fails selection.

Before type definitions, `Runs.beforeTypes` uses the installed names,
generic types and constant rows. Specs are still absent. The definition
walk covers struct fields, positional and named constructor arguments,
empty constructors and aliases. The gate observes four bound patterns
in the definition pass and none during name reservation.

`Registration.callables` uses the installed impl metadata and the
ordinary headers returned by `fnItems`. Receiver, parameter and result
checks may evaluate bounds. Formula registration stores the body for
later. The control records both signature patterns and neither body
pattern. `Registration.setup` composes the eight passes, and
`Registration.phases` derives the outer intervals for `Inputs.translateLet`
and the gate's `matchLetReads` from selection at the committed job.

`Intrinsic.walk` uses the actual expression trace to open the body
two checker steps below the call. `Ready.stamp` and `Ready.expected`
preserve source support through the final type and conversion writes.
`baseBody` handles literals, holes and successful receiver reads
without a recursive premise. The same-span control applies this to
an integer checked against Nat and to a receiver read.

`ArmIntervals.descend` retains every charged role through expansion,
including sites nested in a payload. `orderedRoute` pairs the reached
head with its successful scan and uses `scannedLookup` to discharge
lookup for the entire pattern. The route gives each path a spare
checker step for bare resolution. The checked suffix carries the type
rows for nested fields back from the end of the arm. Flat dispatch
uses `retainedAtLeaf` for its single scrutinee declaration.

`ArmIntervals.tupleChildren` uses the successful tuple length check to
recover the full order of child visits. For each charged site inside a
child, `childIntervals` frames the earlier checks in its prefix and the
later checks in its suffix. It preserves each intermediate checker
state, including any bindings introduced by earlier children.
`patternRoles` proves the pattern walk. The resolver uses the
supported alias visits described above.

`scannedTuple` applies that result at the selected tuple in an
ordered alternative. The scanner's replay and occurrence bounds and the
checker's recording flag, unit and owner are recovered for each child.
Recursive lookup at that checked child remains the induction step.

For positional constructors `ArmIntervals.payloadCases` includes the
resolver in the prefix of each child and the constructor role write in
its suffix. It also frames all child visits before the parent write.
`scannedPositional` uses the scrutinee declaration to identify
the payload types, with child checks starting after resolution.

`scannedNamed` uses a successful ordered scan to rule out the
struct branch. The successful field loop identifies the exact source
order, including shorthand. At minimum occurrence depth only shorthand
fits. Its direct charge equals a one-step path visit, and replay of that
path agrees at both depths. This lets named constructors reuse the
positional interval argument without a spare-depth assumption.

`scannedLookup` proves the recursive child step by induction on checker
depth. Each child gets its actual start state, a successful scan at the
remaining field budget and the type rows retained after its check.
The parent role first identifies the field list used by the scanner.
This avoids assuming a successful child scan at an unrelated type or
requiring the constructor registry to be unchanged across declarations.

`Window.push` recovers the original binding state, including the role
write, from a singleton miss and the checked probe. `Window.fieldStep`
installs this local at the payload index or skips a wildcard. It needs
the child's intervals and replay without any agreement on the tables
between declarations.

`Window.positionalWrites` and `Window.namedWrites` follow the same
checked list through these steps. Each probe keeps its declaration
index until the lexical write. The control checks two writes around
a wildcard, reverses their indices with named fields, and rejects an
absent field even when its pattern is a wildcard.

The positional and named field proofs keep the actual checker runs
and their successive role observations. The lexical `FieldWrites`
derivation uses the final role table at both ends, so its end state
is the checked state and its start has the original locals.

`MatchRhs.dispatch` derives the arm plan from the shared constructor
table, payload layout and flat-name check. `orderedArms` follows the
scanner through alternatives and stops at unconditional patterns.
For the Boolean fixtures, the wildcard needs four fuel, a false test
followed by that wildcard in an alternative needs six, and wrapping
that alternative again needs seven. The scanner and translator both
reject each fixture one unit below its minimum.
For selected match lets, `MatchRhs.subjectLeaf` supplies the scrutinee
term to `Inputs.replayLet` for scanner-approved leaves. `rhsAddress`
keeps the first checked operand's committed address. The expression
family's `SavedAddress.conversion` rules out crossed type and destination
reads. A marker for the parent leaves a child's conversion active.
The receiver control replays an existing conversion in both recording
modes and distinguishes one fuel at the same site from two at a
different site. This replay tests lookup behavior in isolation.

For a local-path scrutinee, `subjectSuffix` follows the inferred arm
order through scope entry, pattern, value, exit and exhaustiveness.
`subjectLocal` uses the path's inner resolution and the expression's
outer type and conversion. The control binds `item` outside the match.
The second arm shadows it and supplies the type of the first arm's
empty set. A second control matches `pick = true` with outer `item = false`.
The arm must return `{true}` in both recording modes.

Plain paths with no recorded constant and generic members are also
in `SubjectLeaf`. `subjectPath` splits the name step from the outer
conversion charge. `plainTerm` uses the committed constructor index and
the retained declaration, and `genericTerm` uses the instance returned
by the checker. Neither relies on an unchanged global constructor table.
An arm that returns its binding distinguishes `Quiet` at index one from
`Maybe<Int>::Absent` at index zero, including on instance reuse. A
constant returns true with an empty stack and fails on the active stack.

`Paths.constantVisit` uses the actual scanner visit and the paid
definition translation. `destinationMore` lifts the latter when a
matching conversion marker leaves extra fuel. At selected lets, `subjectTerm`
discharges the constant path under the exact inherited or installed
marker. For both direct let paths and match subjects, `definitionChild`
uses the committed block to recover the scheduled assignment and its
surviving source type. `definitionDest` handles scalar and nested Nat
checks. `DirectDefinition.source` recovers the Boolean layout from the
assignment check. `DirectDefinition.term` handles ordinary scalar reads
with or without a conversion marker.

`ScalarDefinition.term` handles checked chains of unary operators
over Boolean, integer and suffixed bit-vector literals.
`DefinitionSites.single` carries each checked operand's recording
through a unary operator or tuple projection.
For logical negation, `invertValue` uses the surviving operand type to
exclude bitwise negation under the scanner premise. The operand can
be any covered constant expression. The gate negates membership at
the computed upper bound of a range and checks that changing the
boundary reverses both Boolean results.
The match controls return false for `!true` at eight fuel and true
for `!!true` at ten. Both the scanner and translator exhaust at
one less in each case.

The gate reads 300 from unit one with a signed byte recorded
at the same span in unit zero. The checked Int and Nat fixtures need
six fuel each. A synthetic Nat conversion slot raises both minima to
seven. The checker normally narrows a nonnegative Nat literal in place.
`ImmediateDefinition.term` uses the assignment's expected-type visit
for a signed or unsigned bit-vector literal at the recorded layout.
The signed byte fixtures for 127 and −128 need five fuel each.
An ordinary negative integer and a suffixed `255u8` still visit the
value expression. Both controls need six fuel. The `-0` control needs
six fuel bare and seven with a synthetic Nat conversion at the sign.
For `-5i8`, the checker records the operand separately.
`minusSuffixTerm` uses its surviving type slot and digit check both
in assignments and in ordinary let initializers. In the constant match
control the translator folds the sign at six fuel. The scanner needs
seven to visit the digits, where it rejects `__i8`.

For a computed operand, `minusOperandRun` identifies the child's
exit state. `computedMinus` uses the same numeric layout at the sign
and the operand for both constant assignments and let initializers.
The Int controls return 128 for `-(-128)` at eight fuel and −128 for
`-(-(-128))` at ten. For `-(-5i8)` the translator returns the signed
byte 5 at eight fuel. The scanner needs nine and still rejects `__i8`
at the inner digit span. These checks concern translation and the
listed evaluations. They make no claim about overflow equivalence.

`ProductDefinition.minus` keeps those literal paths and uses
`computedValue` for a recursive operand. The match controls evaluate
`-(3 * 4)` and `-(3i8 * 4)` to −12 at the integer and signed byte
layouts respectively.

For a constant block, `valuesBlockRun` recovers scope entry, the
checked value sequence and scope exit. The block result has the
tail's type even when the checker drops metadata. The translator
visits the tail as a value. The controls put the two
negated products in blocks at thirteen fuel and check the tail `127`
with a signed byte hint at eight fuel.

The standalone block and a then-block share `DefinitionSites.scopedInput`.
It transfers a `PartFrame` through entry, earlier bindings, the selected
annotation, the binding pattern, later statements and scope exit.
`DefinitionSites.namedInput` recovers the checker run and the recording
facts for a `BodyExpr.NameVisit` by constructing the corresponding
`InputAt` trace. It covers both initializer and tail positions, even
when the tail has no hint. The gate checks that in
`{ let x = 1 + 2 + 3; let y = false; x }` the first sum prefix has no
type or destination, the operands and tail retain their integer types,
the second binding retains its Boolean type and the result is six.
The control uses separate path and expression spans for the local
tail read. `ConstantExit.assignment` carries the ordinary assignment
through the remaining declarations and jobs, ruling out a specialized
entry at the same address. `ConstantExit.block` removes the scope
exit and expression wrappers. `inferredLocalRead` uses the expression
lane's `NameVisit.exitInterval` for the remaining statements and
recovers the local resolution and layout given a visible checker
binding.
`LocalBindings.extend` tracks only names installed by the checked
prefix. It preserves distinct names and replaces both the source
type and the target environment entry on shadowing.
`inferredLocalTerm` translates a reached read using this agreement,
including any recorded conversion. The two controls read the first
integer across a Boolean binding of a different name, then read the
Boolean when it shadows the integer.

The same sequence induction now handles closed products and reads.
At statement `fb37ebc46` and expression `fd2011adf`, `NameVisit`
in `BodyExprReach` supplies the checker and translation position.
`NameVisit.locals` in `BodyExprShort` preserves absence of unbound locals
and `BodyExprScope` addresses callable scope. Neither supplies a
typed variable in the constant environment. Whole-bodies `a875f065c`
has no equivalent name sequence translation.

`PrefixInput` identifies the names preceding the current operand.
`inferredSequence` consumes the actual RHS and pattern run before
extending `LocalBindings`. Both standalone blocks and branch blocks
use `checkedLoop`, whose `NameTerms` callback supplies translation at
that visit's fuel and result layout. `closedNames` uses the existing
product proof. `scopedNames` additionally uses the active assignment's
unit and exit for a local path. The control checks
`let x = (1 + 2) + 3` followed by `let y = x` and a read of `y` and rejects `let y = y` in
the same position. `ScopedDefinition.term` now consumes this callback for standalone
blocks. `definitionChild` obtains the unit and `ConstantExit` from
the committed assignment. A scoped block no longer requires a
`DefinitionWork` terminal translation. Conditional arms obtain their
unit and exit from the scheduled visit. Since `ScopedDefinition.closed`
also accepts a closed product, `definitionChild` needs a single case
split for these assignments. `DefinitionWork` has one exclusion for
both, and `ScopedDefinition.atExpected` dispatches closed forms to
`ProductDefinition.term`.

`DefinitionSites.branch` transfers the frame for an expression tested
or returned by a conditional.

For unannotated names, `inferredScan` splits the block scan at the
checked binding. The initializer gets two fewer units and the suffix
gets one fewer. `inferredTerm` recovers the initializer layout from
the type slot using `SiblingSite.read`. `inferredSequence` composes
these translations with `valueName`, extending the environment only
after translating the initializer. It takes child facts indexed by
the actual `NameVisit`. `inferredBlockValue` discharges those facts
using `DefinitionSites.namedInput` and the recursive hypotheses for
each initializer and the tail. `ProductDefinition.block` now includes
any number of simple unannotated bindings whose children are supported.
The gate instantiates it with the sum and Boolean initializers above
and an independent integer tail of eleven. Both examples need fifteen
fuel and fail one step below that boundary.

[BodyStmtDefinitionIf](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtDefinitionIf.lean)
derives those frames from `Conditional.Schedule`. After each prefix,
the visited parts and the remaining calls form a permutation of the
source tests, blocks and final expression. An inference visit removes
the chosen block or alternative from the remaining calls. Every test
still runs. `Recording.scheduled` uses the original source counts to
protect each visit through its neighbors and the closing writes.
`Recording.children` supplies both the recording and the checked
layout for each test, then-block and final expression. A
`CheckedBlock` retains the actual sequence run and the recordings at
each `NameVisit`. `Recording.joined` matches the expression lane's
`IfChain.shared` against the actual checker cursor by `Chain.unique`.
The same `Schedule.layouts` proof supplies the joined layout for every
row, including an early seed at its original index.
`Recording.hintedLayout` rules out a bit-vector result in a probe
with an integer hint. The gate evaluates both outcomes with distinct
branches. For chained rows, `AssignmentWrite` now tracks the slot by
span. A join has no independent expression check at each nested
span. `Recording.stamped` captures the post-join table after all
scheduled visits, using the source budget to separate the root from
each nested stamp. `Recording.stampRead` applies `closeWrites` in the
ordinary assignment and recovers the final read and conversion layout.
The gate rejects stamps colliding with the root, an operand or the
peeled wrapper.

`ProductDefinition.branch` composes the three source operands. When
the alternative is another conditional, it prepends a row to the
existing `BodyExpr.IfChain`. The shared row proof uses the recorded
type at each nested span. The checker depth stays
fixed while translation spends fuel on each expected-type wrapper,
conversion and block. `Paths.conditionalValue` handles any number of
rows and a supported final alternative. `ProductDefinition.branchNames`
accepts simple unannotated bindings in any then-block. The initializer
and tail proofs use `checkedNames` just as in a standalone block.
`checkedThen` also accounts for the expected-type wrapper. This
covers children in the product grammar. The scoped case below also
admits local path reads. Annotated bindings remain separate.

The shared provider is now `BodyExpr.IfRows.translate` from
`BodyExprIfRows`, byte-identical at expression `97073a854` and
`aba407d7e`. The `BodyRecordPatternScope` role-write fix is unchanged.
`Paths.assignmentArms` supplies the assignment scan, `Joined` evidence,
peeled absence and child translations. It restricts these facts to the
next row and delegates the terminal to `lastAlternative`. The provider
alone recurses over the remaining rows, charges each conversion and
updates the marker. The outer value still uses `checkedRow` for
its caller's value request.

At expression `3fb5674b7`, `IfChain.translate` required a callable owner
and a vacant destination. The assignment has `within = none` and
`Joined.stamp` gives a layout for any recorded destination. The
shared theorem accepts both contexts. Whole-bodies `a875f065c`
provides the child scans in `BodyValueBranch`, without translation.
The previous statement induction at `2cc0f87a4` has been removed.
No new row schedule, fuel induction or callable proof is needed.

`Peeled.cost` counts the omitted wrapper separately from the visited
parts and the join stamps, including through nested rows. The selected
occurrence budget leaves no other write at that span. `peeledAbsent`
therefore recovers both empty slots. `Paths.lastAlternative` uses the
absence of a conversion to restore the translator's block wrapper.
With two empty blocks the control requires the inner block and its
tail to be recorded, the outer slots to stay empty, and the match to
evaluate to the inner value.

The constant controls check a direct hint and two projections that
require inference from a later block or the final alternative. They
check both Boolean tests, every set result, the nested join and the
absence of a recording for the peeled wrapper. The direct case needs
fifteen fuel and both projections without bindings need nineteen.
Adding a Boolean binding to the later block that supplies the set type
leaves that projection's minimum at nineteen. Each control checks both
scanner and translator exhaustion one step below its minimum.

The added projection uses an empty first set, a later arm with
`let xs = {3}` and a read of `xs`, and a final empty block around
`{7}`. The projection removes the expected set hint. The gate checks
the inferred layouts, inner path resolution, missing wrapper slots,
result `{3}` and the 19/18 fuel boundary. It classifies the arm's
operands with `ScopedInputs` and the whole projection with
`ScopedDefinition`. The latter checks that the translation proof
covers the same syntax as the execution control. Replacing the final
set with a second read of `xs` must fail at that path. The earlier
check of the inference seed cannot extend the sibling's scope.

`Recording.Interval` retains checker progress from the existing visits.
`Seen.frame` combines the right interval with `closePass`.
`CheckedBlock` and `Joined` retain the parent unit at arm entry
and `Pass.During` from the end of the values loop to the end of the
conditional body. This supplies the two facts needed to transport
the enclosing assignment's recording evidence to the arm.
`scopedArm` uses those facts to supply `ArmTerms` at the actual
loop exit. `ScopedDefinition.ready` uses the same `conditionalValue`
and `IfRows.translate` as the closed case. The local path case adds
one arm callback and no checker or fuel induction. The regression
also exercises the tuple and projection cases of that theorem.
`projectReady` and `tupleReady` factor the original
`ProductDefinition.ready` cases. To reach a scoped component they
carry its unit and the interval back to the assignment exit.
`DefinitionSites.tuple` obtains these facts from `itemsProgress`
on the two lists already exposed by `splitItems`. No extra traversal
of the conditional or its arms is needed.

The local-read extension discharged three semantic obligations.
It establishes visibility at each binding prefix, recovers the
scheduled arm's unit and exit interval, and transports that evidence
through the tuple and projection. The proof edits are more extensive.

Count named statement theorems once per range, including signature
changes. Exclude data declarations, test witnesses, moves without
edits and the imported expression provider. From the standalone
block at `1923b6103` through the complete projection at `1de3fabd3`,
**15 existing proofs changed and 6 were introduced**.

| Commit | Existing proofs edited at that step | New proofs |
| --- | --- | --- |
| `2eddf32c4` | `Interval.nil`, `Interval.append`, `Interval.one`, `Seen.frame`, `children`, `stampRead`, `joined`, `checkedNames`, `checkedThen`, `checkedRow`, `Paths.remainingRows`, `conditionalValue` | None |
| `7cb194009` | `checkedNames`, `checkedThen`, `checkedRow`, `Paths.remainingRows`, `conditionalValue`, `ProductDefinition.ready`, `ScopedDefinition.term` | `closedArm`, `scopedArm`, `ScopedDefinition.ready` |
| `1de3fabd3` | `DefinitionSites.tuple`, `ProductDefinition.ready`, `ScopedDefinition.ready`, `ScopedDefinition.term` | `projectReady`, `tupleReady`, `ScopedDefinition.atExpected` |

In particular, `7cb194009` changed `Paths.remainingRows` to take
`ArmTerms` and split the existing `ScopedDefinition.term` into
`ready` and `term`. Both changes preceded the callable migration.
The new data declaration was `ArmTerms`. The edited declarations
were `Interval`, `Framed`, `CheckedBlock`, `Children`, `Joined`
and `ScopedDefinition`.

Including the earlier prefix and standalone work from `08668cd28`
through `1de3fabd3` gives **18 existing proofs edited and 10 new**.
`2cc0f87a4` edited `inferredTerm`, `inferredSequence`, `checkedNames`,
`inferredBlockValue` and `ProductDefinition.ready`, adding `closedNames`,
`checkedLoop` and `scopedNames`. `5f645f40c` replaced the recursion in
`Paths.remainingRows` with the shared application. `1923b6103` edited
`definitionChild` and added `ScopedDefinition.term`, which therefore
counts as new over the longer range.

In `0d1d69394`, the **rename** to `Paths.assignmentArms` changed only
the name and its use in `conditionalValue`. The separate callable
migration edited `Retained.read`, `translateRow` and `rhsIf`, retired
`Conditional.remaining`, `row` and `alternative`, and introduced
`callableArms` and `RowChildren.terms`. Finally `1aab549bc` edited
`ScopedDefinition.atExpected` and `definitionChild` and simplified
`DefinitionWork`. Across the review range `2eddf32c4..1aab549bc`
there were **12 existing proofs edited** (one later renamed),
**8 new proofs** and **3 retired proofs**.

The extension added no row traversal, schedule inversion, fuel
induction or outstanding premise. The statement proof still requires
child translations outside the supported constant forms.

**Scoped guards and final alternatives**

The next case after `8abf55e1e` is a guard that reads a Boolean local
and a final alternative that reads an integer local of the same name.
The alternative can itself sit inside a peeled block. Both expressions
have a checker visit, but the peeled child uses a value scan and the
other two positions use expected-type scans.

At expression `aba407d7e`, `ElsePosition.exitInterval` in
`BodyExprResolution` derives `ExitInterval` from a terminal
`ElsePosition`, `IfFirst` and `ExitHistory`. It needs an immediate final
alternative. `IfChain.joinInterval` in `BodyExprVisitEdges` carries
a conversion policy across the entire chain. Neither gives the
assignment's unit and interval after a particular nested operand.
At whole-bodies `3804edd67`, `BodyIfPath.peeled` is a private scanner
path decomposition. The statement schedule already has the exact
facts in `Seen.frame` in `BodyStmtDefinitionIf`. At the visited
expression it gives `a.cur = parent.cur` and `Pass.During u finish`,
including siblings checked after an early visit.

`Checked`, `Children` and `Joined` now retain both facts for guards
and the terminal. `ScopedDefinition` admits scoped children at both
positions. The new `RowTerms` callback uses the same checked occurrence
for either translator entry. The two new proofs are
`LeafReady.rowTerms` and `ScopedDefinition.rowTerms`. The latter
composes the retained interval with `ConstantExit.before` and applies
the child proof in its own scope. The eight edited proofs were
`children`, `checkedTail`, `checkedRow`, `lastAlternative`,
`assignmentArms`, `conditionalValue`, `ProductDefinition.ready`
and `ScopedDefinition.ready`. No new traversal or residual premise
was needed. The control checks both local resolutions and their
different types. It evaluates the nested branches to 3 and 7 and
checks that only the extra empty wrapper lacks a type slot.

**Unary operators on local reads**

At statement `4c86c0085`, `inferredLocalRead` required a
`NameVisit` for the path itself. In `let y = -x` the visit belongs
to the sign. At expression `aba407d7e`, `NameVisit.exitInterval` in
`BodyExprResolution` gives `ExitInterval` for the visited expression
with an `ExitHistory` suffix. The imported version takes
`Pass.During`. Both support transport by `ExitInterval.ofFull`.
`BodyExpr.localRead` in `BodyExpr` at whole-bodies `3804edd67`
needs a surviving resolution and an empty conversion slot.
`BodyUse.markedLocal` in expression `BodyExprConversion` needs
callable evidence. The assignment already has its own resolution
proof and conversion accounting.

`UnaryChild` keeps the local context fixed except for the conversion
marker. Both `invertValue` and `computedValue` transport the interval
to the operand using the equality of the parent body exit and the
child check exit. `LocalUse` follows zero or more unary operators
down to a prefix name. The two new proofs, `LocalUse.regular` and
`LocalUse.value`, exclude the immediate literal cases and translate
these reads. The nine existing proofs edited were the two operator
proofs above, `ScalarDefinition.term`, `ProductDefinition.ready`,
`inferredLocalRead`, `inferredLocalTerm`, `scopedNames`, `scopedArm`
and `ScopedDefinition.ready`. The latter two drop a redundant recording
argument. The controls check both prefix resolutions and evaluate
`let x = false; let y = !x; !!y` to true and
`let x = 6; let y = -x; -(-y)` to −6.

**Tuple projections on local reads**

At whole-bodies `3804edd67`, `BodyExpr.componentRun` in
`BodyExprProjection` extracts a check of the base at `none` ending at
the parent body exit, a tuple type and its checked index. At expression
`aba407d7e`, `ComponentReplay.component` in `BodyExprConversion`
proves `SingleStep q Φ Γ x (.mk (.component x idx pos) s)` with
empty locals and no self. That replay loses the prefix. The statement
proof at `97898726c` already imports the first result and uses
`BodyStmt.checkedComponent` in `BodyStmtProjection` for the translation.

`SingleChild` replaces `UnaryChild`. Both unary operators and projections
keep the parent locals and change only the conversion marker. The callback
transports the checked operand's exit to the requested stop, giving
`Pass.During` for scoped checks and an `ExitInterval` via `ofFull`
for local reads. One new proof, `LocalUse.child`, handles the expected
scan and the latter transport. Seven existing proofs changed,
`LocalUse.regular`, `LocalUse.value`, `computedValue`, `invertValue`,
`projectReady`, `ProductDefinition.ready` and `ScopedDefinition.ready`.
The new `LocalUse.component` case adds no caller premise. The control
checks both prefix resolutions and the intermediate tuple type in
`let p = ((3,7),true); let v = p.0; -(v.1)`. It evaluates to −7.
Changing the last index to 2 fails at that index with a two-component
diagnostic.

**Local reads inside tuple literals**

At statement `c1c1ad5c8`, `BodyExpr.Element.lexicalEq` from
`BodyExprVisitContext` supplies equal lexical states at tuple and
element entry. `Element.exitInterval` from `BodyExprResolution` turns
the checked items and the interval after the tuple body into the
element's `ExitInterval`. Both come through existing imports. At
expression `2b4f9a160`, `Element.surrounding` in
`BodyExprConstantReplay` also gives prefix and suffix order but
requires index validity and good hints. Neither is needed here.
Whole-bodies `3677a2feb` provides the checked items via
`BodyExpr.tupleRun` in `BodyExprTuple`.

Five existing proofs changed, `tupleReady`, `ProductDefinition.ready`,
`ScopedDefinition.ready`, `LocalUse.regular` and `LocalUse.value`.
No new proof or caller premise was needed. For each tuple element,
`LocalUse.tuple` asks for recursion only if the closed proof does not
apply. The tuple callback preserves the local environment, changes
only the marker, and supplies the element's interval at the parent's
stop. The control projects the middle element of `(true,v,11)`,
checking the surviving local resolution, mixed tuple layout and
result 7.

`intervalValue` translates range constants with recursive
endpoints. `DefinitionSites.pair` uses the two actual checker intervals
to protect each endpoint's descendants across its sibling and the
range's result write. Both operands receive the same fuel. In the
match controls, `-1` to `1` needs eight fuel. Replacing the upper
endpoint with `-(-1)` raises the minimum to ten. Keeping the upper
endpoint at `1` and using `-(-(-1))` below raises it to twelve.
All three cases check both inclusive and exclusive results.

`DefinitionSites.tuple` aligns a component's translation position
with its prefix and suffix in the checked item list. The prefix
preserves recording activity, and both lists protect a descendant
slot chosen inside the component. The mixed tuple control checks the
nested signs between Boolean and unsigned byte siblings. It evaluates
to `(false, 128, 7u8)` at eleven fuel.

`ProductDefinition.ready` follows checked tuple components recursively
through arbitrary nesting, including empty and singleton tuples.
`ProductDefinition.term` also handles the scalar assignment at the root.
The same `tupleValue` proof assembles the checked components for
constants and let initializers. `ScalarDefinition.value`
uses the recorded width and the paid value visit for a fixed-width
literal. The signed byte pair `(127, -128)` needs nine fuel. The
negative literal records the sign's type and skips the positive
magnitude. The singleton around `((), !true)` needs thirteen fuel.
Placing that inner tuple between the byte pair and `7u8` needs fourteen.
Both controls check the evaluated layout and reject one less fuel.
A range can also occur inside any tuple component. With a singleton
wrapper, `(!true, -1..-(-1), 7u8)` needs fifteen fuel for either
boundary convention. The result distinguishes the two sets by the
presence of 1.

`DefinitionSites.collection` recovers an element check at the shared
layout from a set or sequence schedule. It moves the inference seed
to the front once, skips its reuse in the loop and retains all other
occurrences when checking for conflicting writes. The translation
budget still follows source order. The declared Boolean controls
check both neighbors and the operand of `!true` at twelve fuel.
A separate check without a declared type uses the second sequence
to infer the type of the first, empty sequence.

`collectionReady` supplies both translations for nonempty sets and
sequences. `ProductDefinition.ready` applies it recursively, so the
element can itself be a tuple, range or collection. The list budget
comes from the source position even if inference ran in a different
order. A tuple containing a sequence of byte pairs and a Boolean set
needs fifteen fuel. For a sequence containing the signed byte set
`{127, -128}`, translation needs eleven and scanning needs twelve.
At a known byte width, the translator can go directly to the elements.

`DefinitionSites.mapEntry` splits each row into the two checker
intervals for its key and value. A key must survive its own value
and the rows that follow. A value inherits the key's writes before
it starts. The three-row control reads descendants of both double
negations in the middle row, with distinct values on either side.
It evaluates to `{0: 3, 128: 1, 256: 8}` at twelve fuel. Changing
the first key to 128 still translates and fails at evaluation.

`assembleRows` builds the direct update or the guarded update from
the key and value translations. Statement initializers supply the
lexical frame at each row position. For constants, `mapReady` uses
`DefinitionSites.mapEntry` and the recursive proof in both target
environments. The source fuel is shared within the row. A map of
maps with a computed second key at each level puts the inner value
under two guard bindings. Its match control needs sixteen fuel.

`checkedComponent` translates a projection from the recorded tuple
layout and the index selected by the checker. It applies both to a
let initializer and to a constant definition. The base checks without
a type hint. In the nested tuple control, the pair `(127, -128)` now
has two Int components. Projecting each at eighteen fuel returns its
own value. The checker rejects index two.

`DefinitionSites.pair` preserves observations in the base across
the key check and result write. `checkedIndex` uses the recorded
base layout for the value visit and the corresponding domain for
the key's expected-type visit. The controls index a Boolean map
and a sequence with computed keys. The checker also rejects the
sequence's Int key on the Boolean map.

`DefinitionSites.paired` relates both scalar operands to the exit of
the committed `pairAt` check. For a left-first pair, the right
operand's intrinsic exit agrees with the full numeric check. For a
right-first pair, `DefinitionSites.reversed` splits occurrence counts
in source order and protects the right operand through the left
check. The controls check both recorded widths and opposite results
for `2 < 3u8` and `3u8 < 2`.

`NumericOperand.term` uses the same layout for operator dispatch
and recursive translation. The paired branch of `ProductDefinition`
covers `lt`, `gt`, `ge`, `shl`, `shr` and `xor`, plus single steps of
`add`, `mul`, `div` and `rem`. It excludes `le` and subtraction.
The match controls check `2 + (3 * 4)` and `2 + (3u8 * 4)` at twelve
fuel. Only the latter supplies a width to the leading literal.
Left chains of the same arithmetic operator use a separate flattened
checker schedule.

`DefinitionSites.logical` recovers the two Boolean checks for
implication and the base of a conjunction or disjunction chain.
Implication keeps a left-nested occurrence even when its operator
matches the parent. The control checks the recorded antecedent and
evaluates `(false => true) => false` to false at twelve fuel.
For flattened arithmetic and Boolean prefixes, `DefinitionSites.chain`
splits the full expression at the last operand. `DefinitionSites.flat`
follows the checker’s left spine, retaining the entry and exit of
each checked leaf. At a skipped root only the two child intervals
run. The shared `ConstantRows.Visit.skipped` transports this vacancy
through the rest of the constant pass and the callable visits.
The empty type slot also rules out a recorded conversion. Four-term
addition and disjunction controls check the four leaves, both skipped
prefixes and the final result at fifteen fuel.

`OperandSites.term` reads the width of each checked numeric operand.
`ChainSites.term` translates a skipped prefix without a conversion
charge and dispatches on its checked right operand. In the control
`(48u8 / 2) / (6u8 / 3)`, only the left quotient lacks a recording.
The right quotient keeps its byte layout. The match returns 12 at
twelve fuel. Flattening the right quotient as well would return 1.
The `ProductDefinition.chain` case uses `Want.ChainLeaf` for the
left subtree and an ordinary child hypothesis for the last operand.
Its recursive hypotheses cover only the expressions checked in full.
The byte division control also proves that the expression belongs to
this branch of the constant grammar.

For `eq`, `ne` and `le`, `DefinitionSites.siblings` also covers
the left-first path where the right operand stops at `exprInnerAt`.
`SiblingSite.read` uses the recorded intrinsic type there. Both
checking orders supply the layout of the inferred pair. The constant
controls check widths and results in both orders at nine fuel.
The right operand can reuse the full-expression induction through
`SiblingSite.asFull`. The sibling hint never narrows to Nat, so the
extra `expectedV` can record a coercion but cannot change a type
slot. `AssignmentWrite` retains the type observation without asking
the checker history to run backwards. A local `Option<Nat>` checked
against `Option<Int>` keeps its recorded type. With a preexisting
Boolean destination only the replay registers a conversion conflict.
The `comparison` case of `ProductDefinition` covers `eq`, `ne` and
`le`. Equality infers the left layout except on the fixed-width path,
where both operands have a target. For set inclusion the left operand
is translated under the generated set temporary. The controls check
an empty set on either side and two equal singleton sets.

For a single subtraction, union, intersection or concatenation,
`DefinitionSites.initial` splits the operand intervals in checker order.
Set and sequence expectations reach both children. Other assignments
use sibling inference. The `typed` case of `ProductDefinition` uses the
recorded layout to dispatch subtraction on integers, sets and bit
vectors, union and intersection on sets and bit vectors, and sequence
concatenation. Controls include two empty sets that need the declared
type and concatenation with distinguishable elements.

The same case handles left-associated chains. `typedInterval` and
`DefinitionSites.typedStep` show that a skipped prefix has no type
or destination write, while the next operand keeps its layout.
`typedSpine` uses the right operand for width dispatch there and
pays the expected-type scan cost for a fixed-width prefix. Six
four-operand controls check both skipped prefixes, every operand
and the final result. For these fixtures the scanner and translator
both require 13 fuel for integer subtraction, 15 for bit vectors
and 16 for set difference or sequence concatenation.

For range membership the checker visits the range first. The scanner
visits its two endpoints directly. `rangeTerms` uses the range and
probe recordings to exclude bit-vector dispatch, then translates the
probe and each endpoint at the expected integer layout. The controls
put 7 at the computed upper bound `3 + 4` of both an exclusive and an
inclusive range.

For set membership, `DefinitionSites.member` separates the probe
and domain intervals in checker order. The integer probe of a literal
set finishes at the expected-value check. Its saved type comes from
the preceding intrinsic check. A byte probe stops there. The controls
check both literal paths, an empty set that needs the probe type and
a byte set that supplies the type of an unsuffixed probe. The byte
probe against a literal set also fails a full integer check.

The `memberSet` proof uses the recursive domain proof for both a
whole-set visit and direct visits to literal elements. For a fixed-width
probe, `fullProbe` removes the integer hint and recovers the same value
and exit state. This uses the syntax of `ProductDefinition`. It makes
no claim about arbitrary expressions checked under a different hint.
The controls put `10u8 - 3 - 2` in `{4, 5}` and `{4, 6}` and check
the skipped prefix and the widths of both elements.

`ProductDefinition.binary` covers every surface binary operator given
proofs for the two source operands. It recovers the flattened leaves
from the left operand and the direct membership visits from the right.

Standalone ranges and range membership share `endpointTerms`. Both
accept recursive `ProductDefinition` proofs for the bounds. The proof
uses `BodyExpr.intervalRun` to split the recordings in checker order
and translates each endpoint at the expected integer type. The
standalone control checks the recordings for `1 + 1` and `8 - 3` and
expects exactly `{2, 3, 4}` or `{2, 3, 4, 5}` according to the upper
boundary.

`visitedEmpty` uses the scanner visit at the assignment or the let
initializer to pay for the collection terminator. `emptyReady`
provides both value and expected-type translations at any tuple
depth. The match controls need seven
scan fuel for the empty tuple, sequence, bit-vector set, explicit map
and empty braces checked as a map. They check the translated layout
and evaluated value at that budget. For a tuple of an empty sequence,
an empty byte set and braces at a map type, translation needs ten
fuel. The scanner needs eleven because it charges a terminator for
the final braces. Translation builds that map directly.

`definitionChild` follows a nested path by induction on the scanner
depth. Each `ConstantLink` uses the inner name resolution and outer
source layout. `definitionSites` derives the conversion layout
at every protected assignment site, including nested operands.
The assignment has no keyed type at that site, ruling out a keyed
source paired with an ordinary destination. The caller key stays
fixed while the stack grows and the value unit changes. In the control,
A reads B, B reads N and N supplies 300 across three units. The minimum
fuel is 14, or 15 when B checks N against Nat. Starting with N already
active fails at the inner name in the scanner and translator.

`MemberDefinition.term` translates a nullary constructor in the
assignment. `definitionTerminal` identifies its ordinary resolution at
the name span, including under a specialized caller. The constructor
index comes from the checked generic member search or the plain
constructor lookup with the registry at the assigned expression.
The controls clear earlier observations but retain a cached instance.
They distinguish `Quiet` at index one from `Maybe<Int>::Absent` at
index zero and check the seven-fuel boundary for both.

A plain path also terminates when the model assignment selects an
atom at atom layout. `definitionMember` excludes a local read using the
assignment's empty scopes. `definitionTerminal` carries the checked
owner and index through recording, and `definitionAtom` adds the
owner's base. The control gives `shared` index zero in Color and
index two in Shape (owner one). Both need seven fuel. A synthetic
Shape base of six gives atom eight. The ambiguous unhinted read
and the same read in a spec constant both fail.

`AtomRows.registered` traces every owner in the label table to its
source unit and abstract type declaration. The selected declaration
keys are unique, so defining a struct or variant cannot replace that
owner's type row. `AtomRows.layout` follows the row from header
checking through the constant visit to the final state. The control
registers both owners of `shared` before defining Box and Tag, then
checks that a struct named Shape would fail registration.

`assignmentCache` splits the type pass at the assignment's position
in the constant order. `constTypeResult` proves that either a fresh
lookup or a cache hit leaves the returned type at the requested key.
The two-unit control elaborates both Int and Nat from an empty cache.
One unit of checker depth suffices only on the second lookup.

`Log.History.constants` carries existing entries through the checker.
On a miss, `Progress.insertConst` uses the state before elaborating
the annotation, which can recursively fill other entries.
`scheduledType` follows the remaining type visits, the value pass
and the committed jobs through lowering. It proves that the value
pass reads a present entry and the final table retains that type.
In the control, checking R's range computes N before N's turn. Both
the immediate result and the completed passes retain K, R and N.

`assignmentRead` proves that the surviving expression slot has the
layout of the type used at the scheduled value check. In the Nat
chain the source stays Int even though the expected type is Nat.
At the caller, `plainTerm` carries the type returned after writing
the resolution. `linkedType` does the same for each nested constant
using the assignment's checked path and the clean name slot.
`assignmentLayout` identifies the two final cache entries. The
three-unit control checks A, B and N at their separate read sites.
`DefinitionWork` retains the expected-type translation for other
expressions. `noTerminalPath` excludes every `PathForm` from that
remaining work. A recorded constant edge recurses at smaller depth,
and a terminal atom gets its layout from the owner's declaration.
`MatchRhs.Inputs`
also needs other nonleaf, nonpath subjects at selected lets, all nested
field scrutinees, scoped body terms at reached ordered heads and the
selected flat bodies under their payload bindings.

[`Probe.arm`](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtFlatProbe.lean)
compares the scanner's first matching constructor probe to `ctorArm`.
It preserves the chosen body, distinguishes exhaustion from a finished
refusal, and follows nested alternatives. Field lookup and indexed
binding choose the same first occurrence even with duplicate names.
The gate checks positional indices, duplicate fields, nested shorthand
constructors, wrong arity, missing fields, and a nested alternative
that exhausts at one fuel and selects at two.

[`flatChain`](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtFlatArms.lean)
uses this agreement to derive coverage or an ordered retry. If a later
constructor refuses, the earlier successful branches propagate the
refusal without visiting any remaining constructors. The option control
evaluates both Boolean inputs with a flat payload binding and with a
nested literal that triggers a retry after the first constructor.

`Probe.bound` establishes the index bound for each successful binding.
`projections` transfers it to the payload layout and reads each field
under all earlier bindings. This leaves only `trAt` for a selected flat
body. The gate reads the second field before the first, binds a source
variable named `p`, and checks that the resulting term evaluates to 42.

`StmtReached.matchScope` derives freshness for both dispatch paths
from the statement path. The ordered scrutinee uses `ms` and the flat
chain uses `m`, `ignore` and `p`. Checking the scrutinee preserves the
caller's scope through the arm schedule, including a conversion retry.

`MatchRhs.HeadAt` restricts ordered children to a prefix of the
translator queue. Expanding an alternative consumes a step. Passing
a row requires its actual conditional test, read and translated body.
`HeadAt.source` recovers the original arm and bounds the remaining
fuel. The gate checks a wildcard followed by a negation at four fuel.
Replacing the wildcard with a conditional test reaches the negation
and raises the minimum to seven.

`orderedHeads` selects the original checker row, restores its prefix
and enters the arm scope. It replays the pattern and derives the
condition read, sequential binding reads and the frame at the body's
checker input. The remaining child supplies `trAt` there. The gate
checks all four Boolean pairs with `(true, ms) | (ms, true)` and a
wildcard fallback. The two alternatives read different fields through
one source name.

[`checkedRow`](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtArmRow.lean)
carries index validity through the checker order. It selects the row
and its table suffix together. Its input type is valid at pattern
entry, and the expected type from an earlier seed is valid after the
pattern. Both facts use the allocation extent at that visit.

`StmtPath.matchBounds` obtains the unit bound from the committed
callable. The statement budget leaves enough checker depth for
`Guard.orderedPrefixes` and `Prefixes.lookups` at every direct head.
For a chain of first alternatives, `Leading.checked` follows the
actual pattern checks. Each expansion spends one unit of fuel. The
remaining sibling checks restore the first alternative's lexical
state and preserve its constructor tables. The gate repeats the
two-position `ms` control inside an outer alternative.

`FlatAt` reaches a later constructor only through a translated branch
and the actual sum layout of the remaining constructors. `UsesOrdered`
requires missing constructor information, a non-flat pattern or a
completed refusal on this scrutinee term. `UsesOrdered.excludesCovered`
rules out the ordered obligation on a fully covered flat chain even
if the ordered scan would independently succeed.

[`Sibling.visits`](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtArmExports.lean)
retains the checker input and output inside each temporary scope.
`Sibling.types` proves that every write to this scope agrees with
the first alternative's name and type. The checker's count test
supplies the converse. Together they give equality of lookup for
every name, including absent names. The gate swaps two bindings and
checks both reads, then rejects an omitted name and a type change.

`Guard.Effect.postAt` proves the effect of pattern bindings with a
chosen outer scope stack. The usual `post` keeps the original stack.
[`Sibling.installed`](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtArmScope.lean)
uses the arm caller's stack under the sibling's own innermost scope.
This removes the first alternative's locals from the input frame
and transports the result to the shared body by lookup agreement.
All checker runs and constructor lookups retain their actual states.

[`Sibling.Route.checked`](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtArmReplay.lean)
derives the pattern run and lookup facts at a reached leaf. Skipping
a row spends translation fuel. Expanding an alternative also descends
one checker level. At each later sibling, the proof carries the
actual index extent through the preceding checks and composes lookup
agreement through enclosing alternatives. This discharges
`AlternativeReplay`. The gate exercises both levels of a nested later
sibling over all four Boolean pairs.

`flatHeads` uses the expression family's `pickedArm` to select the
source row. The frame follows from `FieldWrites.install` under the
actual chain of sum temporaries. The remaining flat obligations are
the correspondence between selected field indices and checker writes,
and the recursive translation in that scope.

[`flatWrites`](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtFlatScope.lean)
uses the same `Route.visit` as ordered matching. Two extra checker
steps survive each flat alternative expansion, enough to probe a
constructor and an immediate field. Wildcards and bare constructors
export no new bindings. The gate checks both selections of `None | _`
and evaluates the later wildcard on `Some(false)`. The two payload forms
continue through the constructor table.

[`fieldBinding`](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtFlatField.lean)
recovers the exact checker push from a successful field check and
a constructor miss. The translator probes at the identifier span.
`ShortTables.singleton` transports that lookup from the enclosing path
span. The gate gives these two spans different endpoints and reads
the bound Boolean at both values.

`positionalAt` derives `FieldWrites` once the constructor fields are
identified. It consumes the checker visits and the translator's
indexed probes together. A wildcard advances the payload index without
changing the scope. The gate checks that `C(_, value)` binds index 1.

[`positionalChecked`](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtFlatInstall.lean)
identifies the checked fields at the resolved index using the selected
tag and distinct constructor names. `payloadExports` reinstalls those
writes over the caller's outer scopes. The gate evaluates both
`A(false, true)` and `B(false, true)` against `A(x, _) | B(_, x) => x`.
[`namedChecked`](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtFlatNamed.lean)
uses the same `fieldStep` for shorthand, renamed binders and wildcards.
It recovers the declaration index at each visit in pattern order. The
gate checks both siblings of `A{y: _, x} | B{y: x, x: _} => x`.
This discharges `NamedWrites`. `flatHeads` now takes constructor names from the
checked type table. Only recursive translation of the selected arm in its
installed scope remains in `FlatChildren`.

[`Tags.direct` and `Tags.specialized`](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtTagNames.lean)
prove that the two constructor loops return lists with distinct names.
The gate checks both a direct declaration and a generic instantiation,
including the duplicate-name diagnostic.

[`Tags.Valid`](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtTagTable.lean)
requires distinct names in each variant row. `Valid.push` and `Valid.replace`
preserve it at table writes. `Tags.install` uses the exact returned list
when the loop also preserves the table invariant during field elaboration.

[`Tags.defineTypes`](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtTagDeclarations.lean)
proves preservation across the ordinary declaration pass given preservation
by `Check.ty` and `Check.namedType`. It applies `Tags.install` at the
variant write and checks struct replacement, aliases and field elaboration
in the same invariant.

[`Tags.instTysAt`](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtTagInstances.lean)
handles the cached and fresh instance paths given preservation by `Check.tyAt`
at the smaller depth. A fresh variant reserves an empty row, checks nested
fields in declaration scope and installs the distinct list in the resulting
table, which can contain new rows from those fields.

[`Tags.Safe.resultTy`](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtTagQueries.lean)
checks that the built-in `Ok` and `Err` names are distinct at allocation.
The gate specializes `Outer<T>` with a `Wrap(Result<T, Bool>)` payload at
`Int` and checks both rows, then verifies reuse of the nested result.

[`Tags.step`](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtTagStep.lean)
proves preservation simultaneously for all 45 functions in the recursive
checker. `Tags.Safe.defineTypes` therefore has no remaining elaboration
premise. The range case checks the state returned by `recordBound` before
reinstalling it, including on a cache hit.

[`Tags.checked`](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtTagModel.lean)
derives `Valid` from a successful recorded `checkModel` run. It uses
resolved-input stability to recover the empty initial table and tracks
reservations, declarations, both pending drains and model lowering.
The final effects update leaves the table unchanged.

[`Braces.rhsStruct`](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtBraces.lean)
uses the recorded nominal row and the scanner's field-list budget.
Direct construction needs no child proof for an empty declaration. The gate
checks that scanning and translation both require two steps in that case.
For nonempty declarations, `Written` keeps the field translation and the
complete layout list. `writtenExplicit` derives it from explicit field
children in declaration order. `Braces.update` uses the translated base to
select a row. A variable stays in the caller environment. A computed
base is bound once, and its row uses the extended environment. The gate
checks the binding strategy, an override and an inherited field in both
cases.

[`Braces.sites`](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtSpread.lean)
uses `ValueSlot.spread` and the committed statement interval for both
value and action lets. `nestedSlot` transports each recording in the
actual base or explicit field to its enclosing row. The two recording
wrappers preserve the nominal owner. `rhsSpread` inverts
the checker through the last written entry, rules out a variant,
and recovers the base's actual input, layout and smaller value scan.
Computed rows retain the source scope under a fresh temporary. The
shared recording frame excludes earlier, nested and later destination
writes. A nominal result also passes its own expected-type check without
a conversion. This lets `rhsSpread` use `structBudget` at the original
fuel. `overrides` uses `checkedPublications` for distinct declaration names
and `RecordScan.orderedRow` for inherited, explicit and shorthand fields.
Rows containing only unconverted Boolean overrides, including empty
rows, need no field proof. Shorthand sources are read in the original
scope and transported to the deeper context for computed bases. The gate
checks a fully inherited row, a Boolean override and a local shorthand in
both spread contexts.

For a literal without a base, `rhsStruct` recovers the intrinsic nominal
type from the final read. Both structs and named constructors use
`directFields` for the complete row. For variants, `namedRead` recovers
the constructor index written after the fields. `namedTerm` uses that
same index to select the payload layout and inject the ordered row into
the sum. The gate checks a nullary first tag, a second tag with fields
written in reverse order and rejection of an empty row for the second
tag.

`rowSources` reconstructs a records `Visit` for predicate lets using
the annotation exit and both recording wrappers. `Visit.shortSource`
then supplies each shorthand in the checked row. For action lets,
[`Short.sources`](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtShort.lean)
uses the state after the negative probe and the field's actual position
in the checker run. `Short.actionLocals` excludes extra locals across
guards and earlier bindings. The gate evaluates a nested nullary
constructor and repeats the action let with a local shadowing that
constructor.

`fieldValues` uses the published names to identify the declaration
selected by the checker. It transports the frame through the row start
and preceding entries, then recovers the child layout from the expected
type. `fieldSlots` takes an `InsideValue` for the field or a nested
operand. It uses `ValueSlot.written` with the committed interval for
both predicate and action lets. It tracks the write through later
fields, a spread or the final tag, and the outer recording wrappers. The gate checks a computed Boolean after
a constructor shorthand, rejects a tag in the Boolean field and checks
two distinct field slots against a conflicting same-span pair.
`immediateField` uses compatibility before and after coercion to identify
the bit-vector destination with the recorded sign and width. The records
proof then builds the literal directly. A reversed named payload with
signed −128 and unsigned 65535 takes four fuel and fails at three.
For unmarked leaves outside this shortcut, `rhsLeafReady` uses the
field's own scan depth. The gate checks a negative integer alongside
`255u8` and rejects `256u8` at the field's digit limit.

For a nested `Nat` field without a recorded conversion, `nestedField`
recovers the source type from the surviving write. The destination
scan supplies the conversion for that source and declaration. The gate
checks tuple widening without a conversion marker and narrowing with
one. The same narrowing term accepts `(7, 11)` and evaluates to an
error for `(-1, 11)` at the nested Nat destination.

`fieldReady` derives the expected-type result from the ordinary
field translation. For nonempty bit-vector sets, `setList` extracts the
ordinary element translations and `moreList` preserves them with one
extra fuel step. The gate compares both terms for a field containing
7 and 255 at unsigned width 8.

For a nonempty tuple field, `fromParts` uses the same `rhsTuple` proof
as an initializer, with the scan depth reduced by one. It applies any
matching outer conversion once. The control checks the second component
of an Int and Nat pair at nine fuel and rejects eight.

For nonempty sequence and set fields, `listReady` uses `listValues` to
build the list from checked element visits at depth 998. If an outer
conversion changes the context of a bit-vector set, `ListWork` also
asks for those visits in the original context. Two applications of
`moreList` recover the expected-type budget there. The gate checks both
collection forms with a final Int receiver at a Nat destination. Both
need ten fuel, preserve the values for 2 and reject −1.

For matches, `MatchRhs.Inputs` uses scan depth 999 for initializer
children and 998 for children inside fields and spread bases. The
same depth follows flat probes, ordered retries and arm bodies.
`RowIndices.after` tracks the owner and declared fields through each
explicit or shorthand check. `MatchSpace.deeper` keeps the match slot
fresh when the translator binds a computed base. The checker depth
bound follows from the callable entry and every suffix transition.
The gate pairs a flat or retried override with an ordered match base,
reuses the binder name with different types, and checks that aliasing
the two scrutinee spans fails. Recursive children remain as above.

For ordinary and generic paths, `Paths.plain` and `Paths.generic`
use the field's checker state and scan. Only the constant definition's
value recurses. The gate checks a constant, a nullary constructor and
a cached generic constructor in one row, and rejects a recursive
constant stack in both recording modes.

For stored and derived accesses inside fields, the row prefix carries
constructor agreement and the caller context to the access. The suffix
preserves its dispatch through later writes. `Fields.rhsField` uses both
facts with the receiver slot. The gate projects a stored field and
invokes a derived method after a sibling or above a computed spread,
in ordinary and specialized recording modes.

For binary fields, `Binary.rhsBinary` dispatches the same six cases
as an initializer. The scan supplies depth 998 for field operands and
999 for initializer operands. The gate checks right-first inference,
equality, ordering, addition and subtraction chains, sequence append,
fixed-width set membership and both range endpoint conventions.
The same recursive translations and operand recording premises remain.

For unary fields, `rhsNot` and `rhsMinus` use the nested operand slot
at the field scan depth. The gate checks Boolean negation, double
negation and signed eight-bit values. The checker rejects −129 and
accepts −128. The scanner reports `bitNot` on the operator expression
and `bitDigits` on the malformed operand of minus.

For projection and index fields, `fieldTerm` uses the nested slot to
recover the layout of the selected tuple, sequence or map. The gate
checks a projection followed by each index kind. Giving the operands
the same span triggers the checker's type conflict diagnostic.

For block and conditional fields, `Nested.rhsBlock` and
`Conditional.rhsIf` follow the block suffixes and checked arms at
the field scan depth. A control declares fields in the opposite order
to their writes. The block and both conditional arms bind the same
local name to different values. The gate checks both outcomes.

For range fields, `rhsRange` checks both endpoints at the same budget.
In the fixture, both inclusive and exclusive ranges need seven fuel.
The upper endpoint appears only for the inclusive range.

For nonempty map fields, `rhsMap` consumes the checked row positions at
depth 998. `StmtPath.entryFresh` excludes the generated entry name at
any temporary depth, so `EntrySpace.deeper` carries freshness through a
computed spread. The control reads the receiver as both key and value,
checks the inherited flag and both entries, and rejects a duplicate
key and a negative Nat value separately.

`baseAt` derives the expected-type translation of a spread base from
its ordinary translation. A nonempty set cannot check against a nominal
owner. An empty set can, and uses ordinary translation even if a single
field gives the record a set-of-bits layout. The gate checks both cases.
For an unmarked local or `self`, `directBase` uses the frame after all
overrides. `RhsSuffix.body` removes the recording wrappers so the final
resolution can be recovered at the inner name span. The control gives
the local and receiver different values, checks both recording modes
and rejects a conflicting write at that span. `directReady` also handles
unmarked leaves and empty literals, for both spread bases and explicit
fields. The gate evaluates all four empty literal forms in fields,
including set syntax at map type.

For a recorded conversion with the checked layout and a fresh marker,
`convertedReady` covers the same forms. `localValue` uses the inner
name span at the reduced budget. The shared `rhsMeet` proof applies
the conversion at the outer expression span. Local and receiver fields
at a Nat destination accept zero and reject minus one.

Computed bases use `fieldTerm` at the same scan depth as explicit
fields. `rhsSpread` carries constructor agreement and the caller context
through every override to the base's checker input. The gate indexes a
sequence of records, replaces one field and inherits the other in both
recording modes. Reusing the override's integer span for the sequence
fails the checker. The fallback shares `checkedRhsForm` with initializers,
so it excludes non-values and generic paths without a member. The gate
checks all eight exclusions inside fields and spreads, with complete
conditionals as controls. Remaining forms outside `FieldWork` still
need ordinary translation. Recursive children and incompatible recorded
destinations remain open.

Explicit fields use the same proof at the earlier point where their
expression ran. `Short.afterRow` and `Short.beforeRow` carry the
resolution history back through the final constructor write or spread
and the rest of the row. A computed spread extends the translation
environment but keeps this history. The gate checks that an override
reads its local or receiver, inherits the untouched field and rejects
a conflicting name written by the later spread.

[`rhsEmpty`](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtEmpty.lean)
also handles empty tuples, sequences, sets and maps. The scanner pays
for the list terminator and distinguishes set syntax at map type.
For nonempty tuples,
[`rhsTuple`](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtTuples.lean)
requires translations only at the checked element positions. It derives
the frame, scan and layout for each element. The parent marker remains
in effect throughout the list.
[`rhsList`](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtLists.lean)
reduces nonempty sets and sequences to expected-type translations at
the checked positions. It uses the sibling probe from induct-expr
`a0ae89d9` and the collection and literal schedule proofs from
`5c6ee99f`. For `[{}, {1}]`, inference checks the second set first.
Both inferred and declared lists still charge it at index one.
[`rhsMap`](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtMaps.lean)
uses the key and value checks in row order at a shared index budget.
`StmtPath.entryFresh` justifies extending the target scope for a guarded
value. The key and value translations remain children. The distinct
and duplicate controls evaluate the translated terms. They do not
prove the duplicate-key semantics for all maps.
[`rhsRange`](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtRanges.lean)
gives both endpoints the same translation budget and threads the
lower bound’s checker state into the upper check. The controls evaluate
both inclusive and exclusive endpoints.
[`rhsNot`](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtUnary.lean)
derives the Boolean input and result layouts from the checked operand
and scan. For bit vectors, the operand's recorded type survives the
parent check and contradicts the successful scan. The Boolean child
still needs its expected-type translation.
`rhsMinus` translates integer literals and suffixed bit-vector literals
directly. The latter require the scanner’s digit check. Other operands
need one expected-type translation at the same numeric layout. The
controls exercise nested minus at two and three fuel and a signed
suffix with and without digits.
[`rhsComponent`](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtProjection.lean)
uses the checker’s index and the recorded base type to recover the
component layout. The base still needs its expected-type translation.
`rhsIndex` derives the expected key layout from the checked base and
result. Its children are the direct base translation and the key
translation in the base’s post-state. `RhsSlots.insideFirst` protects
the first operand through the remaining sites of a parent expression.
This covers the key check in indexing, the resolution write for a
derived field and the empty remainder of a projection or unary `not`.
The controls swap Boolean and integer keys between a map and a
sequence and evaluate a negated component of an indexed tuple.
[`Binary.rhsPair`](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtPairs.lean)
uses the actual order chosen by the checker for comparisons, shifts,
XOR and single add, multiply, divide and remainder operations. Each
operand needs recording survival and its expected-type translation.
The controls infer a signed byte from either side and check both the
three-fuel rejection and four-fuel translation.
`Binary.rhsChain` follows the initial checked operand and the right
siblings of flattened arithmetic, `and` and `or`. Implication keeps a
checked left child. Intermediate branches still require absence of a
conversion and, for arithmetic, absence of a bit-vector override.
The gate checks all seven operators at six and seven fuel and evaluates
the translated terms, including left-associated division and implication.
`Binary.rhsEquality` uses `pairAt` in both inference orders. For a
left-first check `Binary.innerRead` uses the actual `exprInnerAt`
recording on the right. `Binary.dispatch` uses the surviving reads to
select the same fixed-width or ordinary left operand as the scanner.
The gate evaluates `==` and `!=` for a typed and an untyped integer,
then an empty and a nonempty set, in both orders.
`Binary.rhsOrder` recovers the pair layout after sibling coercion.
The left set in a subset test translates under the binding for the
right set. The two generated variable reads follow from distinct names.
The gate checks integer, fixed-width and set ordering in both directions.
`Binary.rhsDirect` covers subtraction, union, intersection and append
without a repeated left operator. `initialTerms` separates collection
expectations from inferred pairs. `typedResult` recovers the input layout
from the checked result even when the checker normalizes sibling types.
The gate evaluates inferred operations and annotated empty collections.
`Binary.Fold.spine` recovers each skipped prefix of `typedChainAt`.
`Fold.terms` consumes the right operands in order, using the accumulator
layout before translating the prefix. A fixed-width right operand costs
one extra step on the left. Absence of a conversion and a bit-vector
override at skipped prefixes are still recording obligations. The gate
checks left-associated subtraction at six and seven fuel, respectively,
for integers and bit-vectors, plus set and sequence chains.
Membership closes the last binary fallback in `RhsRaw`.
`Binary.Member.rhsMember` uses the checker order in `BodyQuant.ProbeOrder`
and the scanner order in `MemberVisit`. A nonempty fixed-width set
visits the elements directly. A range visits the two integer endpoints
before checking the probe. The recorded domain type must survive, as
must the probe type for fixed-width and range dispatch. These and the
recursive child translations remain premises. The gate evaluates all
three checker orders and both choices of range endpoint inclusion.
`Nested.sequence` inducts over the checked let bindings of a block
initializer. It threads the actual name or tuple environment, uses
the scan at its nested depth, and applies the tail hypothesis only
after the full prefix. Reads, individual child terms, and scope after
each binding remain hypotheses. The gate reads a tuple component
through a subsequent named binding.
`Conditional.fromBody` recovers the flattened rows and checker schedule
for each value conditional. A pending row can already have a result only
if the checker selected that block for type inference. `Prefix.past`
relates every completed result to the original block visit. The final
alternative can also run before any test. The gate exercises both orders,
an explicit annotation, and rejection without a seed. The schedule keeps
the actual sibling join for the separate layout proof.
`Schedule.layouts` proves that each completed branch and the final
alternative have the joined layout, including after coercion and
integer widening. The gate evaluates both sides of a Nat and Int join.
At statement `1de3fabd3`, `Conditional.rhsIf` still used a separate
induction on `BodyLayout.Conditions.Chain`. It now takes the original
`IfChain` from `BodyExpr.valueChainRun` and uses `IfChain.shared` and
`Chain.unique` (from `BodyReplayIf`) to identify its rows, stamps and
peeled terminal with the checked schedule. `Conditional.callableArms`
uses the same `BodyExpr.IfRows.translate` as constant assignments.
`Retained.read` gives the numeric layout before conversion to a term
read. `translateRow` and the nested callback use `RowChildren.terms`
to translate a test and block at their scheduled index. The independent
row assembly and alternative wrapper proofs are gone. No extra premise
enters `rhsIf` or the assignment theorem. The callable proof must show
that a vacant destination preserves the marker and advances the index
at the paid budget. Each nested else-if here costs two translation
steps and one scan depth.
On the three-row fixture, the literal `42` needs 8 fuel bare and 9
inside a final empty block. For `40 + 2` the minima are 10 and 12.
The ordinary expression receives `n - 1` fuel bare and `n - 3` wrapped.
`Conditional.closeWrites` recovers the joined type at every nested
span, including repeated spans. The gate checks ordinary replacement,
specialized first-write retention and rejection of both kinds of conflict.
The committed check supplies the unit and owner. A successful scan
rules out a conflict at the selected specialized slot. `Retained` still
requires transport of its type and conflict flag, or agreement with the
ordinary write when the join is ordinary. The mixed-table control shows
why the latter is separate. A specialized slot can hide an ordinary
conflict and return a different type. Children supply recursive terms
and absence of conversions at skipped wrappers.

Field projection has one provider. At statement `08668cd28` and
expression `fd2011adf`, `BodyExprProjection` is identical (blob
`e96119a86`). Whole-bodies `a875f065c` has tuple projections but
lacks the field inversion and record layouts. Both consumers import
`BodyExprProjection` directly.

* `Fields.rhsField` and the field case of `BodyStmtIntervals` use
  `BodyExpr.fieldRun` on the successful field body. It gives one
  receiver check, its struct declaration and `FieldEnd` for the
  result type. A stored hit preserves the state. Only a miss can
  resolve a getter and record its key. The interval proof consumes
  that state transition without requiring a tuple layout.
* Given visibility, the declaration and the receiver layout,
  `BodyExpr.storedLayout` adds the first stored index, slot and
  field layout on a hit. Its witnesses are types, field type, index
  in that order. The derived case uses `BodyExpr.recordTuple` for
  the same mapped types and `Fields.missingIndex` for the miss.

These applications add no checker or layout obligations and change
no expression proofs. The statement gate audits the providers directly.
`storedScan` uses the rejection of inherited resolutions to
recover the receiver scan. The gate checks a stored field with a derived
namesake, a fabricated resolution and the derived fallback.
`StmtReached.rhsCaches` splits the committed suffix at the initializer
result. The same split proves annotation replay and preserves the
receiver declaration through the call exit. `Fields.rhsField` derives
stored projection from that declaration, the surviving receiver type
and its recursive translation. The gate projects both slots of a
record written in reverse order, with and without a recorded conversion.
For derived fields, `RhsSuffix` also carries the resolution history.
`Fields.dispatch` recovers the recorded method at the member span,
the receiver scan and the invocation scan at the same budget.
`derivedTerm` uses the translated receiver in that application.
`Log.declareFields` follows registration through both loops over source
units and their declarations, then through each struct's methods.
`Log.registeredFields` preserves those rows to the final state.
`Fields.methodKey` uses the selected type registry to prove the translator
reconstructs the checker's key.

`StmtReached.rhsSlots` transports a nested `InsideValue` recording
through a non-call initializer in either kind of block. The action
probe leaves the state unchanged on this syntax. `Fields.receiver`
preserves the receiver through the optional method resolution write
and the field's own type writes. Both field cases now need only the
recursive translations, including method inlining for a derived field.
The gate checks receiver and field types after scope exit in ordinary
and specialized recordings, and rejects a shared expression span.
The gate registers `Box::extra` and `leaf::Box::extra` in the same run.
It also evaluates a derived field reading `self.n` in ordinary and
specialized contexts and rejects conflicting resolutions in both.
`checkedRhsForm` excludes `BodyLayout.NonValue` (including an `if`
without an `else`) and generic paths without a member. The other
non-leaves still need their value translation. When a recorded
target differs from the expectation and its layout disagrees, the
translation follows by excluding that writer under
[`Want.Outside`](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtIntervals.lean).
The preservation law now comes from `BodyQuant.wantFrame` on the
shared `CommittedInterval`. [`Want.outside`](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtAround.lean)
constructs the intervals for both the caller key and the ordinary fallback.
Each covers the prefix from empty tables and the suffix after the check.
[`Want.boundary`](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtBoundary.lean)
splits the successful schedule at the selected callable using the shared
recording rules. For a generated visit, `Want.generatedInput` uses
`BodyExpr.Registry.schedule` to recover the stamped impl from either queue.
`BodyExpr.Registry.entryInputs` and `BodyExpr.headerApart` separate its signature
from direct bodies even for Temporal and Fairness spellings. The same
signature support covers constant assignments.
`Want.resumeAt` recovers the sources and mode at the initializer exit
from the existing type-slot proof. The conversion itself may change
the observed destination.

[`Want.Window`](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtWindow.lean)
uses the successful statement heads to reach the annotation and any
negative action probe. A direct miss preserves the input state. A method
miss can check its receiver and force its implementation. A generic
miss can instantiate the type and force the implementation, but skips
the value arguments. The controls observe a conversion inside a receiver
and its absence when the same expression is a skipped argument.
For successful dispatch the control converts a receiver argument to Nat
and checks that the action resolution leaves the destination on that
argument alone. The suffix starts at the binding writes and continues
through the return and scope exit. `LocalRules.head` uses the committed
run with the shared `BlockCalls.statement` and `BlockCalls.binding` rules.
At the selected RHS only the children are disjoint, so `LocalRules.probe`
uses `Walks.actionCallAt` on the expression kind.

`BodyQuant.wantRules` supplies the schedule for each destination owner.
`Want.localRules` specializes `BodyExpr.Ordinary.intrinsic` to the active
job and to each declaration unit reached during a type check.
`Want.remaining` projects the action tail at `checkDepth - 1` with
`BlockCalls.actionTail`, using the same pattern rule as the statement
heads. This removes the recursive checker premises for the windows.
The gate puts an Int initializer between two Nat
conversions in value and action blocks under both owners. Aliasing either
neighbor to the middle span changes its destination and fails the source
occurrence check.

Leaves and literal trees need no interior interval. For literal sets
and maps, `LiteralTree.tables` protects the complete initializer check.
For unary operators, fields, tuple projections, indexing and ranges with
direct operands, `Want.separated` recovers disjoint child occurrences from
the selected source. `Want.DirectBody.interval` applies the shared `Direct.keeps`
frame to each operand, including a key that needs its own conversion.
`notOperandRun` identifies the child exit with the body exit on both the
Boolean and bit-vector paths. `Want.minusRun` also allows the signed
literal shortcut, which skips the magnitude. The gate checks both operators
for conversion writes and compares magnitude records with and without a
signed expectation. It also checks that a range key converted to a set of
Nat changes the parent's destination only in a fabricated span alias.

`Want.ScopedBody.walk` covers nested blocks, quantifiers and set,
sequence and map comprehensions. The window retains the child
occurrences and the active recording mode after the annotation and probe.
The shared scope and binder rules then preserve the destination up to
the outer stamp. The control checks a nested binding's Nat conversion at
that boundary for both owners, including the alias rejected by selection.

`Want.collectionWalk` follows the checker's tuple items, map rows and
sibling schedules. For sets and sequences, the seed runs before the
loop and its index reuses that result. The gate checks Nat conversions
at both children of each literal under both owners, with distinct spans
and with the last child sharing the parent's span. `Want.FramedBody.walk`
supplies these and the scoped intervals. It also applies
`Want.OperandBody.carries` to arbitrary unary operands, field receivers,
tuple projections, indices and range endpoints. Each child check carries
the active sources to the next check. The gate tests an index whose
sequence contains a block with a Nat conversion.

`Want.conditionalWalk` uses the shared `Walks.ifExprAt` rule. The gate
checks an inner Nat conversion and the nested branch stamp under a
supplied type and with a later branch chosen for inference.
`Want.membershipWalk` follows the committed `BodyQuant.ProbeOrder`.
For literal domains, the bit-vector case stops at the intrinsic stamp
and the integer case also checks the expected value. The gate checks
a conversion inside the element for both literal cases, the empty set
and a range checked before the element.

`Want.comparisonWalk` follows both sibling orders for equality,
inequality and `<=`. After the left operand runs first, the right
operand stops at the intrinsic stamp. When the right runs first, both
calls run the full expected-value check. The control pairs a nested
conversion with an integer literal or an empty set on either side.
`Want.chainWalk` uses the checked logical and arithmetic spines.
`Want.typedWalk` follows the initial and accumulated pairs for subtraction,
union, intersection and concatenation. The gate exercises both inferred
and supplied collection types. It checks all three operand stamps, the
nested conversion and the absence of a stamp at the flattened intermediate
node. `Want.pairedWalk` covers the ten numeric pairs. The gate places a
nested conversion in the fixed-width operand on each side of a literal.
`Want.binaryWalk` dispatches all 21 binary operators.

`Want.framed` exhausts the checker syntax and uses `checkedRhsForm`
to exclude non-values and generic paths without a member. `Want.below`
supplies the smaller checker calls to `pathReference` and `matchOperands`.
The gate reads a converted local at the end of a match arm under both owners.
For generic members, struct literals, calls and methods, the shared
operand rules use disjointness of the children. The initializer itself
owns the protected address. This closes the interior interval for every
successful non-leaf, so `RhsWork` requires only translation work.
The gate checks constructor resolution on an initial and cached generic
instance. It places the same nested Nat conversion inside a struct field,
a call argument and a method receiver. Each control checks both owners
and rejects a root that shares its nested conversion span.
[`Want.origin`](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtWant.lean)
separates a later write from a destination already visible at entry and
one introduced during the intrinsic body check. Only non-leaves can
have that last case. The checker-level replay control preserves a prior
conversion across a check with the original source type.

[`actionLetChildren`](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtChildren.lean)
restores the caller scope and constructs the draw from its checked
operands. `Picks.Expressions` supplies expression results at the actual
operand visits. [`Picks.count`](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtKeys.lean)
derives the bound from the source strategy and target evaluation.
Quoting preserves length. Symbolic choices and empty key lists need no
agreement. For nonempty keys the last value visit, freshness and
`Fuel.atType` supply all earlier picks.

[`Picks.observations`](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtChoices.lean)
reduces plain ranges to the two translated bounds. The upper child is
needed only after the lower bound evaluates. For exclusive intervals,
`Picks.exclusive` bounds the filtered set by removing the upper member,
or uses the literal predecessor when translation folded it.
`Picks.literalEnd` proves agreement for uncoerced Int literals, including
a direct negation of an integer literal. Folding requires both the
original endpoint and its predecessor to fit. The gate checks that
both inclusivity choices at 2^63 and negation of a 2^63 operand
preserve overflow, while negating 2^63 − 1 gives a single key.

For a plain set literal, `Picks.literalTranslation` derives the count
from the elements visited by `trListAt`. Each distinct target value
has a witness in the scanner's deduplicated list. Plain Bool and Int
literals and uncoerced atom reads need no expression hypothesis.
`Picks.atomElement` uses the resolution at the path span and applies
the reader's atom base to the recorded index. The gate checks ordinary
and instance records for a model constant, including a missing path
and a nonzero base. Repeated Bool keys produce one pick and distinct
Bool keys produce two.

[`Picks.constantTranslation`](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtConstants.lean)
reduces an uncoerced constant path to its initializer. The translator
clears the locals and receiver, excludes recursion and translates the
value at the recorded destination. The scanner reads the same value
unit and retains its count through the declaration check. The gate
evaluates an imported set containing two references to the same Bool
constant and checks that the caller alone cannot resolve them.
`Picks.initializerCount` uses the same deduplication proof one level
deeper for Int, Bool and atom sets. In both cases `Picks.scalarKeyElement`
follows chains of uncoerced scalar constants down to plain elements.
Each read consumes one observation step and switches to the initializer's
unit. The translator separately checks the whole constant stack for
cycles. The imported-set control follows two reads of B through C to
the same Bool and checks both the depth boundary and a blocked C.
`Picks.KeyChildren` still needs other initializers, endpoints and
elements, outer conversions and other key expressions.
`statementCases` composes these proofs with the inline and tail children.

[`invocations`](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtChildren.lean)
assembles the receiver, argument and block cases of a bound call.
[`Invoke.inputs`](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtInvoke.lean)
identifies the checker state after direct, generic or method setup, the
sequence of argument runs, their indexed scans and the callee's scan.
[`Invoke.bind`](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtBindArgs.lean)
pairs each run with its destination layout. The caller scope survives
both receiver paths and every parameter extension. The recursive
children still supply the receiver expression, each argument destination
and the callee body under the original continuation. The collision
control checks a second argument reading `take.p` after binding `p`.

[`pendingChildren`](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtFamily.lean)
now follows each conditional chain from the selected empty suffix.
[`Branches.Path`](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtBranches.lean)
keeps the checker depth fixed across siblings and consumes one visit
and one translation step per branch. The yes block restores the caller
scope while retaining its recording writes. A negative action probe can
reach the value case only in a final else. The gate shadows a Boolean
with an integer inside a then block and checks that the next guard sees
the outer binding or reports it missing.

[`Branches.negative`](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtTailCases.lean)
proves that both the scanner and translator decline action dispatch
after a negative final probe. A recorded function retains its signature
through the enclosing action and later visits. A built-in that skips
recording reserves the resolution span in the same source body.
Earlier guards, blocks, the receiver and arguments cannot supply that
target in either table. The control compares a function call with
`pool().is_empty()` in the final else of a two-guard chain.

[`Last.positive`](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtPending.lean)
follows the successful probe through the state compatibility check and
the step dependency recorded by the checker. The scanner and translator
select the same action. At the same source span the positive control
checks both lookups for `take()`.

[`Last.invoke`](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtPending.lean)
uses the remaining scanner depth at the final call. The action's
declared result and the caller's expected state have the same layout
by checker compatibility. `InlineScan.arity` and `Invoke.inputs` apply
to both bound and final calls. Each supplies the actual probe, the
ordered argument checks and the callee scan to the child proofs.
The gate inlines a range result into an Int tail after two guards,
checks the returned parameter, and rejects a Bool caller and a scan
that runs out of depth. Remaining children cover receiver, argument
and callee translations, conditions, nested blocks, final values and
the `any`, `random` and match cases.

[`Apart.ty`](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtApart.lean)
reduces a write in a let annotation to an expression check in a
range endpoint. It follows type arguments by induction on the
occurrence walk. Alias targets and instantiated fields run in
declaration scope. The gate checks that `read()` in an `Option`
range argument writes to the caller's specialized path span and
leaves the expression span and ordinary table untouched.

`Calls.Setup.ensure` excludes instance setup. A declaration checks
its signature outside the caller's specialized recording context.
The `Box<Int>` control forces an implementation with an imported
range bound. Its signature records the ordinary constant resolution,
queues the method and leaves the caller's specialized slot empty.

[Calls.probeChildren and Calls.builtinChildren](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtSilent.lean)
follow the two receiver runs separately. In the control for
`read().to_nat()`, the negative action probe already records
`read`. The expected-value check keeps it and leaves both member
lookups empty.

## Specialized resolution writes

[Log.blockBoundary](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtLogOwner.lean)
shows that the selected key has an empty specialized table on entry
and keeps its exit table through the rest of checking and lowering.
[Log.origin](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtResolution.lean)
therefore locates a specialized target inside the committed action
that reached this let. The other case requires a specialized miss
and an ordinary hit. The gate checks two owners writing different
targets at the same address and verifies that both survive.

## Resolution spans of value calls

[StmtReached.callSites](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtReads.lean)
locates the source function of the committed action in the caller's unit.
The checked prefix identifies the exact let. [Sites.separate](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtSites.lean)
uses the selected file's occurrence walk to reserve the member or callee
path resolution key. Earlier statements, the annotation, the receiver,
each argument and the remaining block cannot spend it again.

The gate runs `Some(read())` with the inner expression span equal to
the outer resolution span. The two roles coexist. Giving the inner
path that same resolution span puts `read` at the unwritten outer site
and the occurrence check rejects the collision.

This proves source separation. The remaining checker obligation is to
trace each effective resolution back to the syntax that wrote it,
including ordinary fallback in an instance.

## Calls that return without a dispatch write

[Calls.methodWrite](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtValue.lean)
follows the pure implementation fallback even for a receiver with no
definition key. A successful self call supplies the same signature
and resolution evidence as a named method. The remaining method case
carries the receiver check, the missing definition key, the argument
checks and the method return at the same post-state as the arguments.

For inferred `Some` and `Option::Some`, `Calls.directWrite` recovers a
single positional argument checked without an expected type at four
less fuel than the RHS. The callee returns the option of the argument
type in exactly the argument's post-state. The controls contrast a
user implementation on Int with a builtin on Int and test the same
qualified option call both with and without an expected option.

## Value calls in ordinary mode

`StmtPath.indexes` carries the committed visit's ordinary mode through
the checked prefix. The annotation and negative action probe preserve
it. `Calls.ordinaryScalar` therefore rules out the static-only branch
for both `Rational` constructors. The same spelling `Rational::from_int`
selects a Boolean function with a recorded resolution in ordinary mode
and the intrinsic with no resolution in static mode in the gate control.

## Checkpoint 10, annotation agreement

[Annotation.checked](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtSubst.lean)
derives `Scoped` for every successful `Check.tyAt` run by strong induction
on checker fuel. The path proof recovers the single identifier after
import resolution. It follows substitution, generic lookup, foreign
lookup and local builtin precedence, using successful arity checks to
recover the children. Tuples and generic arguments use the same
left-to-right replay proof. Each instance lookup recovers the id or
alias result cached under the resolved key and checked argument list.

[StmtReached.annotation](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtReads.lean)
now derives the annotation equation from the selected suffix and the
scanner's replay. This discharges `LetLookups.declaration`. The
`genericShadowsScalar` control now proves that a hit with no substitution
takes the generic branch. A generic `Bool` requiring one parameter
rejects a bare use and resolves `Bool<T>` using the substituted argument.

## Checkpoint 9, instance retention and Result

`Log.instanceRun` and `Log.resultRun` recover the returned type at
the exact instance key. For a struct or variant the checker reserves
the id before checking the fields. For a generic alias the checker
writes the key after elaborating the target. `Log.Progress.insert`
uses the initial miss to preserve every lookup from before this call,
even when elaboration allocates more types.

`Annotation.Caches` carries both the alias and instance lookups through
the checked suffix and into replay. The `Result` case of `Scoped.agree`
compares both type arguments, then reuses the original allocation.
The gate instantiates an alias to a struct and then a variant with
different arguments. Their fields allocate two distinct `Result` types.
The check recovers five cache entries and four nominal ids, then
replays the alias at one fuel.

## Checkpoint 8, declared types and alias cache preservation

`Annotation.namedReplay` proves that a successful lookup of a declared
type or alias repeats at any positive depth once its post-state tables
extend to the replay state. The alias proof uses the cache entry filled
by that very lookup. The control checks a two-link alias to the range-keyed
map below. At depth one the cold read fails and the cached read succeeds.

[StmtReached.annotationTables](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtReads.lean)
derives that extension for each ordinary let annotation. The proof
uses the selected invocation's exact Boolean or action signature, then
follows the checked suffix to the block exit. An action's negative
probe, RHS and ordered binding writes are part of that same run.
The remaining visits and model lowering preserve filled entries.

[Annotation.declaredAgree](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtSubst.lean)
uses the result for unqualified declarations after checking substitution
and builtin precedence. For tuples and maps the induction carries a
component's writes through the remaining original components and
the earlier replayed components. The gate checks a map whose key
fills an alias also used in the nested value type.

`Annotation.importedAgree` uses the resolved unit's prefix, including
when the local unit declares the same final identifier. `traitAgree`
recovers the selected implementation from each successful check and
identifies its key in the shared implementation table. Both use
`namedAgree`. When there is no declaration, a successful static scalar
fallback determines the type by spelling alone. The gate keeps local
`T` and imported `lib::T` distinct, rejects a missing selection and
checks both a selected alias and a scalar implementation.

`Annotation.localPathRun` reduces paths back to the caller's own unit
to the unqualified check. The control for `lib::back::T` returns a
substituted `Nat` at one fuel despite competing aliases in both units.

## Checkpoint 7, lookup-dependent annotations

[StmtPath.indexes](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtReads.lean)
ties the selected visit to the final unit, constant, type, generic and
implementation tables. Registration may change these tables. The
checker induction preserves them from the committed block through
both queues and model lowering. `StmtReached.declaration` combines
this with the caller unit, substitution and receiver at each suffix.

[Annotation.boundAgree](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtSubst.lean)
proves range replay for arbitrary endpoints. It compares each key in
the state that returned it and transports the environment through the
lower check before comparing the upper key. The gate checks an imported
constant on fresh and cached runs with an exclusive upper bound.

The same induction covers fixed-width integers and the builtin
`Set`, `Seq`, `Option` and `Map` paths when no generic declaration
takes precedence. `Annotation.mapRun` recovers the intermediate
checker state between key and value. The gate nests all three unary
constructors around `u16` in a map whose key checks the imported range.

## Checkpoint 6, expression slots at committed visits (ICR #6)

[StmtReached.positive](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtReads.lean)
derives bound-action dispatch without a lookup premise. The checker
induction in `Log.step` tracks resolution writes separately from expression
types. A specialized table keeps its first entry. An ordinary write can
replace an entry, but a change of target sets a permanent conflict bit.
`Log.sameVisit` uses declaration preservation and the occurrence budget
of the body tail to exclude a second visit under the same key.
`Log.noShadow` then rules out a specialized entry masking an ordinary
write. `Log.atHead` follows the actual suffix, both queues and model
lowering to the final state. Scanner clearance applies to the table
that supplies the read. The same history proves `fxOps` stays empty.
The gate exercises repeated writes, a target changed and restored,
and a conflicting instance write with ordinary fallback available.

[Annotation.same](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtAnnotation.lean)
proves that two successful checks of a tuple of any depth or a range
with literal endpoints agree when no component needs lookup. The runs
may have different budgets, caches and substitutions. Both fresh and
cached writes return the requested endpoint key, including when the
exclusive upper bound cannot be decremented in place.

[Annotation.Scoped.agree](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtSubst.lean)
extends replay to substituted names, `Self`, `Bool`, `Int`, `Nat` and
tuples mixing these with closed annotations. `StmtPath.typeScope`
follows the committed substitution and receiver through every checked
prefix. `StmtReached.declaration` identifies them in the scanner's replay.
Substitution wins even over `Self`. Scalar rules require the generic
indexes to miss in the shared context. The remaining paths at that checkpoint
included trait selection and declared names.
The gate checks shadowing and replays nested ranges and a mixed tuple
at different budgets.

[StmtReached.valueWrites](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtReads.lean)
locates the checked RHS after a negative action probe. The scan rules
out a draw. Determinism identifies the annotation, probe and ordered
pattern writes in the committed head. `StmtReached.valueSignature`
then preserves a function signature from the state after the RHS
through those writes, the suffix and later visits.

[Calls.callWrite](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtValue.lean)
recovers the earlier signature read and the actual resolution write
for ordinary direct calls, generic members and methods with a named
receiver type. `StmtReached.valueDispatch` transports the signature
through argument checks and both recording wrappers. A constructor
resolution cannot become a function target at a clean site.
`Calls.notVeto` rules out inherited targets on `maps`, `enabled` and
`steps_to`. `letLookups` now excludes inherited action targets
when a write may be skipped. The affected sites are inferred `Some` or
`Option::Some` and methods that return directly after
checking builtin arguments. The gate checks an ordinary function write
and an inferred `Some` with no write.

[BodyStmtMode](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtMode.lean)
derives preservation of the caller key from the checker slot induction.
It chooses a fresh unit beyond all recorded clashes and a monomorphic
address. The current unit differs, and each declaration home has no
monomorphic owner. This makes the slot proof applicable to arbitrary
syntax. Only its mode equality is used. Both action probe outcomes,
ordinary RHS checks, draws and guards now carry the original caller
without an owner premise from a child or lookup law.

The ICR #7 controls check that a nested tuple let shadows a Boolean
named `Wrap` with a variant. The suffix reads the new variant, and a
guard on the same path tests constructor zero without rebinding it.
Both ordinary and action-result translations also check empty tuple
aliases, including the action-only `(step)` slot.

The graph control checks a negative method probe that records the
receiver before the RHS. A second let calls a pure function and binds
its result for a guard. The control checks the signature immediately
after the call and after the run, and follows an annotated predicate
let through its pattern to the Boolean tail.

**Why a separate proof is needed.** At `56d809b3` the shared
[checker effects](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/CheckerEffects.lean)
preserve the mode bits and declaration tables. Even with a successful
site check they cannot transport the raw type of an earlier expression.
The counterexample below concerns that projection. The selected graph
itself checks and keeps its original type.

**Reproducer.** [`slotReplay`](../../formal/Pipeline/scripts/WholeBodyStmtTest.lean)
proves in Lean that checking `7` at unit 0, span `[608,609)`, with
no expected type records `Int`. Checking the same literal again with
expected type `Nat` satisfies `Pass.Progress true` and leaves
`BodyLimits.site` successful, yet the effective read is now `Nat`.
[`expectedV`](../../formal/Surface/Surface/Check/Expr.lean#L210)
compares the old value with the intrinsic `Int` before narrowing the
literal in place. The predecessor matches, so no conflict is recorded.

The [graph control](../../formal/Pipeline/scripts/WholeBodyLimitsTest.lean#L60)
in `experimental-whole-batch` separates the two ways to repeat that check.

* In `State::next`, the scrutinee of `require let 7 = 7` keeps `Int`
  through the return of `self`, including with a later `let x: Nat = 7`
  at a different span.
* Reusing the scrutinee span for the let RHS changes the guard read to
  `Nat`. The checker and site check succeed. Selection rejects the
  duplicate expression key with `SiteConflict`.
* With just the guard in the source, appending the extra check **after**
  the run changes the read to `Nat` while `roots` and `scan` both succeed.
  Running the checker from `recordingStart` recovers `Int`, excluding
  this altered final state by `CommittedEntry.recorded`.

[BodyHistory.committedExpressionSlot](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodySlotCommitted.lean)
uses the completed history, selection and actual `At` visit of a requested
block. Its signature keeps the scan premise. Selection already gives the
source separation needed here. The ordered `Suffixes` lead to
the `exprAt` equation in `Head.value`, `Head.step` with
`Introduced.value`, `Head.matching` or the predicate's `Suffixes.value`.
The post-state `u` has the visit's unit. At the expression span the proof
distinguishes two cases.

* For an instance or synthetic write, `u.within` is the visit key,
  its `monoClash` bit is clear and the final effective read equals
  the post-check `monoTy` slot.
* For an ordinary write, the final effective read equals the
  post-check `tyAt` slot, including the precedence of instance reads.

The [slot proof](whole-bodies.md#expression-slots-at-committed-statements-icr-6)
uses the state **after** `expectedV` so the literal can narrow during
its own check. The committed graph controls exercise ordinary and
specialized writes, a negative action probe, separate units, distinct
end offsets and a later instance visit.

**Impact.** `StmtReached.survives` supplies [`TypeWrite.Survives`](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtTypes.lean)
at all three reads. `StmtReached.rhsSlot`, `guardStorage` and `resultStorage`
replace the three family assumptions. Uncoerced guards get exact type
equality. Selection, limits, judgments and checker behavior are unchanged.

## Checkpoint 5, tuple children and lookup agreement

[TupleLet.binding](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtTuple.lean)
derives the two tuple children from `Check.letPatternAt`. The bound
case keeps the step alias across an arbitrary extension preserving
live names. For ordinary lets the recorded type must be compatible
with the coerced result. Layout equality alone loses tuple structure,
since `Front.tupTy [t] = t`.

[Guard.lookupAgreement](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtTable.lean)
equates `Cx.lookupCtor` with the checker query in the caller's unit
for every path, including misses and ambiguous names. The direct
singleton lookup agrees with the checker's expected-type precedence.
`Guard.tableOfResolution` then recovers the scanner fields and the
translator's payload at the checked index for options and variants.

[Guard.Prefix.resolve](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtPrefix.lean)
transports a successful resolution from an earlier state using the
committed constructor tables. It follows imports, expected-type precedence,
global keys, generic owners, ordinary type names and aliases.
[Guard.Prefixes.lookups](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtAgreement.lean)
follows the checked siblings in order. The scan and
`StmtPath.guardDepth` rule out a resolution failure caused by zero
checker fuel at a nested binding. Both statement compositions now use
`constructorReads` to derive `ConstructorsAt`.

[Calls.probeWrite](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtProbe.lean)
inverts a successful action probe for methods, direct calls and generic
members. `Calls.written` proves the immediate resolution write, including
the conflict bit when an earlier instance write wins. `Calls.keyRead`
extracts the scanner's actual lookup and clearance of that bit.
`Calls.declarationAt` uses a committed visit to recover the declaration
and its kind from the final signature. The two branches in
[BodyStmtReads](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtReads.lean)
now derive the scanner key and `calledAction`, including the receiver
and arguments. `dispatchSites` and `dispatchConflict` check ordinary
fallback, instance precedence and rejection after a conflicting write.

[Calls.blockSignature](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtSignatures.lean)
preserves the signature read inside the committed action. At setup,
every signature has a paired declaration, including pending instances.
Checker growth retains these pairs and supplies each new one. Queue
pops keep them intact. Selection gives uniqueness of the final log,
hence of every earlier log. `StmtReached.boundSignature` applies this at
the probe between receiver setup and argument checks. It follows the
step edge, ordered binding writes and the remaining statements. The
bound call no longer assumes a final signature. `changedResult` accepts
a resolution write and excludes replacing only the tuple result by Bool.

[TypeWrite.agreement](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtTypes.lean)
follows the intrinsic check and the expected-type check. The first
writes the intrinsic type. The second can replace it for a nonnegative
literal narrowing to Nat. For a tuple variable the destination goes
into the coercion table and the projections retain their original
types. Both paths give compatibility, and a check without an expected
type gives equality. `StmtReached.rawCompatible`, `GuardStorage.read`
and `ResultStorage.read` apply this to the RHS, scrutinee and predicate
tail. `tailRecording` follows each preceding binding.

The recording property `TypeWrite.Survives` concerns the
actual slot after the check. In instance and synthetic bodies it requires
the caller's key and no conflict there. The final lookup must still
return the value of this slot. The gate checks both coercions in ordinary
and instance recordings, and rejects a conflicting instance type.

### Interface change request #5, constructor tables at committed prefixes

Round 20 (`8b070ee1`, reviewed) implements the requested lemma.
[BodyHistory.committedConstructorTables](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtCommitted.lean)
uses the actual action occurrence, earlier statements, scrutinee check
and checked siblings. Both statement compositions derive `ConstructorFacts`
from selection and the committed visit. `changedGlobal` proves that the
two states below violate the required table preservation.

**Reproducer.** [`effectAlone`](../../formal/Pipeline/scripts/WholeBodyStmtTest.lean)
exhibits two states that satisfy `BodyHistory.Pass.Effect true`.
They have identical units, type declarations, names, callables, pending
jobs, mode and resolved input. Both contain variant 1 with tags A and B.
Only the second registers the global key `"leaf::A" ↦ [(1,0)]`.

At depth 10, `Check.patternAt` checks `Some(leaf::A)` on
`Option<leaf::V>` in the first state. The child is a single lower-case
identifier containing `::`. It misses and binds the full name. In the
second state the same child selects tag zero. Lean proves that
`Guard.Lookups` fails for this pair. This refutes transport from the
[effect projection](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/CheckerEffects.lean)
alone. Whether the two states occur in one successful model check is
a separate proposition. No failing graph is claimed.

**Preserved observations.** `Guard.ShortTables` and `Guard.Prefix`
relate a probe at checked type `t` to the final state.

* The caller's unit is in range. Units, names, generic declarations and
  the global constructor registry agree. The final opaque type list is empty.
* The variant rows and generic owner at `t` survive. A singleton global
  hit for this type names an existing row. Later allocations are allowed.
* A successful alias lookup returning `t` preserves lexical scope. Replaying
  that lookup in the final caller unit returns `t` with the same rows.

The proof needs the actual declaration pass and the intervening checker
calls. [`declarationPreservation`](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/CheckerLemmas.lean)
covers callable signatures and items. `resolvedInputStability` covers
units, model and plain substitutions. Neither supplies the registry.

The positive controls `importedLookups` and `nestedLookups`
cover both spellings of the imported name after an unrelated allocation
and the nested option guard. The let, scrutinee and result recording
laws remain separate obligations.

## Checkpoint 4, interface change request #4 for #440 (accepted)

Round 16 (`43fd9ebc`) shares `Cx.lookupCtor` between the scanner and
translator. On an imported `leaf::V = A | B`, the checker resolves
both `["leaf::A"]` and `["leaf","A"]` to constructor zero. At `cf613612`
the first positional guard passed selection and scanning but failed
`stepActOf` with `translator: pattern: unknown constructor`. The second
translated. Both now translate on the same two-segment scrutinee.

[`leafTable` and `leafGuard`](../../formal/Pipeline/scripts/WholeBodyStmtTest.lean)
prove the table equation and apply the guard induction to both spellings.
The single identifier uses the global key intact. The two segments enter
the imported unit. [The graph controls](../../formal/Pipeline/scripts/WholeBodyLimitsTest.lean)
also test bare guards against both tags. The remaining general lookup
law compares a checker prefix with the final recorded table.

## Checkpoint 4, interface change request #3 for #440 (accepted)

Round 14 (`8a091b6a`) implements the path-text repair below. The graph
controls in `WholeBodyLimitsTest` now read the binding in the suffix
in all three cases and reject an unresolved qualified path.
`guardName` proves the binding equation for both short path shapes.
`missingState` proves that checking refutability preserves the exact
post-pattern state.

Before that repair, `ActionChildren.matching` was false for a guard with a zero-segment
path inside `Some`. Reproduced on round 12 (`899e6965`) and after the
equality update (`6a7c77c6`). The graph contract admits this path.
The failure occurs with 997 units remaining.

### Selected action and controls

Use [the round 12 fixtures](../../formal/Pipeline/scripts/WholeBodyLimitsTest.lean#L56)
in `WholeBodyLimits`. This gives `next(self)` a binding
`let x: Option<Bool> = None;`, a single refutable guard and the tail `self`.

```lean
private def pathGuard (p : Path) : Graph :=
  let pat := Pattern.mk (.positional (path "Some" 17019) [.mk (.path p) p.span]) ⟨17019,17026⟩
  guardedNext 0 optionBool [.requireLet pat (ref "x" 17050) ⟨17002,17052⟩]
```

With `sp := Span.mk 17024 17025`, the three inputs below all passed
`Check.checkModel g "demo" true`, `roots`, `entryAt`, `stateOf` and `scan`.
The recorded scrutinee at `(0,17050,17051)` resolves to local `x` with
type `Option<Bool>` in `State::next`.

| Argument to `pathGuard` | `stepActOf` on the selected next action |
| --- | --- |
| `path "y" 17024` | Success |
| `⟨[⟨"",sp⟩],sp⟩` | Success |
| `⟨[],sp⟩` | `translator: pattern: unknown constructor` |

[The checker](../../formal/Surface/Surface/Check/Expr.lean#L2554) binds
`Check.pathText p` on a Boolean when the segment count is zero. In the
executable check, `List.getLast!` emits a panic and evaluation continues
with the default identifier. The outer `Some` leaves `None` uncovered,
so the guard passes `Check.missing`. These kernel checks establish the
disagreement independently of the panic fallback in the executable.

```lean
import Pipeline.Surface.Tr.Whole.Records.BodyLimits
import Pipeline.Surface.Tr.Pattern
namespace EmptyGuard
open Surface Pipeline.Surface.Tr Pipeline.Surface.Tr.Fragment.Whole.Records TypedTLA

private def child : Pattern := .mk (.path ⟨[],⟨17024,17025⟩⟩) ⟨17024,17025⟩

theorem childBinding (d : Nat) (a : Check.St) :
    (Check.patternAt (d+1) child .bool none).run a =
      ((Check.bind "" .bool) *> pure Check.IPat.bind).run a := by
  rw [Check.patternAt.eq_def]
  rfl

theorem childScan (n : Nat) (c : Cx) :
    BodyLimits.pattern c false (n+1) .bool child = .ok () := by
  rw [BodyLimits.pattern.eq_def]
  rfl

theorem childRejected (n : Nat) (c : Cx) (Φ : FnTyEnv) (v : Open Φ .bool) :
    matchPat (n+1) c child .bool .bool v = .error "translator: pattern: unknown constructor" := by
  rw [matchPat.eq_def]
  rfl

def pat : Pattern := .mk (.positional
  ⟨[⟨"Some",⟨17019,17023⟩⟩],⟨17019,17023⟩⟩ [child]) ⟨17019,17026⟩

theorem wholeRejected (c : Cx) (Φ : FnTyEnv) (v : Open Φ (.sum .bool .bool)) :
    matchPat 997 c.deeper pat (.option .bool) (.sum .bool .bool) v =
      .error "translator: pattern: unknown constructor" := by rfl

end EmptyGuard
```

### Proposed change and impact

Have #440 handle the zero-segment, non-constructor case of
[`matchPat`](../../formal/Pipeline/Pipeline/Surface/Tr/Pattern.lean#L118)
as a binding of `Check.pathText p`, with the same let and context update
as the singleton case. Use `getLast?` in the checker for the uppercase
test so the native run needs no panic fallback. Preserve qualified
constructor lookup and rejection of unresolved multi-segment paths.
This keeps selection, the graph contract and fuel unchanged. Check the
three cases above and reuse the empty name in the suffix to verify scope.

If this shape is outside the intended translation coverage, a reviewed
`BodyLimit` at the zero-segment match path would also expose the failure
before translation. It must distinguish `[]` from a singleton whose text
is empty. Adding a nonempty-path premise to the statement family would
leave a selected action uncovered.

## Checkpoint 4, limits change request #2 (accepted)

The original counterexample to `ActionChildren.matching` used a selected
`next(self)` with `let x: Option<Option<Bool>> = None;`, 992 separate
`require true;` guards, then `require let Some(None) = x;` and `self`.
Checking, selection and the round 11 scan all succeed. Five units remain.
Translation reaches `matchPat 2` on `None`, then `payload 1` and
`subPats 0`, which fails with `exhausted`. Removing one guard leaves
six units and the same action translates.

[BodyStmtPattern](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtPattern.lean)
proves the three-unit minimum for a resolved fieldless constructor.
`bareConstructorScanned` derives that budget from the actual scan,
using the source unit and the same scoped lookup as translation. A
readable sum then gives a condition and no lets.
`WholeBodyStmtTest` runs both translations and evaluates the condition
at six. Round 12 (`899e6965`) charges the empty payload traversal. The
five-unit case now reports `bodyFuel` at the inner constructor. The
six-unit case still scans and translates. The separate empty-path fix is recorded above.

## Checkpoint 4 annotation reads

Round 11 (`722eabb7`) closes the limit gap below. The scanner compares
the declaration-scope annotation with replay, including bare `Self`.
[BodyStmtReads](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtReads.lean)
projects that comparison for predicates and ordinary action lets.
A bound action instead exposes the selected key and the successful
`annNoNat` check. Agreement with the original checker prefix is a
separate lookup law. The direct and bound generic controls run in
`WholeBodyLimitsTest`.

## Checkpoint 4 interface change request for #440 (accepted)

At `b1d187a7` (whole-bodies `5fe8f019`), a successful recording check,
selection and scan still allow an action translation to fail. A generic
parameter shadows a module alias of the same name. Both resolutions
succeed, but they give different types.

### Reproducer and control

Use the [graph helpers](../../formal/Pipeline/scripts/WholeBodyLimitsTest.lean#L12)
in `WholeBodyLimits`. The model is `demo`, with `State { x: Int }`,
identity next and no predicates. The initializer either names
`G::<Bool>::make` directly or uses `State::init` with a bound call to it.
In both forms the body of `make` is `let a: T = true; State { x: 1 }`.

```lean
private def annotationGraph (outer : String) (direct : Bool) : Graph :=
  let alias := Item.type ⟨ident "T" 375, [], .alias (ty outer 379), ⟨370,385⟩⟩
  let head := Stmt.let_ (.mk (.path (path "a" 442)) ⟨442,443⟩) (some (ty "T" 445))
    (.mk (.bool true) ⟨449,453⟩) ⟨438,454⟩
  let make : FnItem := ⟨false, .action, ident "make" 420, none, [], ty "State" 430,
    .mk [head] (.mk (.struct (path "State" 460) [] [(ident "x" 469, some (.mk (.int 1) ⟨472,473⟩))]
      none) ⟨460,475⟩) ⟨437,477⟩, ⟨413,477⟩, []⟩
  let setting := ModelEntry.set (ident "init" 232)
    (.mk (.genericPath (path "G" 240) [ty "Bool" 244] (some (ident "make" 251))) ⟨240,255⟩) ⟨232,256⟩
  let fn := Expr.mk (.genericPath (path "G" 113) [ty "Bool" 117] (some (ident "make" 124))) ⟨113,128⟩
  let call := Stmt.let_ (.mk (.path (path "v" 106)) ⟨106,107⟩) none
    (.mk (.call fn []) ⟨113,130⟩) ⟨102,131⟩
  let body : Block := .mk [call] (ref "v" 134) ⟨99,174⟩
  graph (ty "Int" 45) (some (.mk (.int 1) ⟨115,116⟩)) [
    .struct ⟨ident "G" 350,[ident "T" 352],[⟨ident "a" 357,ty "T" 360,⟨357,361⟩⟩],[],⟨343,363⟩⟩,
    alias,
    .impl { ty := ident "G" 400, typeParams := [ident "T" 397], traitPath := none, traitArgs := [],
            tyArgs := [ty "T" 402], span := ⟨392,480⟩, items := [make] }]
    (initBody := if direct then none else some body)
    (initial := if direct then setting else entry "init" 232)
```

A focused Lean run through `lane_lean.py` checked all four combinations.
`Check.checkModel g "demo" true`, `roots`, `scan`, the committed entry,
the head check and `stateOf` succeeded in each. The effect list was empty.

| Module alias | Initial root | Checked annotation | Replayed annotation | `stepActOf` |
| --- | --- | --- | --- | --- |
| `T = Bool` | `G<Bool>::make` | Bool | Bool | success |
| `T = Nat` | `G<Bool>::make` | Bool | Nat | wrong type |
| `T = Bool` | `State::init` | Bool | Bool | success |
| `T = Nat` | `State::init` | Bool | Nat | wrong type |

### Failed obligations

At `BodyEntry.entryAt st "G<Bool>::make" (.graph g "demo")` recording is
on. After `Check.enter`, `tySubst.lookup "T" = some .bool`.
[The checker](../../formal/Surface/Surface/Check/Expr.lean#L313) uses that
substitution at `445..446`. The recorded RHS at `449..453` is also Bool.
The final state has no substitution for `T`.
[The scan](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyLimits.lean#L230)
rechecks the annotation with only the unit restored. It accepts the
successful lookup of the outer alias. [`Cx.letAnnotation`](../../formal/Pipeline/Pipeline/Surface/Tr/Expr.lean#L171)
does the same.

* Directly, [`StepReads.value`](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmt.lean#L906)
  needs `Replay` at `some .bool` but gets `.ok (some .nat)`.
  [`trLetValue 998`](../../formal/Pipeline/Pipeline/Surface/Tr/Expr.lean#L637)
  then asks for an integer term for `true`.
* In the ordinary initializer, `calledAction` resolves the bound call to
  `G<Bool>::make` with no receiver or arguments. [`InlineChild`](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmt.lean#L806)
  in `StepChild.bound` fails even for `Out.top S`, which accepts every
  term at the state layout `S`. With the empty environment, `inlineA 998`
  and the enclosing `stepActOf` both return
  `translator: an expression has the wrong type`.

### Requested change and impact

Implement the [existing AnnotationScope comparison](whole-bodies.md#closed-limits)
in the shared scan. Recover the checked annotation at the same occurrence
under the callable's substitution and `Self` context. Compare it with the
unit-only replay, including the existing bare struct `Self` recovery.
Report `annotationScope` at the annotation for failed or disagreeing replay.
Use the annotation itself because coercion can change the RHS type.

The two Nat cases should then stop at `G<Bool>::make`, unit 0, `445..446`.
Both Bool cases should remain covered. This affects ordinary annotated
lets in root and inlined bodies and the scan-to-replay proof. It needs
no new limit tag or restriction on graph names. The committed entry and
checker correspondence hold in the reproducer. No interface or scanner
change is made here.

## Enumeration

[Syntax](../../formal/Surface/Surface/Syntax.lean#L102) has one block
constructor, `mk stmts tail span`, and three statement constructors.
Both inductions eliminate `Stmt` without a default case. The following
rows split them by the [checker](../../formal/Surface/Surface/Check/Expr.lean#L2088).
Every row is handled by the inductions. The remaining read equations are
explicit premises of the theorems. There are no admissions in the module.

| Checker branch | Translation step or rejection |
| --- | --- |
| `blockAt`, empty list | `valueNil` passes the checked tail term through unchanged. |
| `blockAt`, `let_`, single name without annotation | `valueName` consumes the expression child before extending the environment. |
| `blockAt`, `let_`, annotated name | `letTerm` uses annotation replay and the value or destination child. `annotatedTail` reaches the empty suffix. |
| `blockAt`, `let_`, wildcard or tuple | `valuePattern` consumes the pattern child, wraps its lets in order and checks the suffix at the tail layout. |
| `blockAt`, `require` | Impossible by `valuesInduction`. |
| `blockAt`, `requireLet` | Impossible by `valuesInduction`. |
| [stepBlockAt](../../formal/Surface/Surface/Check/Expr.lean#L2680), empty list | `actionNil` preserves the tail at the same continuation. |
| `stepStmtAt`, `let_`, `one_of(maps(d,r))` | `stepDraw` supplies the suffix to the maps child under the pick temporaries or directly for symbolic keys. |
| `stepStmtAt`, `let_`, other `one_of` | `stepDraw` binds the element of the translated set. `binaryDraw` checks a two-argument call other than `maps`. |
| `stepStmtAt`, `let_`, bound action with a path | `stepBound` supplies the callee with the continuation under the result binding. |
| `stepStmtAt`, `let_`, bound action without a path | `stepBound` binds the step tuple and `wrapAction` introduces the ordered pattern bindings. |
| `stepStmtAt`, `let_`, ordinary value with a simple name | `stepName` uses the negative action lookup, translates the RHS and binds the name. |
| `stepStmtAt`, `let_`, other ordinary pattern | `stepPattern` consumes the pattern child and wraps the bindings in order. |
| `stepStmtAt`, `require` | `guardRun` recovers the Boolean check and its post-state. `guardCons` guards the translated suffix. |
| `stepStmtAt`, `requireLet` | `stepMatch` guards the suffix with the pattern condition. Only that suffix receives the bindings. |

`blockRun` retains the loss of literal status for nonempty value blocks.
`stepBlockRun` keeps the action scope around the whole loop. `stepsCons`
and `valuesCons` recover each intermediate checker state. The folds keep
checker depth constant and quantify over independent translation fuel.

## Tail and branch boundaries

* [stepBranchAt and stepAt](../../formal/Surface/Surface/Check/Expr.lean#L2799)
  dispatch a block or another step. `actionBlock` and `valueBlock` lift block
  results. `actionIf` preserves both guards in order. `valueIf` uses the
  recorded join type. The checker flattens else-if chains and rejects a
  missing else in both modes. [BodyStmtChain](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtChain.lean)
  extracts each checked condition and block in order for actions.
  [BodyStmtAction](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtAction.lean)
  combines their child translations. The value loop still has to account
  for the checker’s sibling type inference.
* There is no assignment or early-return statement. Each branch returns
  its tail. A field update uses `ExprKind.struct` with a base. For init
  and next, `returnStruct` passes the result to the continuation and
  `stateResult` discharges the top return. The record child must still
  derive the row for construction, variable spread or computed spread.
  `returnSelf` proves the receiver leaf directly.
* `directRun` and `directReturn` cover ordinary state returns, including
  `self`, records and spread. `stepReturn` takes a set and a value block
  for `random`, a `trAny` child for `any` or a `trMatchA` child for a
  match. A tail call uses `InlineChild` on a positive action lookup
  and a state term on a negative lookup. No leaf assumes `trA` for
  its own step. `tailValueCall` checks the negative case and
  `noQuantifiedGuardStep` excludes Boolean `all` and `exists_`.

## Open lookup laws, round 8

`ValueReads`, `StepReads` and `matchRead` state the outstanding local
lookup obligations. The checker returns an effective type after coercion.
`PatternRead` asks for the recorded type with the same layout, allowing
the source types to differ. The maps and pattern children still need
their own lookup laws in the mutual proof.

* **Annotation replay.** Compare `Check.tyAt` at the original site with
  `Cx.letAnnotation` for ordinary lets and `Cx.annTy` for bound actions
  and choices. A bare `Self` in an ordinary let needs the recorded RHS
  struct owner. Otherwise establish agreement or `AnnotationScope`.
  A cache hit in `aliasTys` or `constTys` must agree with fresh resolution
  under the applicable substitution in the declaration unit. Reusing a
  name alone does not establish this.
* **Constant bound owner and range equality.** For each constant endpoint
  recover its defining unit and declaration through imports. Equality of
  range types must preserve both effective bounds, including the exclusive
  upper adjustment. This matters for annotation replay, state layouts
  and the closed-key strategy of `one_of(maps(...))`.
* **Action resolution and signature.** Relate the checker probe after the
  annotation to `calledAction` and `actionOf` in the effective instance.
  Preserve negative results for ordinary values and the return layout for
  bound names and tuples.
* **Expression and pattern lookup.** Recover effective type, resolution,
  pattern and coercion writes independently, including fallback reads.
  The set element, scrutinee, pattern bindings, tail type and branch join
  each need their own site. The `plain` premises on `returnSelf`,
  `valueBlock` and `valueIf` still need local absence of a coercion or
  the separate conversion case. Record children need field owner and
  layout agreement for explicit and inherited fields.

## Deriving statement visits

[BodyHistory](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyHistory.lean)
starts from `Check.checkModel g model true = .ok st`.
`checkedHistory` factors the resolved recording input, the run and the
final effects update. A successful check cannot have collected any
errors in either pass. The proof follows the ordinary unit and item
loops, the first pending instance queue, model lowering and the second
queue. Each visit records the state on both sides of its actual check.
A failed body whose writes were rolled back cannot supply a visit.

[BodyVisits](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyVisits.lean)
uses the position in that schedule, including for repeated keys.
`checkedAt` splits the actual signature lookup. It produces a successful
function or action block whenever the signature has a body.
`At.installed` derives the receiver and parameter scope in checker
order. `atUnique` fixes the full state at each position.
`checkedEntries` proves the graph-indexed `CommittedEntry` for the first
dispatch of each key. `entryUnique` and `noOtherReplay` use the same
recording input on both sides. The expression and statement families
can import [BodyEntry](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyEntry.lean)
for the common entry and scope definitions. `initScope` proves the empty
scope. `stateScope` uses the checked state layout and target state
variable for a receiver or a single named parameter.

[BodyProvenance](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyProvenance.lean)
proves `checkedStatements` from the successful recording check alone.
For every dispatched body it derives the scope brackets, each checked
head, every suffix through the empty suffix and the tail check. The
checker depth, expected return type, result and final state stay fixed
across a suffix transition. A matching guard retains its actual pattern
result and the successful refutability check. `predicateResult` recovers
the Boolean result of a predicate from the checker itself.

[BodyBindings](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyBindings.lean)
derives the typed writes for ordinary and action lets. A negative
action probe can change the state. A positive probe records an edge
and may install a step slot. The dedicated choice case retains the
set check and element type. `patternTrace` proves the order of nested
tuple slots and source names. `patternVisible` identifies the last
write even when the name is also a slot spelling. Given a successful
binding translation, `valueReads` and `actionReads` prove the same
origin order and lookup coverage at independent fuel levels.
`writeScope` and `nameScope` transport a typed scope given the new
layout and preservation of the receiver and unshadowed targets.

The [graph controls](../../formal/Pipeline/scripts/WholeBodyLimitsTest.lean)
compare selected init, next and test entries with prior recordings,
exercise receiver and named forms of next and the test, and check the
substitution and recording point of `G<Int>::make`. The predicate with a
parameter named `(tuple)` uses its own selected root. Its argument check
rejects missing, mistyped and extra arguments, a missing source parameter
and an extra receiver. The old prefix projection returned
an earlier init even when a later predicate failed. The new projection
rejects that run with the checker diagnostic.

## Checkpoint 3. Selected entries

Import [BodyStmtRoots](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtRoots.lean).
Given a successful recording check, `roots st = .ok rs` and a
`BodyEntry.Requested` occurrence, `BodyStmt.selectedEntries` yields a
single checker state with both the graph-indexed and state-only
`BodyEntry.Entry`. The scope proof uses `StateBinding` for the state
layout and target variable. Init takes no arguments. Next and each
indexed Boolean test take a receiver or one named state parameter.

* [`roots_installed`](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodySites.lean#L231)
  recovers each item and home directly from selection. It follows the
  action lookups after spec resolution and preserves the predicate
  lookups through both loops and list reversal. `BodySound.selectedTables`
  specializes the result to the requested occurrence.
* `BodyStmt.checkedRootLookup w` supplies `RootLookup w` for any completed
  recording history. It applies [`BodySound.rootLookup`](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyDispatch.lean)
  to the selected tables. [Checker coverage and preservation](checker-lemmas.md)
  give a dispatch and agreement at every visit of the key, including
  argument count, receiver, kind and result. `checkedRoot` uses the first
  committed dispatch even if coverage found a later visit.
* `BodyStmt.replayInput w` derives `w.source = BodyEntry.recordingStart st`
  from stability of the units, resolved model and plain substitutions.
  This equality holds independently of selection. Applying it to the
  replay proof from `checkedRoot` fixes the same state in both entry modes.

The [`repeatedEntry` control](../../formal/Pipeline/scripts/WholeBodyStmtTest.lean#L319)
proves that two requested predicates sharing a key enter the same scope
across replay modes. The graph fixture uses two different path spans
and checks that the checker dispatches the predicate once.

This closes the two entry premises of the [frozen interface](whole-cache-coherence.md#shared-reachability-judgment).

## Checkpoint 4. Recording at entry

[`Pass.recordAt`](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/CheckerSetup.lean)
preserves the recording flag through declaration setup, ordinary visits,
both instance queues and model lowering. It follows the actual key lookup,
owner and parameter installation at the selected position. A queued job
can enqueue more work. Each pop preserves the flag in the next job's input.

`BodySound.recordingAtEntry` obtains the initial flag from the resolved
input. It applies to every `At` without a selection or layout assumption.
[`withLayouts`](../../formal/Pipeline/scripts/WholeBodySoundTest.lean)
uses `BodyStmt.children` for the two statement inductions. The shared `BodyLimits.scanRoom` supplies
the initial statement-count bound. `StmtPath.scanned` carries the successful
scan through every move at the exact wrapper cost. At the empty suffix,
`ActionReached.translateTail` supplies that scan, the actual step check
and the top continuation. A final else block uses `stepBlockAt` directly.
A final record passes through `stepAt` before its value check. The
translation uses the same fuel in either case. The `missingElse` and
`tightElse` controls exclude a missing arm and an arm with no fuel left.

The remaining `TailChildren` hypotheses are the expression and block
translations for each checked branch, the state term for a record, and
the other leaf steps. They never require the translation of an if chain.

### Translating a reached suffix

[BodyStmtChildren](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtChildren.lean)
proves `valueCases`, `actionCases` and their assembly `children`.
`StmtPath.recording` also derives the flag at every suffix directly
from the history and checked heads. The child proofs supply lexical scope
and owner preservation. Checker effects carry the unit and recording
flag. A successful pattern retains the caller's final checker state.

* `letLookups` excludes inherited value-call targets at skipped dispatches.
  Bound actions use `StmtReached.positive` directly.
* `RhsChildren` covers the expression. `complexBinding` inverts the
  checked pattern. `TupleLet.checked` follows the left-to-right checker
  traversal, matching raw and coerced components by compatibility.
  Each projection reads the original temporary. `StmtPath.tupleTargets`
  proves a nested tuple slot cannot displace a different live name.
* `ValueChildren` covers the predicate tail term.
* `ActionLetChildren` covers inline calls and
  set or map expressions. `boundWrites` recovers the actual step edge
  and ordered checker writes. For a path, `Frame.singleBinding` installs
  the result under the full path text after any extension preserving
  live targets. For non-path results, `destructRun` recovers the actual
  check after the step slot. `Frame.boundWildcard` proves both the slot
  alias and the wildcard write. Both paths use `TupleLet.binding` for
  tuples. The gate applies it to a pair with an Int to Nat coercion.
* `ActionChildren` covers guard expressions, scrutinee terms and
  the children of the action tail. `guardBoolean` derives
  the checked guard type. None of the children supplies a translated
  guard pattern or a translated suffix.

### Using the expression induction

[BodyStmtFamily](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtFamily.lean)
builds `BodySound.Remainder` at the selected roots. `valueBindings` and
`actionLets` supply the let rules without requiring a tail translation.
`guardCases` uses the expression family's frame preservation at the
scrutinee, followed by the statement proof of the pattern and suffix.
The expression induction supplies the predicate tail, ordinary action
returns, Boolean guards and scrutinee terms. Only a `PendingStep` needs
action children, including the separate branches of a conditional.

The gate applies `familySound` to this composition in `withFamilyLayouts`.
`checkedModes` supplies the checker flags at dispatch and through both
kinds of statement head. Both compositions derive `LetLookups` from
selection. Expression cases, let children and pending step children
are still hypotheses. No whole model is assumed.

### Refutable guards

[`Guard.checked`](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtGuardCheck.lean)
inducts on the depth of `Check.patternAt`. It covers wildcard, Boolean,
integer (including fixed width), path, positional, named and tuple
patterns. The scanner excludes bit-vector syntax and nested alternatives.
`Fields.run` uses the scan at each field's remaining fuel. Named fields
use the declaration index in the order written, including shorthand.
The induction keeps the scanner's recording state and source unit
through every earlier field and payload binding. Both facts follow from
the caller context at the guard.

`Guard.matching` gives `actionCases` the actual test, ordered lets and
suffix scope. `StmtPath.spare` protects earlier tuple and step aliases
by depth. `Valid.wrapped` evaluates a constructor's test under the payload
variable and keeps that variable in the suffix only when the payload
contributes lets. `missingState` preserves the whole checker state.

The guard induction consumes
[`Guard.Lookups`](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtGuardLookups.lean).
At each constructor probe it relates the recorded prefix to the final
table, including a miss, and preserves owner, unit, recording and
lexical lookups. `Each` advances only through successful child checks.
`constructorReads` now obtains the prefix facts from `constructorFacts`
and the checked type from `GuardStorage.read` as described at checkpoint 5.

The gate proves the lookup equations and applies `Guard.checked` to
the reviewed option examples. `someBareConstructor` leaves the state unchanged
for `Some(None)`. `someEmptyBinding` installs a Boolean source binding
named `""` for the zero-segment child. The executable tests check the
five and six fuel boundary and read the binding in a selected suffix.

## Reusing statement visits in expressions

At [`induct-expr` 73c4aed9](https://github.com/vrai-lang/vrai/blob/73c4aed930e1094c96fa07da96447323071e3513/formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyExpr.lean#L203),
`ValuePath.firstLet` reaches the first RHS in `let a = true; let b = a; b`.
It cannot reach the second RHS or the tail.

1. Import `BodyStmtRoots`, which includes `BodyProvenance`.
   Use `checkedStatements hc` once. Keep the positional visit for
   induction and the first committed visit for the selected key. Their
   indices can differ. Use `BodySound.dispatch` for the committed
   `BlockTrace` and `selectedEntries` for both entry modes and the initial
   scope. `BodyEntry.entryUnique` identifies the committed start.
2. Walk `Suffixes.cons`. Extract the `exprAt` run from each value-bearing
   `Head` and pass it to `expectedRun`, preserving the state after any
   annotation or negative action probe. For `one_of`, visit the domain.
   A bound action follows the call edge. Use `writeScope` for each
   ordered let binding. At the empty suffix, distinguish `Suffixes.value`
   from `Suffixes.action` before descending into the tail.
3. Check that the second RHS sees `a` and the tail sees `b`. Keep
   recording modes, coercion agreement, layout and fuel explicit.

## A selected initializer can still be pending

The focused Lean reproducer varies the
[`specialized` graph](../../formal/Pipeline/scripts/WholeBodyLimitsTest.lean#L144).
Give the ordinary `State::init` the body `State { x: 1 }`. Set the model's
`init` directly to the generic path `G::<Int>::make`, with a fresh path
span. Keep `State::next` and let `make` return `State { x: 1 }` with
its literal at span `452..453`. The recording check and selection succeed.

| Point in the [schedule](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyHistory.lean#L352) | Observation for `G<Int>::make` |
| --- | --- |
| After ordinary visits and the first drain | No declaration, signature or dispatch. Only `State::init` and `State::next` have run. |
| After [model lowering](../../formal/Surface/Surface/Check/Model.lean#L1127) | `roots` already selects the final key, item and unit. Both `fnDefs` and `callables` lookups equal their final values. The body is pending and `monoTy` has no entry at `(key, 0, 452, 453)`. |
| After the second drain | The only new visit dispatches the initializer. The queue is empty and the recorded type at that site is `Int`. |

The middle state is a prefix of the run. It illustrates why
[`roots_callable`](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodySites.lean#L167)
and declaration uniqueness alone cannot certify a completed visit.
The example satisfies the desired correspondence at the end of the run.

## Statement transitions and controls

`StmtPath.suffix` consumes the actual head check. `Move` counts the block
wrappers and specifies the target environment. A guard, choice, matching
guard or simple value binding spends one unit. Destructuring a value
block binding and ordinary action lets spend two. `valueSuffix` and
`actionSuffix` preserve the final result and continuation.
[BodyStmtCost](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtCost.lean)
proves that the scan pays for exactly the wrappers counted by `Move`.
`StmtPath.room` gives a strict bound at every suffix. `tightLet` excludes
an ordinary action let with fuel two, even though its list has length one. `Ready` checks
each pattern binding in the environment left by the preceding ones.
`InlineChild` and `MapsChild` quantify over continuations. Their callers
prove the suffix under extensions that preserve live caller variables.

`Scope.visible` requires a target at the checked layout for every
successful local lookup. Graph identifiers can have any spelling.
The [binding translator](../../formal/Pipeline/Pipeline/Surface/Tr/Pattern.lean)
records the origin of each write before installing the locals in checker
order. A tuple slot aliases the scrutinee, a nested tuple slot holds a
projection and a non-path action binding also aliases the result as
`(step)`. A tuple map key is available as `(key)`. A later source binding
of the same spelling shadows a slot. Guards and match arms use `matchPat`
and introduce no tuple slot.

[BodyStmtHead](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtHead.lean)
derives `StmtReached.letCases` from the checked statement and suffix scan.
The value case starts the RHS in the post-state of a negative probe. The
bound case retains its action. The choice case checks the actual set and
installs the element type after it. `StmtReached.drawReads` proves the
choice annotation read. `Rhs.nameReads` and `NonCall.nameReads` discharge
the reads for unannotated names in values and non-call action lets.

[BodyStmtNames](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtNames.lean)
proves `StmtPath.separate` for every reachable suffix. A source target
may only replace its own name. The receiver, named state parameter and
temporary aliases are disjoint from every such target. `Frame.afterName`
and `Frame.afterChoice` therefore need the frame after the child check,
the binding and layout, and preservation of live targets for a choice.

`Move.name` and `Move.choice` check the scope after the head statement.
`sourceBool` rules out an integer frame for a Boolean at any name.
`namedSlotMove` and `namedSlotLayout` check the annotated `(tuple)` edge.
The gate checks the value and bound action tuple paths through their
tails, including projection zero of `(tuple)` and `(step)`, a shadowing
component, nested destructuring and a tuple map key. `tupleMissing` and
`missingSlot` rule out dropping either a component or the tuple slot.

`Move.pattern` and `Move.bound` use the actual `matchBinding` result.
`Move.matching` uses the guard's `matchPat` result. `bindingCaller` and
`patternCaller` establish that `moveCaller` preserves every context field
except locals and temporary depth.
For `let _ = true; K` with `const K: Bool = true`, the gate translates the
recorded block and reproduces the cycle error on the fabricated stack.
`wildRead` supplies the concrete read for `wildPost`. `matchMove` checks
the nonbinding guard. `noCycle` excludes adding `K` on either edge.

The original unrestricted premise allowed `let _ = true; true` to have
an integer layout without reaching its tail. `noBoolAsInt` excludes
that mismatch at every prefix. `noBoolToIntReturn` excludes a Boolean
action with `Out.top .int`. `receiverPresent` recovers the receiver and
layout under fresh extensions. `annotatedTail` checks the previously
missing edge from a single annotated name to the empty value suffix.

The translation of `one_of(choices(a,b))` used to fall through to an
ordinary let because the maps optimization matched any binary call.
The special pattern now requires the literal name `maps`, in agreement
with the checker and scan. The `binaryDraw` regression checks the whole
dispatch equation independently of the child translations.

The local path starts at request blocks. Following nested bodies and
assembling the three whole-model regressions belong to the shared proof.
