# F0019 expression induction, #440 checkpoint 602

## F0029 pause and restart point

The proof head on `codex/induct-expr` is `b99137748` (cp602, 13 of
30 pilot checkpoints). The next commit adds only this note. Last
READY was `aba407d7e` (cp595). Review had already started on
`2b4f9a160` (cp596–600). No review requested for cp601–602.
Local `lane_lean.py` checks passed for `BodyExprVisitEdges`,
`WholeBodyExprTest` (1,657 audited declarations) and
`WholeBodyExprSketch` (the expected admission warning).

The ten open cases in `WholeBodyExprSketch` are `branchJoin`,
`constReplay`, `effectiveMeet`, `derivedField`, `callableIdentity`,
`methodDispatch`, `setBinder`, `mapBinder`, `sequenceBinder` and
`quantifierBlock`.

If the current checker remains, resume at `BodyExprVisitEdges`.
Connect `Boundary.coverJoins` to `VisitPath` induction. Carry
`JoinCoverage` at actual checks and the matching operator's
`JoinSpine` evidence through skipped left prefixes. Implication checks
its left operand directly. Use `JoinSpine.chain` and `JoinSpine.typed`
when returning to an actual check. The general proof must still cover
the other enclosing expressions and stripped alternatives before
removing the vacancy premise from `VisitPath.joinReads`.

With evidence-producing elaboration, reuse `IfRows.translate`, its
`valueBudget` accounting, the frame and layout lemmas and the child
translation callbacks. Have the checked tree identify the chosen
operand order, actual leaves, skipped accumulators, join type and
conversion at each occurrence, including stripped alternatives.
Use that evidence to supply the row callbacks directly. If translation
still consults the final span tables, retain the committed interval
proofs to show those reads agree with the evidence. If it consumes
the tree directly, the table vacancy reconstruction can drop out.

## Shared conditional translation for induct-stmt

Import `Pipeline.Surface.Tr.Whole.Records.BodyExprIfRows`. The provider
is `BodyExpr.IfRows.translate`. Its two intended applications are

* For callable expressions, take `q` from `BodyRecords.contextOf`.
  Let `P` store the source prefix, the corresponding `LaterBranches`
  split, the frame at the cursor and its budget equations. A vacant
  destination makes `after q a s = a`. The child callback consumes one
  guard and arm and advances the split. The terminal receives the
  original alternative, including any empty block.
* For constant assignments, retain the declaration scan `q` and use
  `P a i j e rs ps` for `Joined q d rs ps last σ`, the row names, the
  remaining read callbacks, peeled absence and
  `q.toCx = scanCx {a with met := outer}`. Use `Joined.stamp` for
  the first two results of `row`. Apply the test and block proofs at
  `u` and `k`, restrict the evidence to the tail and use
  `Paths.lastAlternative` at the terminal. No separate suffix recursion
  or callable owner is required.

The marker is the only change to the translating context. The scanner
keeps the original source, unit and owner. The scan of the row already
paid one expected step. Each operand gets `valueBudget q j s`, including
when the incoming marker suppresses a second conversion. The proof of
`assemble` uses `PartsAt.ofSite` and `PartsAt.convert` for a fresh
destination, and fuel monotonicity for a paid one.

```lean
open _root_.Surface BodyLimits BodyStmt TypedTLA
open BodyLimits.Failure (visit expected charge)
open BodyLayout (valueBudget BranchChild)
namespace IfRows
variable {c : Cx} {n d : Nat}
variable {q : ScanCx} {Φ : FnTyEnv} {Γ : TyEnv} {σ : Ty}

/-- A destination replaces the inherited conversion marker. The
scanner retains its original declaration source in both cases. -/
def after (q : ScanCx) (c : Cx) (s : Span) : Cx :=
  if (q.toCx.wantAtRec q.unit s).isSome then {c with met := some (q.unit,s.lo,s.hi)} else c

abbrev Evidence := Cx → Nat → Nat → SExpr → List (SExpr × _root_.Surface.Block) → List Span → Prop

theorem translate {root rows sites last} {P : Evidence}
    (chain : IfChain root rows sites last)
    (same : q.st = c.st ∧ q.unit = c.unit ∧ q.key = c.key)
    (scan : expected d q n root = .ok ())
    (start : P c d n root rows.toList sites.toList)
    (row : ∀ {a i j test ss x p no s rest ps},
      IfChain no rest ps last →
      P a (i+1) (j+1) (.mk (.if_ test (.mk ss x p) (some no)) s)
        ((test,.mk ss x p)::rest.toList) (s::ps.toList) →
      visit (i+1) q j (.value (.mk (.if_ test (.mk ss x p) (some no)) s)) = .ok () →
      BodyLimits.site q s = .ok () →
      let k := valueBudget q j s
      let u := after q a s
      expected i q k test = .ok () →
      visit i q (k-1) (.block false (.mk ss x p)) = .ok () →
      expected i q k no = .ok () →
      NumericRead q.toCx s σ ∧
      (∀ dst, q.toCx.wantAtRec q.unit s = some dst → Front.lay q.st Front.layDepth dst = some σ) ∧
      (∃ t, trAt k Φ Γ u .bool test = .ok t) ∧
      (∃ t, trBlockAt k Φ Γ u σ ss x = .ok t) ∧
      P u i k no rest.toList ps.toList)
    (terminal : ∀ {a i j}, FinalElse last → P a i j last [] [] →
      expected i q j last = .ok () → ∃ t, trAt j Φ Γ a σ last = .ok t) :
    ∃ t, trAt n Φ Γ c σ root = .ok t
```

### Cross-lane search for the pilot

All module names below use the import prefix
`Pipeline.Surface.Tr.Whole.Records`.

| Head and import | Declaration and guarantee | Fit |
| --- | --- | --- |
| whole-bodies `a875f065c`, `BodyValueBranch` | `BranchChild.passes` maps a successful value visit and an edge at `valueBudget` to `child.run d = .ok ()`. | Exact for all three children. No translation conclusion. |
| expr `fd2011adf`, `BodyExprVisitEdges` | `IfChain.translate` maps `LaterBranches`, `Frame`, `AtTypeScan`, unmarked reads and children to successful `trAt`. | The frame requires an owner and each row subtracts two. |
| expr `fd2011adf`, `BodyRecordScanCases` | `PartsAt.convert` takes a recorded pair, destination layout, fresh marker and raw marked term to the converted value at one more fuel. | Exact for fresh conversions with arbitrary function environment. |
| stmt `08668cd28`, `BodyStmtIfTerms` | `Conditional.remaining` translates a checked `Chain` from `Schedule`, writes and `TailChildren`. | The evidence is indexed by row position and assumes unmarked nested sites. |
| stmt `08668cd28`, `BodyStmtDefinition` | `Paths.remainingRows` maps `IfChain`, `Joined`, names, peeled absence and children to successful `trAt` under the constant scan. | Carries conversions but fixes the function environment and assignment evidence. |
| stmt `08668cd28`, `BodyStmtIfWrites` | `closeWrites` maps the recorded closing run and span membership to `Written z s y.ty`. | Remains the source of row writes. It does not prove vacancy. |

The missing fact was one translation induction independent of both
schedules. The import direction is from either consumer to the shared
module. The module imports neither consumer.

## Accepted interface change, unmarked nested Nat returns

Whole-bodies `7efd5f379` added the return conversion check to ordinary
invocation. Checkpoint 302 uses its proof for getters. The reproducer
below describes the earlier scanner. The executable controls now live in
[WholeBodyLimitsTest](../../formal/Pipeline/scripts/WholeBodyLimitsTest.lean#L754).

At `7b1a7170c` with whole-bodies `c3ddfc892`, a getter can pass
`BodyLimits.scan` and then exhaust the translator's return conversion
fuel. This blocks [derivedField](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyExprGetter.lean#L470).
The 15 named obligations and the frozen interface are unchanged.

### Reproducer and controls

Use the [ReceiverFixture helpers](../../formal/Pipeline/scripts/WholeBodyExprTest.lean#L679)
inside that namespace. The invariant `State::test` binds the result
of `R { data: {} }.extra` and returns true. The receiver has a stored
field of type `Set^n<(Nat, Nat)>`. Its getter returns `self.data`
at declared type `Set^n<(Nat, leaf)>`.

```lean
private def deep (n : Nat) (leaf : String) (i : Nat) : TypeExpr :=
  let base := TypeExpr.mk (.tuple [ty "Nat" (i+320),ty leaf (i+325)]) ⟨i+319,i+329⟩
  (List.range n).foldl (fun t j => .mk (.path (path "Set" (i+315-5*j)) [t])
    ⟨i+315-5*j,i+330+j⟩) base

private def returnGraph (n : Nat) (leaf : String) : Graph :=
  let tail := Expr.mk (.field (.mk .selfValue ⟨1462,1466⟩) (ident "data" 1467)) ⟨1462,1471⟩
  let fn : FnItem := ⟨false,.fn,ident "extra" 1005,some ⟨.move,1011,1015⟩,[],deep n leaf 1050,
    .mk [] tail ⟨1460,1473⟩,⟨1002,1473⟩,[]⟩
  let decl := Item.struct ⟨ident "R" 560,[],[⟨ident "data" 565,deep n "Nat" 580,⟨565,980⟩⟩],
    [fn],⟨553,1474⟩⟩
  let recv := Expr.mk (.struct (path "R" 386) []
    [(ident "data" 388,some (.mk (.set []) ⟨393,395⟩))] none) ⟨386,396⟩
  let access := Expr.mk (.field recv (ident "extra" 397)) ⟨386,402⟩
  let bind := Stmt.let_ (.mk (.path (path "y" 384)) ⟨384,385⟩) none access ⟨380,403⟩
  graph (.mk (.block (.mk [bind] (.mk (.bool true) ⟨403,407⟩) ⟨379,408⟩)) ⟨379,408⟩) [decl]
```

I evaluated these Surface graphs with Lean through `lane_lean.py`.
All four pass `Check.checkModel g "demo" true`, `BodyLimits.roots`
and `BodyLimits.scan`. Effects are empty. State is `.def_ 0`.
The initial action takes no arguments, the successor takes the state
and both return it. The only test takes the state and returns Bool.
`stateOf`, `typeOkOf` and both `stepActOf` calls succeed.

| n | leaf | Explicit depth check | Getter finish, selected test and whole model |
|---|---|---|---|
| 2 | Int | Pass | All translate |
| 62 | Int | Pass | All translate |
| 63 | Int | `.natDepth` | All fail with `translator: out of fuel` |
| 63 | Nat | Pass | All translate |

For the selected test `r`, take `c` from
`(Cx.forCall st r.unit r.key r.fn.name.text).checkedState r.fn`.
The resolution at `(0,397,402)` is `.fn "R::extra"`. This key is
inactive and has no installed recursive signature. Let `a` be
`{c with key := "R::extra"}`, `s := ⟨1462,1471⟩` and `dst` the
registered return type. In every case `a.tyAtRec 0 s` holds the field
type `src`, `Check.compatible src dst` is true, `Check.needsCoerce src dst`
is false, `a.wantAtRec 0 s` is empty and `natNested dst` is true.
The explicit check is `BodyLimits.conversion a s 64 src dst`.

To isolate the failure I translated the receiver with `tr 990` in
the empty function environment and `Pipeline.Model.selfTy S`.
For `(fn,0)` from `st.fnDefs` at the getter key `k`,
`GetterInline.once 988 c (GetterInline.scope c k 0) v.tm fn.body`
succeeds on the translated receiver `v` in every case. Applying
`GetterInline.finish c k 0 dst fn.body` to that result gives the
same success or error as `statePredFn` on the selected root and
`trModel st`. These are executable observations.

### Proposed change and impact

[site](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodySites.lean#L352)
checks recorded conversions. The ordinary branch of
[invoke](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyLimits.lean#L208)
scans the body without comparing its tail to the declared result.
[inlineFn.result](../../formal/Pipeline/Pipeline/Surface/Tr/Expr.lean#L1050)
still runs `natMeet` for an unmarked nested Nat return. Widening the
second component to Int makes the types unequal while the first
component keeps Nat in the destination. After 63 sets and the tuple,
[natParts](../../formal/Pipeline/Pipeline/Surface/Tr/Cx.lean#L511)
reaches zero before checking equality at the first component.

Please check the return on the ordinary pure inline path, using the
callee key and home unit for both tail lookups. When the tail has no
recorded destination and `natNested dst` holds, require a recorded
source and run `BodyLimits.conversion` with fuel 64. Report a missing
source through the existing lookup failure path. For the failing
control expect `.natDepth` at unit 0, key `R::extra`, span
`⟨1462,1471⟩`. Keep both neighboring controls accepted.

Mirror the check in [BodyInvoke](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyInvoke.lean#L83)
and expose the successful comparison for the ordinary call route.
This would supply [ReturnScan](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyExprInline.lean#L82)
for getters and cover the same result path for other pure calls.
The request leaves action calls, recursive dispatch, checker, translator,
selection and theorem signatures unchanged.

## Accepted interface change, derived field arity

Whole-bodies `cd01b3672` added the caller's `callArity` limit. The
counterexample below describes the earlier scanner. Checkpoint 263
uses the approved scan to exclude extra getter parameters.

At `136e359ce` with whole-bodies `5d67e268d`, a selected field
read can pass the scan and fail in `inlineFn` because a getter has an
extra parameter. This blocks `derivedField`. There are 15 named
obligations open. No change to the frozen interface is included here.

### Reproducer and successful neighbor

Use the [registered getter control](../../formal/Pipeline/scripts/WholeBodyLimitsTest.lean#L681)
and its private `graph` helper. Keep its `R { flag: true }.extra`
access in the initializer of `State.x : Bool`. Replace the getter and
record declarations with the following, varying only `extra : Bool`.
This is a Surface graph input to the checker. It does not require a
parser to produce a derived declaration with explicit parameters.

```lean
  let params : List Param :=
    if extra then [.mk (ident "p" 377) (ty "Bool" 380) ⟨377,384⟩] else []
  let body := Expr.mk (.field (.mk .selfValue ⟨395,399⟩) (ident "flag" 400)) ⟨395,404⟩
  let fn : FnItem := ⟨false,.fn,ident "extra" 366,some ⟨.move,372,376⟩,params,ty "Bool" 388,
    .mk [] body ⟨394,405⟩,⟨363,405⟩,[]⟩
  let decl := Item.struct ⟨ident "R" 340,[],[⟨ident "flag" 345,ty "Bool" 351,⟨345,355⟩⟩],
    [fn],⟨333,406⟩⟩
```

I ran both graphs with Lean through `lane_lean.py`. Read the full
parameter list from `st.callables.get? "R::extra"` in place of the
control's singleton match. Both pass `Check.checkModel g "demo" true`,
`BodyLimits.roots` and `BodyLimits.scan` with no effects or predicates.
The resolution at `(0,131,136)` is `.fn "R::extra"`. Both have state
`.def_ 1`, successful `stateOf` and `typeOkOf`, and the expected
initializer and successor signatures. For the selected initial root
`r` and state layout `S`, I evaluated
`stepActOf st S (r.fn,r.unit,r.key) (fun _ => none) false`, the left
side of [Records.First](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/Model.lean#L27).

| Extra parameter | Recorded getter parameters | Initializer and whole model |
|---|---|---|
| Absent | `[.def_ 0]` | Both translate |
| Unused `p : Bool` | `[.def_ 0, .bool]` | Both return `translator: wrong number of arguments` |

### Proposed change and impact

[declareDerived](../../formal/Surface/Surface/Check/Model.lean#L502)
takes the result from `.fn _ ret`. The [field scan](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyLimits.lean#L467)
passes a receiver and no arguments. [invoke](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyLimits.lean#L162)
checks argument count on recursive calls. On an ordinary call it zips
the empty actuals with the remaining formals and visits the body. The
unused parameter leaves no read to fail. The [translator](../../formal/Pipeline/Pipeline/Surface/Tr/Expr.lean#L147)
also passes no arguments, so [bindParams](../../formal/Pipeline/Pipeline/Surface/Tr/Expr.lean#L1142)
rejects the unmatched formal before translating the body.

Please require `args.length = (ps.drop f.selfParam.toList.length).length`
on the ordinary pure call path before the zip. Report a named arity
limit at the call site on mismatch, preserving the existing recursive
signature diagnostic. For this graph the site is unit 0, caller
`State::init`, span `⟨131,136⟩`, callee `R::extra`. Mirror the check
in the source accounting for `invoke` and expose the count from a
successful scan. Combined with `Declaration.arity` and receiver
agreement this gives `f.params = []` for getters. Declaration
correspondence alone holds in both controls.

This affects expression, records and statement getter proofs. Keep
the receiver-only graph translating and require a limit for the extra
parameter. The request leaves the theorem signatures, selection and
checker judgments intact.

## Accepted ICR #8, recorded option conversions

Whole-bodies `dd97e9c5` applies the change below. The shared scanner
now checks every recorded destination except scalar `Nat`. Its graph
control accepts 63 option layers and reports `.natDepth` at 64.
The following reproducer describes the earlier scanner.

At `9d8aa505` with whole-bodies `110278b4`, the `effectiveMeet`
obligation has a counterexample. A recorded coercion can exhaust
`natParts` even when the destination contains no `Nat`. The recorded conversion proof
is blocked on the shared scan.

### Reproducer

Use the [WholeBodyLimitsTest graph helper](../../formal/Pipeline/scripts/WholeBodyLimitsTest.lean)
with one `Int` field initialized to 1, the ordinary receiver action
`State::next` and no predicates. Use the following body, where
`Oⁿ<T>` means exactly `n` nested applications of `Option` to `T`.
Expand the applications in the graph, without aliases.

```text
let ok = {
    let a: Oⁿ<Nat> = None;
    let b: Oⁿ<Int> = a;
    true
};
self
```

For the two inner lets use offsets `p = 500` and `1300`. Put the binder
at `p+4`, the successive `Option` paths at `p+8+8*i` for `0 ≤ i < n`,
the leaf at `p+8+8*n` and the RHS at `p+700`. Use the helper's `applied`
and `ty` constructors. The second RHS is the local read at unit 0,
span `[2000,2001)`. The nested block spans `[490,2013)` and the
successor ends at 2022. Place the model after the impl.

A focused Lean probe through `lane_lean.py` ran the recording checker,
selection, scanner and translator on each graph. `Check.checkModel g
"demo" true`, `BodyLimits.roots`, `site` and `scan` all succeeded in
each row. The selected key was `State::next`. At the read,
`tyAtRec = some Oⁿ<Nat>` and `wantAtRec = some Oⁿ<Int>`.

| Option layers | Explicit `conversion` at 64 | `tr` at 1000, `stepActOf` and `trModel` |
| --- | --- | --- |
| 1, 63 | success | success |
| 64, 65 | `.limit .natDepth` at the read | `translator: out of fuel` |

Translating just the same local at 999 with `met = some (0,2000,2001)`
succeeded in all four cases. The failure occurs when the outer call
builds the conversion. It occurs before evaluation, even for `None`.

### Proposed change and impact

[Check.needsCoerce](../../formal/Surface/Surface/Check/Base.lean#L612)
accepts distinct compatible option types for coercion. On a fresh
recorded meet, [tr](../../formal/Pipeline/Pipeline/Surface/Tr/Expr.lean#L258)
uses `toNat` for the scalar `.nat` destination and `natMeet` for every
other destination. [BodyLimits.site](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodySites.lean#L350)
checks `conversion` only when `natNested w` is true. Here it is false.
Each option consumes a level and the leaf needs one more.

Please have #440 check `conversion c s 64 t w` for recorded destinations
`w != .nat` in `site`, keeping the scalar shortcut. Keep the separate
unrecorded `trDest` check aligned with its own `natNested` branch.
Reuse `.natDepth` and add the 63/64 pair to the shared scan controls.
This would classify the failing graphs before translation and supply
the depth evidence for `natMeetTerm` in the expression proof. It
changes which recorded conversions the scan admits. No change to
`checkedCases`, `checkedSound`, selection or the depth constant is
requested.

## From a successful recording to an expression

[BodyExprRuns](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyExprRuns.lean)
proves `checkedExpressions` from `Check.checkModel g model true = .ok st`
alone. It projects the frozen
[round 9 judgment](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyReached.lean)
through `Records.checkedReached`, derived from `BodyStmt.checkedStatements`.
For a visit with a signature, `Reached` supplies both the block at
that position and the first committed block for its key. The two can
differ. For each block, `Visits` follows the states through all statement
suffixes and the tail. It distinguishes ordinary
value checks, `one_of` domains, guards, pattern scrutinees and successful
action dispatches. A negative action probe passes its actual output state
to the value check.

`Trace` separates the intrinsic body, recording and expected-value checks.
`innerRun` proves that recording preserves the intrinsic value.
`expectedResult` recovers compatibility with the destination and the exact
coerced result. The two wrapper calls consume two levels of checker depth.
Translation fuel is tracked separately.

[BodyExprReach](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyExprReach.lean)
proves `checkedReached` for four selected positions. These are a predicate
tail or ordinary returned action value in an otherwise empty block, a
leading guard, and a leading unannotated predicate let. For a returned
value the position includes the negative action probe. Among quantifiers,
`choose` and `sum` take this path. The checker rejects `all` and `exists`
before the probe. The `choose` control checks the recorded state type and
the negative probe in `next`, then evaluates the translated action to
confirm that choosing from `{self}` returns the receiver. The theorem derives
the committed entry, scope, expression run and result from the same graph.
It uses the [shared derivation](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyProvenance.lean)
and keeps the following premises visible.

* Selection and scan succeed. The shared
  [selectedEntries](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyStmtRoots.lean)
  supplies the committed declaration. `entryFrame` uses `entryUnique`
  to identify the committed start and `Pass.modesAt` to recover both
  mode bits there. A later dispatch of the same key cannot supply them.
* `Requested` fixes the root and context. `BodyStmt.StateBinding` supplies
  the target state binding when the call binds a receiver.
* The site check and layout apply to the actual occurrence and result.
  `probePreserves` restores the lexical body, owner, current unit and
  both mode bits after a negative action probe. Caches may change.

`ExprReached` combines this evidence with `ValuePath` and the empty
function environment. `ExprReached.selfPresent` and the two controls in
[BodyExpr](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyExpr.lean)
exclude a missing receiver and a Boolean body passed to an Int continuation.

[WholeBodyLimitsTest](../../formal/Pipeline/scripts/WholeBodyLimitsTest.lean)
checks two recordings with the same receiver ID and different types for
`self.x`. The rejection proof uses the committed prefix and scope entry to
exclude the Bool read from the Int entry. A second graph reads component
zero of `"(tuple)"` inside a nested block. Both families use the ordered
writes in [Pattern](../../formal/Pipeline/Pipeline/Surface/Tr/Pattern.lean).
The statement controls exercise shadowing in both directions.

## Structural induction and open obligations

`bodyInduction` recurses on the checked body depth. `Descent.child` uses
the smaller body run and its continuation to apply the induction hypothesis.
The structural proofs take explicit premises for scan coverage and the
applicable recording observations.

* [BodyExprOperands](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyExprOperands.lean)
  recovers the Boolean operands in order. For flattened `and` and `or`,
  `Descent.logic` rebuilds the left branches. A flattened intermediate
  consumes translation fuel but has no separate checker visit.
  `flattenedLeft` gives it a false index, while the recursive hypothesis
  requires a true one. Implication checks both operands separately.
* The direct rules cover Boolean negation, both range endpoints, ordinary
  and narrowed integers, suffixed literals and unary minus. The special
  negative integer case needs no check of the positive magnitude.
  Static-only literals and generic paths without a member cannot succeed
  in the corresponding ordinary value checks.
* [BodyExprDigits](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyExprDigits.lean)
  proves that the scanner's `BitDigits` guard implies `bvLitValue`
  succeeds. `parsedMagnitude` follows the optional sign, the prefix of
  digits and underscores, the search steps of `replace` and the decimal
  parser. The prefix must contain a digit before the suffix. The
  result proves parsing succeeds, without asserting a range bound.
* [BodyExprPaths](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyExprPaths.lean)
  follows the successful branches of `pathExprAt`. `pathRun` recovers the
  lexical lookup with its type and `plain` value, or the constant,
  model atom or constructor subrun. A bare function takes the error
  continuation. `lexicalRead` handles both a translated local and the
  receiver fallback. `genericRun` recovers the actual instantiation,
  member lookup, empty payload check and constructor write.
* [BodyExprTuple](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyExprTuple.lean)
  recovers sequential tuple checks and their expected types. `layoutMore`
  lifts each element layout to the depth used by the recursive hypothesis.
  `Descent.items` proves the translated list has the checked layouts.
* [BodyExprPairs](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyExprPairs.lean)
  inverts `lt`, `gt`, `ge`, `xor`, `shl` and `shr`. The context probes
  preserve the checker state. When the checker starts on the right, its
  result determines the left expectation. When it starts on the left,
  `pairRhsAt` uses `exprInnerAt`. For scalar siblings, `scalarRhs` proves
  that the omitted `expectedV` step would preserve both value and state.
  `Descent.scalarPair` passes the first operand's final frame to the second
  in checker order. `Descent.scalarTerm` translates in source order.
* For `eq`, `ne` and `le`, `pairOrder` keeps the three paths through
  `pairAt`. If the checker starts with the right operand, it can infer
  the left type or check an unsuffixed integer without a width and
  then join the pair. Starting with the left operand gives the right
  operand a sibling type. That branch calls `exprInnerAt` followed
  by `pairCheckedV`. The option control below shows why adding an
  `expectedV` call here would change the recording.
* `ExprReached.useBody` enters the local induction with the original
  `Trace`. For a left-first comparison, `Finish.sibling` ties the
  right operand to the selected parent, the context probes and the
  successful left check. Its result and state come from the inner
  check. It also retains the subsequent join. `joinedLayout` uses
  checker compatibility and sibling erasure to prove that the two
  layouts agree. `joinedLeftLayout` also connects the joined result to
  the left operand. It uses `eraseLayout` and `coerceLayout` even for
  nested Nat and range types. `Descent.comparisonPair` supplies both
  translations at that layout. `Descent.equalityTerm` proves translation to
  Bool. Ordinary equality calls `tr` on the left and `trAt` on the
  right. Fixed-width equality calls `trAt` on both sides.
* [BodyExprArithmetic](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyExprArithmetic.lean)
  separates single operations from left chains of `add`, `mul`, `div`
  and `rem`. A single operation reuses `Descent.scalarPair`. In a chain
  the first operand fixes the expectation for the remaining operands.
  `arithmeticValues` preserves the scalar class and checker state at
  every accumulator step. `Descent.arithmeticSpine` rebuilds the nested
  translation, charging three fuel units per binary edge. Only checked
  operands use the smaller-depth induction hypothesis.
* [BodyExprProjection](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyExprProjection.lean)
  recovers the stored field, tuple slot, map key type or sequence offset
  from the successful check. `fieldRun` separates a stored hit from a
  derived lookup followed by a function write. `storedLayout` follows
  the first hit through the declaration in order, deriving the index
  and its translated type even for a single field.
  `projectionLayout` and `fieldAt` follow the checked
  index through the right-nested tuple, including its singleton tail.
  `compatibleLayout` proves that compatible types have the same layout
  at every depth. `Trace.expectedLayout` applies this through coercion
  to the actual key check, which starts in the base's output state.
* [BodyExprCollection](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyExprCollection.lean)
  derives the map rows from the checker loop. Each key check starts
  in the state left by the preceding row. The value starts in the
  state left by its key. `siblingLayout` and `joinLayout` relate
  the two inferred expectations to the final key and value layouts
  at every depth. `Descent.entries` translates both cells with the
  same row budget and passes the resulting term to the next row.
* [BodyExprElements](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyExprElements.lean)
  recovers the order of `sameTypeAt` checks for nonempty sequences
  and sets. A supplied element type skips the probe. Otherwise
  `seedIndexRun` proves the probe preserves state and any selected
  index is in range. `sameRun` follows the initial check at that
  index, then the source-order loop, including its reuse of the
  earlier result. It also handles a probe with no match.
  `Descent.steps` obtains a translation for each original index
  with its own fuel. `listAtOfIndices` assembles these in source order.

* [BodyExprMatch](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyExprMatch.lean)
  derives the scrutinee check and `ArmSchedule` from a successful value
  match. Without an expected type the checker may move a later arm to
  the front. `contextIndexRun` proves this search preserves state and
  `armOrder.perm` proves each source index occurs exactly once.
  `ArmSteps` follows the fresh scope, pattern, body and scope exit at
  each index. The body layout agrees with the final result even when
  the checker joins sibling types. `sourceRows_indices` recovers source
  order for exhaustiveness and the first arm's `plain` metadata.

The shared guard and pattern-guard proofs use `Cases.stable` to carry
the checker state across a value visit. This is now a theorem derived
from `exprPreserves`. The old stability premise remains removed.

### Quantifier integration through `14a2d6e6`

`BodyQuantParent.visitScope` covers temporary slots, name bindings and
match arms. The statement classification handles nested visits in
`BodyQuantCases`. The arithmetic proof and its subtraction-chain control
quantify the side of `PairPosition`, and the expression adapter now uses
`BodyUse` and the actual recorded destination to produce `MeetInputs`.
The focused quantifier gate passed all 38 output checks, including
466 axiom reports, against this lane's expression definitions.

### ICR 12, checked fixed-width literals

Whole-bodies `dce6cb2b` checks the magnitude, sign and width during
translation. For visited literals, `PathBudget.digits` now recovers
`validLiteral` from either the ordinary scan or the immediate check.
The scanner and translator share the parser for suffixed values.

The new checks reopen `bitDigits` only for immediate arguments that
bypass a recursive visit. `DirectLiteralBounds` retains the actual parent
and checker evidence for each slot, index, match arm, sequence result
and literal member. Its proof still needs to connect the scanned width
to the target width at these sites. There are 22 open obligations.

### Checkpoint 602, branchJoin, typed leaves under skipped accumulators

Pilot 13 of 30. The typed case adds `typedChainLeaf` and
`JoinSpine.typed` without editing the frozen binary proof at
`1bf52e240`. The first maps each checked `Want.TypedLeaf` to its
`Want.ChainLeaf` position. The second applies `TypedOp.recover`
and `Want.typedSteps` at the original depths, including the
intrinsic probe when the first pair must be inferred. Both cases
use `JoinSpine.actual` for the enclosing wrapper.

`typedLeafJoinVacant` checks a conditional as the right input to a
skipped subtraction inside another subtraction, starting at the
committed statement boundary with an arbitrary hint. Ten obligations
remain, none added. The general path induction remains open.

### Checkpoint 601, branchJoin, vacancy at the leaves of a flattened operator

Pilot 12 of 30. Freeze `JoinSpine.actual` in `BodyExprVisitEdges`
after the arithmetic and Boolean application `JoinSpine.chain`.
The typed application needs the same leaf frames at different depths.
`JoinSpine.support` separates the outer conversion write from the
selected leaf using the occurrence allowance. It does not require
full checks or recorded types at skipped nodes. The child schedule
may change the checker state while preserving the focused conversion
slot. The root wrapper is paid only at the actual visit.

* Expr `2b4f9a160`, `BodyExprNested.ArithPrefix.preserve` preserves a
  type slot at a skipped node. Here the target lies inside a leaf.
* Stmt `97898726c`, `BodyStmtWindow` provides `Want.ChainLeaf`
  and `Want.chainSteps`, from a successful binary body and operand
  walks to interval preservation. Reused directly.
* Whole-bodies `3677a2feb`, `BodyEndpointChainWrite.Written.spine`
  locates a first ordinary type write given a hit. It cannot provide
  a conversion frame. The missing fact was a frame for every checked
  leaf given one selected occurrence in the entire spine.

No existing proofs edited and no new obligations. Ten remain.

### Checkpoint 600, branchJoin, membership, paired operands and both comparison orders

Pilot 11 of 30. `JoinOperand.member` reuses `Want.membershipSteps`
with the intrinsic probe and expected-integer interval. `JoinFrame.siblings`
uses `Want.pairSteps` at the actual right-operand depth. The two consumers
are `JoinOperand.paired` via `Want.pairedRun` and `JoinOperand.compare`
via equality and ordering inversion. The audit exercises a conditional
inside the upper bound of a membership range. The branchJoin obligation
still includes arbitrary enclosing visits and stripped alternatives.
There are ten named obligations, none added.

* At expr `d238f422f`, `BodyExprVisitEdges` supplies both sibling frames
  from one charged occurrence. `BodyExprPairs.memberRun` records operand
  positions, but leaves the final checker state existential.
* At stmt `1aab549bc`, `BodyStmtWindow` supplies both exact interval
  schedules. The first trial repeated these cases locally. The final
  proof delegates both schedules. `Conditional.callableArms` in
  `BodyStmtIfTerms` and `Paths.assignmentArms` in `BodyStmtDefinition` now both consume
  `BodyExprIfRows`, alongside the callable expression application.
* At whole-bodies `3593bb8ea`, `BodyEndpointProbeWrite` follows the
  first type write, which does not exclude a conversion. The expression
  proof uses the actual conversion frame for each checker interval.

Integration with the statement branch exposed two independent boundaries.
Statement matches read `SavedAddress.conversion` but constant replay needs
match indices. `BodyExprConversion` now stops before the constant cache,
and `BodyExprConstantReplay` imports the earlier layer. The moved proofs
are byte-identical. A constant assignment provides local prefix bindings
and cannot construct the arbitrary callable scope of `NameVisit.later`.
The existing `LetPosition` suffices. The binding induction preserves
caller equality and supplies the actual scan and fuel at each child.
The callable projection continues to require the full move.
The strongest failed trial used a callable move for a constant prefix.
It required an arbitrary local scope which the constant checker never
provides.

Existing proof edits in this batch, excluding upstream merges:

* Callable rows changed `IfChain.translate`, `IfChain.operand` and
  `Boundary.joinVacant`. The shared provider stayed unchanged.
* `NameVisit.exitInterval` generalized to `LetPosition.exitInterval`,
  with its audit renamed. `NameVisit.blockInterval` uses the projection.
* The constant application adapted `namePosition`, `DefinitionSites.namedInput`,
  `children`, `nameSource`, `inferredSequence`, `closedNames`, `checkedLoop`,
  `inferredLocalRead`, `inferredLocalTerm` and `scopedNames`. The two
  internal predicates `CheckedBlock` and `NameTerms` use checker positions.
* Dependency repairs in `filesOf`, `outside` and `headers` consume the
  current origin and reserved-row evidence. `finalRow` projects the owner
  fact. `rhsBoolean` and `binderRecording` handle the added pattern
  recording parameter. Their theorem statements are unchanged.
* `NameChildren.terminal`, `nestedName`, `nestedDestructure` and
  `LetContext.suffix` keep the initial scan source through local binding.
  `VisitPath.joinReads` uses `markedRead` at the existing metric.
  Selection, scanning and reachability are unchanged.

### Checkpoint 599, branchJoin, one charged operand on either side

Pilot 10 of 30. `JoinOperand.pair` splits the occurrence allowance once
and supplies both frames in source order, independent of which side runs
first. Index and range checks consume them in sequence. Field projection
retains the receiver result through both stored lookup and the derived
name write. No existing proofs changed. Ten named obligations remain.

### Checkpoint 598, branchJoin, callable contexts through a negative probe

Pilot 9 of 30. `Boundary.coverJoins` supplies the induction property
`JoinCoverage` at every statement boundary. `JoinOperand.returned`
accounts for an action probe before replaying the expression with
the actual return type. The generic proof replaces the case split in
`Boundary.joinVacant`. The new `projectedJoinVacant` audit checks a
conditional below both tuple projection and Boolean negation without a
slot premise. No new obligations. Ten remain.

### Checkpoint 597, branchJoin, intrinsic and full enclosing checks

Pilot 8 of 30. Unary expressions and tuple projections both use
`JoinOperand.single`. `JoinOperand` now supplies `JoinFrame` at
the selected occurrence, so a parent may check a child with a different
hint, probe it first or stop at its intrinsic stamp. Updated
`IfChain.operand` to derive this stronger result, with no new caller
premises. Existing statement applications are unchanged. Ten remain.

Search under `Pipeline.Surface.Tr.Whole.Records` for both cases:

* At expr `dfebdbf75`, `BodyExprNested.unaryEnd` (theorem
  `BodyExpr.unaryEnd`) and `BodyExprProjection`'s `componentRun`
  extract the actual operand check ending in the parent body output.
  `encloseEither` protects a type slot, not a conversion.
* At stmt `2eddf32c4`, `BodyStmtWindow` offers `Want.LocalRules.expr`
  for disjoint syntax. `BodyStmtProjectionWant` uses unhinted
  projection checks. The selected child may have a hint and spends
  the occurrence itself.
* At whole-bodies `1a4bbc7f2`, `BodyStepLetSlot`'s
  `StatementSlot.negative` preserves `Slots.State` outside revisits.
  A method receiver may run twice. The new frame separates the
  negative action probe from full and intrinsic value checks.

### Checkpoint 596, branchJoin, callable suffix at direct statement boundaries

Pilot 7 of 30. `BodyUse.boundaryRows` takes the reached body,
direct statement position, first branch, scan and child translations.
It derives the checker schedule, type reads and vacancy of all nested
joins, then calls `IfChain.translate` and therefore the shared
`IfRows.translate`. `IfRowChildren` groups the existing two callback
types without changing the provider. No new obligations. Ten remain.
The `Boundary` input comes from `RootSite.boundary` or a direct
statement visit. For an indirect visit `VisitPath.anchored` lifts
type slots, but does not by itself lift the conversion interval.
A child inside an enclosing expression still needs that transport.

### Checkpoint 595, branchJoin, every direct statement boundary

Pilot 6 of 30. `Boundary.joinVacant` also covers guards and
require-let patterns. An action return of a conditional is excluded by
the existing checker dispatch in `Ordinary`. No new obligations.
Ten remain. A conditional below another expression is not yet a
direct boundary. Next connect direct vacancy to the row callbacks.

For the two suffix applications, the exact prefix step is
`BodyStmt.Want.LocalRules.head` in `BodyStmtWindow` at `fd2011adf`
(checked disjoint head to `Across`). The same module supplies
`Want.remaining` for a disjoint suffix. `Want.Window.sides` cuts only
at the RHS span, which cannot select a nested join. The provider
`JoinSuffix.vacant` in `BodyExprVisitEdges` combines those intervals
with `ordinarySuffixRun` from `BodySlotSuffix` and `Want.boundary`
from `BodyStmtBoundary`. The interval allows lexical changes with
the same caller and protects one destination. Instantiate it twice to
cover both lookup tables. The failed direct use of the original
`blockWantVacant` left the fallback table unconstrained for an
instance. The new proof uses the inactive mode for that table.

The earlier [fuzz run](https://github.com/vrai-lang/vrai/actions/runs/50428730192)
at `97073a854` reported no unknown disagreement across 800 programs.

### Checkpoint 594, branchJoin, held-out final value

Pilot 5 of 30. After freezing `eb632fb14`, `JoinOperand.finalValue`
handles the sole new execution step, the checked tail with its actual
hint. `IfChain.tailVacant` applies this at any reached prefix. Existing
proofs and signatures edited for this extension: zero. No new caller
obligations or duplicate interval lemmas. Both applications use
`JoinSuffix.vacant`. Ten named obligations remain, including child
visits and stripped fallback translation in `branchJoin`.

The controls check a nested guard reading an earlier binding, in both
an initializer and a final value. A deliberately colliding span retains
a prior Int-to-Nat conversion despite the Boolean stamp and consumes
one more step. Using a literal alone did not exercise this failure
because the checker narrowed it directly.

### Checkpoint 593, branchJoin, ordinary let initializer

Pilot 4 of 30. Freeze the first application here. `IfChain.letVacant`
takes the checked history, selection, ordinary statement path and
flattening derivation. It gives vacancy at **every** nested span.
`JoinOperand` separates the expression walk from `JoinSuffix`.
The initializer uses the actual binding trace, pattern installation
and remaining statements. No caller premise about a slot or the
surrounding interval, no new admissions. Ten obligations remain.

### Checkpoint 592, branchJoin, committed suffix preservation

Pilot 3 of 30. Generalized `blockWantVacant` to both owner
choices via `BodyStmt.Want.boundary`. `JoinSuffix.before` consumes
a checked head and `JoinSuffix.vacant` obtains the actual suffix
and scope exit from the selected callable. The designated statement
still needs its local occurrence cost and preservation proof. No
new admissions. Ten named obligations remain.

### Checkpoint 591, branchJoin, callable row translation

Pilot 2 of 30. `IfChain.translate` now supplies the checker cursor
and frame to `IfRows.translate`. `VisitPath.joinReads` consumes the
site check from the shared traversal. These two proofs replace the
independent recursion and retire `IfScan.nested`, `IfScan.rowTerm`,
`IfChain.nestedSites` and `IfChain.reads`. The callable budget equation
still needs vacancy. No new obligations, ten remain.

### Checkpoint 590, branchJoin, shared conditional provider

Pilot 1 of 30. The two new audited theorems in `BodyExprIfRows` have
no admissions. No existing proof was edited. Ten named obligations
remain, including the callable application and nested vacancy under
`branchJoin`. The provider is ready for the statement application.

### Checkpoint 589, branchJoin, conversion vacancy outside the selected declaration

`blockWantVacant` uses the committed schedule at the selected address.
The source charge supplies the occurrence budget for the actual block,
and both surrounding intervals preserve the active conversion slot
from its empty initial state. The remaining input is preservation
during that block. This does not require a separate expression check
at a nested join.

### Checkpoint 588, branchJoin, intrinsic exits of enclosing conditionals

`IfChain.walkJoinInner` handles the probe path that stops at
`exprInnerAt`. The same source, mode and conversion table proofs apply
to both the closing loop and the intrinsic stamp. Neither case requires
a successful expected-value check.

### Checkpoint 587, branchJoin, the scan budget excludes conversion at the enclosing check

`IfChain.joinBody` spends the one allowed occurrence on the nested
stamp and proves disjointness of every child in the actual checker run.
`IfChain.walkJoin` also covers the final expected-value check at the
outer span. This proves a local interval. The committed history outside
that interval still has to exclude active writes before `joinReads`
can drop its unmarked-span premise. Ten obligations remain.

### Checkpoint 586, branchJoin, conversion interval through the closing loop

`IfChain.joinInterval` composes the successful checker runs in
order, from the inference seed through the final type writes.
`joinCarries` keeps the declaration sources and recording mode available
after those writes. The interval requires disjoint child visits, without
a disjointness assumption on the list of nested join spans.

### Checkpoint 585, branchJoin, recording intervals in checker order

`IfSeed.recording`, `LaterBranches.recording` and `FinalCheck.recording`
track a protected address through the inference seed, the remaining
guards and arms, and the terminal alternative. An arm used for inference
is charged once at its original visit. All three proofs use the same
block policy. The complete conditional interval remains to be composed.

### Checkpoint 584, branchJoin, preserve both conversion tables at the join

`joinWant` accounts for the entire closing loop as a committed interval.
It permits writes to the protected type slot while proving that neither
conversion map changes. `wantCalls` instantiates the shared checker
induction for the children. The gate verifies 1,609 expression axiom
reports. Ten named obligations remain.

### Checkpoint 583, branchJoin, exclude the inactive conversion table

`SavedAddress.inactiveWant` uses coercion coverage and registry support
to rule out an ordinary fallback for a generated or synthetic visit and
a keyed shadow for an ordinary visit. `SavedAddress.plainOfActive`
reduces the remaining question to the active destination at the saved
address. The gate verifies 1,607 expression axiom reports. Ten named
obligations remain.

### Checkpoint 582, branchJoin, derive retention from the committed expression visit

`VisitPath.joinReads` follows each nested node through the actual enclosing
checker exit and statement boundary. Its saved address and post-join
history discharge the retention input of `IfChain.reads` for every row.
The unmarked-span condition is still explicit. Child visits and stripped
terminal replay also remain for `branchJoin`. The gate verifies 1,605
expression axiom reports. Ten named obligations remain.

### Checkpoint 581, branchJoin, carry a nested write through its enclosing expression

`IfChain.joinDuring` tracks a nested span across the inference seed,
guards, blocks and terminal check before capturing the join. Both the
full and inner-only exits are covered. `IfChain.nodeAt` supplies an
actual nested node for the address. The gate verifies 1,604 expression
axiom reports. Ten named obligations remain.

### Checkpoint 580, branchJoin, isolate nested spans from the checked children

`IfChain.stampCost` charges the nested span to the source occurrence.
`IfChain.stampChildren` uses the remaining budget to exclude that span
from every guard, then block and checked terminal expression. Both this
case and the disjoint-chain proof reuse the same zero-cost argument.
The gate verifies 1,601 expression axiom reports. Ten named obligations remain.

### Checkpoint 579, branchJoin, capture the nested address at join exit

`captureJoin` follows both loops of the actual checker close. It snapshots
the address after every nested span has been stamped and carries the
recording flag. No assumption about a particular inferred branch or a
distinct list of sites is needed. The gate verifies 1,599 expression axiom
reports. Ten named obligations remain.

### Checkpoint 578, branchJoin, retain saved addresses through the final lookup

`SavedAddress.joinRetained` derives the statement lane’s conditional
retention condition from a saved address and the checker history after
the join. `keepTypeConflict` covers later pattern writes to the same
conflict table. Ordinary writes use the absence of a keyed shadow.
The gate verifies 1,598 expression axiom reports. Ten named obligations remain.

### Checkpoint 577, branchJoin, recover row reads from retained join writes

`IfChain.nestedSites` recovers each scan site from the expected-type scan
under unmarked nested spans. `IfChain.reads` combines those sites with
the statement proofs `Conditional.closeWrites` and `Retained.read`.
Retention and absence of conversion marks are still inputs. The gate
verifies 1,596 expression axiom reports. Ten named obligations remain.

### Checkpoint 576, branchJoin, translate a flattened conditional suffix

For nested statement rows, `BodyExpr.IfScan.rowTerm` in
`BodyExprVisitEdges.lean` works with any function environment and no
expression path. It needs an unmarked row, its type read, an expected-type
scan and the three child terms. `IfChain.translate` iterates it over the
checked schedule. The guard and block callbacks see a `RowTail`, the
checked prefix and suffix, the entry and post-guard frames, and exact
budgets. `BranchCheck.framed` and `FinalCheck.framed` in
`BodyExprCoverage.lean` select the seed or current entry for the child.

This proves composition. The expression application still needs nested
reads, child visits and the stripped terminal case. The gate verifies
1,594 expression axiom reports. Ten named obligations remain.

### Checkpoint 575, branchJoin, keep syntax and checker prefixes aligned

`RowTail.chain` reconstructs the shared conditional chain from a source
prefix and the unpeeled suffix. `LaterBranches.snoc` extends the checker
prefix by its matching guard and block. Prefix lengths distinguish repeated
rows without comparing spans. The gate verifies 1,593 expression axiom
reports. Ten named obligations remain.

### Checkpoint 574, branchJoin, translate one nested row at the scanned budget

`IfScan.nested` extracts a row at scanner depth one lower and translator
fuel two lower. `IfScan.rowTerm` builds the expected-type conditional from
its guard, then block and remaining term at that budget. This step is
independent of the checker schedule and works with any function environment.
The gate verifies 1,591 expression axiom reports. Ten named obligations remain.

### Checkpoint 573, branchJoin, select the actual branch and terminal frames

`BranchCheck.framed` and `FinalCheck.framed` give the checked run, entry
frame, result layout and exact relation to the seed or current interval.
Both work with arbitrary caller environments. The gate verifies 1,589
expression axiom reports. Ten named obligations remain.

### Checkpoint 572, branchJoin, transport frames across flattened rows

`BranchCheck.transport` preserves the caller frame when a seed is reused
or a checked block exits. `LaterBranches.transport` threads this through
the guard and block schedule for any suffix, without an expression visit.
The gate verifies 1,587 expression axiom reports. Ten named obligations remain.

### Checkpoint 571, branchJoin, derive the remaining checker schedule

`IfFirst.flattened` recovers the nonempty later rows, their actual
checker states, the terminal check and the final nested type writes.
`IfChain.replay` keeps the terminal alternative’s original check
whether it ran before the first guard or after the last block.
This establishes checker order and layout evidence. Translation of
the remaining rows and the stripped wrapper is still open.
The gate verifies 1,585 expression reports. Ten named obligations remain.

### Checkpoint 570, branchJoin, recover later checks in source order

`SeedSlots.laterBranches` inducts on the actual checker loop. It
recovers each guard and its fresh or seeded branch, keeping the
inferred hint through the suffix. `laterRows` maps the range starting
at index one back to the source rows after the leading branch.
The gate verifies 1,582 expression reports. Ten named obligations remain.

### Checkpoint 569, branchJoin, preserve pending seeds through each row

`SeedSlots.filled` advances over a fresh block result without losing
a later seed. `SeedSlots.skipped` advances over a reused result.
`BranchCheck.checked` recovers the checked block, its original state
and layout agreement for either route. The gate verifies 1,580
expression reports. Ten named obligations remain.

### Checkpoint 568, branchJoin, recover seed checks at every pending index

`IfSeed.prepared` and `IfChain.prepared` retain the initial results
array. `SeedSlots` identifies each populated row with its successful
unhinted block check and records the analogous fact for a terminal
else seed. The original resume results are projections. The gate
verifies 1,577 expression reports. Ten named obligations remain.

### Checkpoint 567, branchJoin, recover the next flattened row

`IfFirst.nextRow` identifies the next guard and block when the
alternative is another conditional. The checker’s seed still refers
to the original array, including the leading row. `blockInferred`
is now available for layout agreement in the remaining rows.
The gate verifies 1,575 expression reports. Ten named obligations
remain.

### Checkpoint 566, branchJoin, discharge the first arm in the sketch

`BodyUse.checkedIf` combines guard translation with the checked first
branch and the existing terminal else cases. The sketch now requests
a fallback term only for a flattened else-if chain or a stripped empty
block with a recorded destination. The gate verifies 1,573 expression
reports. Ten named obligations remain, including `branchJoin`.

### Checkpoint 565, branchJoin, translate the first then block at the joined layout

`BodyUse.thenTerm` runs the checked suffix induction after the guard.
It uses the actual scan budget for the first block and the first
branch’s layout agreement with the join. Name and destructuring
bindings use the same statement translation. The gate verifies 1,572
expression reports. Ten named obligations remain.

### Checkpoint 564, branchJoin, derive the first branch’s binding context

`BodyUse.thenLets` follows the inference seed, guard and scope entry
to the actual branch state. It carries each initializer’s cache through
the remaining rows, conditional exit and enclosing visit. The scan
supplies the annotation reads. The gate verifies 1,571 expression
reports. Ten named obligations remain.

### Checkpoint 563, branchJoin, cover initializer positions before translation

`Anchored.thenPosition` encloses every checked initializer and the
tail in the first then block. This covers the point where annotation
replay still has to determine which translation route to take.
`Anchored.ifThen` applies the same result in the visited lexical scope.
The gate verifies 1,570 expression reports. Ten named obligations remain.

### Checkpoint 562, branchJoin, share the value-block scan

`VisitScan.scannedBlock` recovers the positive suffix depth and caller
from the block scan itself. It accepts both the first then arm and a
standalone block. `nestedScan` now projects the latter through the
shared proof. The gate verifies 1,569 expression reports. Ten named
obligations remain.

### Checkpoint 561, close nestedBlock

`BodyUse.checkedBlock` proves translation at the checked result layout
for every unmarked block. The sketch now uses this rule directly for
the entire block case, including empty blocks, annotations and nested
destructuring. Only visited expressions invoke the induction hypothesis.
Marked conversions remain under the separate `effectiveMeet` obligation.
The gate verifies 1,568 expression reports. Ten named obligations remain.

### Checkpoint 560, nestedBlock, recover statement inputs at block entry

`BodyUse.nestedInputs` extracts the checked scope and actual suffix
scan from a visited block. The expression hypotheses supply children
only at visited positions. This produces the statement lane’s inputs
for the existing block translation. The gate verifies 1,567 expression
reports. Eleven named obligations remain.

### Checkpoint 559, nestedBlock, follow the checked suffix through pattern bindings

`LetContext.suffix` inducts on the statement list. Each step uses the
checked initializer and continues under the actual binding move, with
one fuel step for a name and two for a destructure. The terminal visit
also supplies the tail type for every wrapper with the same caller.
The gate verifies 1,566 expression reports. Eleven named obligations
remain.

### Checkpoint 558, nestedBlock, build statement children for both binding forms

`nestedName` uses the single-name extension. `nestedDestructure`
uses the matcher’s temporary and ordered bindings, together with the
tail read in the outer context. Both recover the actual binding from
the statement child’s checker evidence. The gate verifies 1,565
expression reports. Eleven named obligations remain.

### Checkpoint 557, nestedBlock, align initializer and pattern checks

`initializerUnique` identifies the hint, result type and post-binding
state across decompositions of one checker run. `VisitScan.patternSuffix`
aligns the scanner slot with that initializer and gives the two-step
suffix budget and room for the tail. The gate verifies 1,563 expression
reports. Eleven named obligations remain.

### Checkpoint 556, nestedBlock, connect initializer caches to the final state

`BodyUse.letCaches` joins the block and enclosing intervals for each
checked position. `BodyUse.enterLets` packages that result with the
callable scope and scanner reads. `LetContext.afterLet` carries them
through a checked binding, and `LetContext.initializer` uses them
without a separate cache premise. The suffix induction still has to
combine the initializer and tail translations. The gate verifies
1,561 expression reports. Eleven named obligations remain.

### Checkpoint 555, nestedBlock, derive retention from each expression exit

`VisitPath.exitHistory` carries both the ordinary recording interval
and generic instance lookups through the existing induction over
expression positions. It handles skipped binary prefixes, both
conditional schedules and binding suffixes. `VisitPath.afterExit`
projects the existing table result. Replay uses the same projection
for tuple entries and branches. The gate verifies 1,557 expression
reports. Eleven named obligations remain.

### Checkpoint 554, nestedBlock, retain generic instances through enclosing checks

`ExitHistory.value` covers the intrinsic and full expression exits.
The match scrutinee, remaining row checks, explicit initializers and
conditional closing checks now retain generic lookups too. The gate
verifies 1,554 expression reports. Eleven named obligations remain.

### Checkpoint 553, nestedBlock, retain generic instances across statement boundaries

`boundarySuffix` now uses the recorded statement suffix from
`StmtPath.indexes`. The checker flags still exclude struct lets.
`Boundary.followed` keeps the instance entries alongside the ordinary
recording tables through the remaining statements and callable exit.
The gate verifies 1,549 expression reports. Eleven named obligations remain.

### Checkpoint 552, nestedBlock, preserve annotation caches until block exit

`LetPosition.blockCaches` follows the checked initializer, pattern
bindings, remaining statements, tail and scope exit. It retains
both alias and generic instance entries. The enclosing expression
still needs the interval from block exit to the model’s final state.
The expression gate verifies 1,546 reports. Eleven named obligations
remain.

### Checkpoint 551, nestedBlock, use checker positions for initializer translation

`Anchored.letSites` derives the checker positions of a block.
`LetSites.afterLet` carries them through the actual move. With the
cache interval after the annotation, `LetSites.initializer` derives
replay, the scan site, the successor frame, tuple targets and the
typed child term. Deriving that interval and composing the suffix
children remain open. The gate verifies 1,543 expression reports.
Eleven named obligations remain.

### Checkpoint 550, nestedBlock, recover the checked position before routing

`LetPosition` follows just the successful binding prefix and annotation.
`Anchored.letPosition` therefore establishes enclosure before choosing
the Nat conversion route. Expression visits project to these positions.
The five checks for the run, occurrence costs and slot retention now
audit the generalized proofs. The gate verifies 1,540 expression reports.
Eleven named obligations remain.

### Checkpoint 549, nestedBlock, descend past a checked destructuring let

`NameChildren.afterPattern` combines the pattern frame and its total
matcher with the induction hypotheses for the suffix two steps later.
`NameReads.afterLet` preserves declaration and conversion reads in the
new locals through caller agreement. The expression gate verifies
1,537 reports. Eleven named obligations remain.

### Checkpoint 548, nestedBlock, recover tuple targets at every visit

`VisitPath.tupleTargets` carries the statement lane’s tuple-slot
invariant through the expression scope proof. Match arms, temporary
allocations and earlier destructuring lets all preserve the provenance
required by `Frame.nestedPattern`. The expression gate verifies 1,534
reports. Eleven named obligations remain.

### Checkpoint 547, nestedBlock, follow checked pattern moves in later visits

`NameVisit.later` follows the actual binding run and a value
`BodyStmt.Move`. Names cost one step. Wildcards and tuple bindings
cost two and carry the matcher's resulting context. The scanner,
recording and local-visibility proofs follow both moves. The quantifier
consumer uses `NameVisit.scope`. The nested range control derives the
name move from the original predicate premises. The expression gate
verifies 1,533 reports. Eleven named obligations remain.

### Checkpoint 546, nestedBlock, use the callable scope at nested annotations

`VisitPath.enterScope` transports the scope across block entry and
`CallableScope.afterLet` handles the actual value move, including tuple
bindings. `NameReads.scopedReplay` now needs only the cache interval
after annotation in addition to the checked frame, scope and reads.
Later expression visits still require single names. The expression gate
verifies 1,531 reports. Eleven named obligations remain.

### Checkpoint 545, nestedBlock, derive callable type scope at every expression visit

`VisitPath.callableScope` starts from the committed statement path,
including the failed action probe for an ordinary return. It transports
the entry substitution, receiver and locked indexes through the shared
prefix induction at the actual caller key. The expression gate verifies
1,528 reports. Eleven named obligations remain.

### Checkpoint 544, nestedBlock, keep type scope across individual checker operations

`CallableScope` pairs the callable entry with the substitution,
receiver type and locked declaration indexes needed for an annotation.
The statement checker log supplies every prefix rule. The expression
gate verifies 1,526 reports. Eleven named obligations remain.

### Checkpoint 543, nestedBlock, share the prefix traversal across callable invariants

`VisitPrefix.through` transports a property indexed by the callable
key from the checked boundary to the selected child. It follows the
existing constant-cache traversal, including inferred operand order,
record field prefixes and nested patterns. `ConstantCache.atPath`
now supplies the cache preservation rules to that induction. The
expression gate verifies 1,524 reports, including the generalized
written-field proof. Eleven named obligations remain.

### Checkpoint 542, nestedBlock, reduce annotation replay to callable and cache history

`NameReads.replay` applies the statement family's annotation agreement
proof at the actual nested checker depth. It needs the callable's
substitution and receiver, stable lookup indexes and cache retention
from the end of the annotation. Deriving those inputs along nested
visits remains open. The expression gate verifies 1,522 reports.
Eleven named obligations remain.

### Checkpoint 541, nestedBlock, connect the initializer visit to the statement child

`NameChildren.initializer` obtains the compatible recorded type from
the enclosed checker run, dispatches the recursive visit and returns a
`LetChild` at the suffix budget less one. It also returns the frame
and match scope needed by the pattern. The enclosing proof still has
to supply the pre-visit enclosure, annotation agreement and the visit
after a non-name binding. The expression gate verifies 1,521 reports.
Eleven named obligations remain.

### Checkpoint 540, nestedBlock, share initializer children with the named-let proof

`DirectAnn.child` and `NameRoute.child` expose the replayed hint and
the statement family's `LetChild`. The named-let translation consumes
that evidence through `BodyStmt.letTerm`. The direct, scalar Nat and
nested Nat branches retain their fuel indices. The expression gate
verifies 1,520 reports. Eleven named obligations remain.

### Checkpoint 539, nestedBlock, classify the destination before descending into the initializer

`VisitScan.initializerSite` extracts the layout check even for an
immediate operand. Given annotation agreement and the committed slot,
`NameReads.route` selects the direct or Nat destination cost and proves
the required layout equality by compatibility. Recovering these inputs
before the recursive visit remains open. The expression gate verifies
1,519 reports. Eleven named obligations remain.

### Checkpoint 538, nestedBlock, recover declaration and conversion scans for every initializer

`VisitScan.initializerReads` retains the scanner's declaration source
and projects the suffix at each let. It recovers annotation replay and
the unmarked Nat conversion check even after a tuple pattern. The
expression gate verifies 1,517 reports. Eleven named obligations remain.

### Checkpoint 537, nestedBlock, derive the terminal child and enclosing tail reads

`NameChildren.terminal` uses the empty suffix visit for the recursive
translation and its committed check for every preceding wrapper with
the same caller. The expression gate verifies 1,516 reports. Eleven
named obligations remain.

### Checkpoint 536, nestedBlock, recover the wildcard and tuple transitions

`Frame.nestedPattern` uses the statement proofs for wildcard and tuple
bindings and returns a total `BodyStmt.Move` with the pattern's actual
temporary environment and successor frame. Connecting that transition to
later visits and deriving the nested children remain open. The expression
gate verifies 1,515 reports. Eleven named obligations remain.

### Checkpoint 535, nestedBlock, recover the committed initializer and tail reads

`Enclosed.bindingRead` follows the actual check to its surviving type
write and proves compatibility with the checked result. Tuple
destructuring needs this stronger fact for individual components.
`Enclosed.tailRead` recovers the tail layout in the caller before the
pattern added locals. The expression gate verifies 1,514 reports.
Eleven named obligations remain.

### Checkpoint 534, nestedBlock, visit the initializer of every let pattern

NameVisit.rhs now follows a checked initializer before any pattern
writes, including wildcard and tuple patterns. The existing slot
retention and scanner induction apply at that input. The continuation
still needs the pattern-specific scope. Eleven obligations remain and
the gate verifies 1,512 expression reports.

### Checkpoint 533, nestedBlock, split the scanner at an arbitrary value binding

VisitScan.bindingHead recovers the accepted annotation, initializer scan
and the pattern scan for every non-simple let. The suffix keeps the
actual cost, one step for a name or two for destructuring. The gate
verifies 1,512 expression reports. Eleven named obligations remain.

### Checkpoint 532, nestedBlock, recover the statement scan depth

VisitScan.nestedScan uses the tail visit to exclude a zero suffix depth.
BodyUse.nestedTerm applies the statement family’s Nested.block at the
resulting depth. It still requires the suffix children, including the
destructuring pattern and continuation. The gate verifies 1,511
expression reports. Eleven named obligations remain.

### Checkpoint 531, recordFields closed through selected arm visibility

Both match routes use ScopedDescent.plannedBranches in BodyExprIndices.
ArmScan.checkedPlan supplies the reverse visibility proof for the very
row it selects, including ordered retries and repeated arm bodies.
SelectedArmScan retains it alongside the local scan and strict budget.
VisitPath.locals now derives reverse visibility at every expression
scope. The frozen reachability and selection interface is unchanged.

BodyUse.checkedRecord translates struct and named variant initializers
including shorthand, explicit fields and struct spreads. The expression
sketch applies it without a pending-row exception. The gate verifies
1,509 distinct expression reports. Eleven named obligations remain.

### Checkpoint 530, recordFields, recover the arm schedule exit

ArmSchedule.exit reconstructs the enclosing checker result for any
nonempty schedule, including an out-of-order seed. This lets the older
match helper use the same final tables as the row selection proof.
The gate verifies 1,506 expression reports. Twelve obligations remain.

### Checkpoint 529, recordFields, dispatch on the committed row construction

BodyUse.allRows follows the checker into either struct or variant
translation. The remaining shorthand case needs reverse visibility
through the selected match arm. The gate verifies 1,505 expression
reports. Twelve obligations remain.

### Checkpoint 528, recordFields, whole structs and spreads

BodyUse.writtenStruct translates whole rows and updates. Variable bases
stay in scope. A computed base is translated once and bound before
translating the explicit fields. The gate verifies 1,504 expression
reports. Twelve obligations remain.

### Checkpoint 527, recordFields, struct layout and field budget

BodyUse.writtenLayout retains the struct declaration through the field loop
and any spread. It recovers the tuple layout, unique field names and exact
field scan at the expression budget. The gate verifies 1,503 expression
reports. Twelve obligations remain.

### Checkpoint 526, recordFields, derive the explicit child translations

BodyUse.writtenValues applies the expression induction to every
explicit field, including the deeper scope for a computed spread.
The slot and checker hint settle the bit-vector shortcut. A nested
Nat destination uses the conversion scan from the written entry.
BodyUse.braceTerm now derives the child translations. Reverse
visibility for shorthand names is still required.

The gate verifies 1,502 expression reports. Twelve obligations
remain.

### Checkpoint 525, recordFields, enter the selected written child

The expression-local Slot.written includes a checked WrittenField
in either construction route. BodyUse.writtenChild obtains that
position from the actual initializer check, using field uniqueness
to recover its hint and layout. All slot projections cover this
case, including cache persistence and the interval after the child.
The frozen shared interface is unchanged.

The gate verifies 1,501 expression reports. Twelve obligations
remain. Destination translation, shorthand visibility and the
final row dispatch still belong to recordFields.

### Checkpoint 524, recordFields, preserve the lexical frame at a written field

writtenPrefix composes the route into the declaration with
the prefix of the actual row checks. It preserves the caller,
recording flags and visible scope even through earlier shorthand
lookups. The gate checks 1,499 expression reports. Twelve named
obligations remain.

### Checkpoint 523, recordFields, enclose the checked initializer

Anchored.written follows the actual selected field from the
records proof. A shorthand uses the path check, and a named
variant writes its constructor tag after the field loop. The
proof retains the selected slot across both and across optional
spreads. The gate checks 1,498 expression reports. Twelve
obligations remain.

### Checkpoint 522, recordFields, allocation bounds for written fields

writtenIndices follows the records lane’s WrittenField through
generic instantiation, optional constructor lookup and each earlier
shorthand or explicit check. The chosen field type is allocated
before the child runs. The gate checks 1,497 expression reports.
Twelve obligations remain.

### Checkpoint 521, recordFields, recover both construction routes

The scanner requires a nominal owner at the expression span.
BodyUse.braceConstruction combines that read with type history
and the records checker inversion to recover the original row
or named variant at the depth of the field checks. The gate
checks 1,496 expression reports. Twelve obligations remain.

### Checkpoint 520, recordFields, variant translation in declaration order

BodyUse.braceTerm obtains the row scan from the expression visit,
orders the fields through BodyUse.orderedFields and injects the
payload at the recorded tag. It still requires child translations
for the explicit fields and evidence that the enclosing scope
reflects missing locals. The sketch retains recordFields for the
whole pending case. The gate checks 1,495 expression reports.
Twelve named obligations remain.

### Checkpoint 519, recordFields, preserve the constructor write

BodyUse.braceRead derives the exact constructor read after the
initializer loop. The scan rejects a resolution clash, and the
recorded nominal type excludes the direct struct route. The proof
uses the original owner even when a field extended the checker
tables. The gate checks 1,494 expression reports. Twelve obligations
remain.

### Checkpoint 518, recordFields, named payload at the final declaration

BodyUse.bracePayload applies the shared payload proof after the
initializer type arguments. It uses the expression path indices and
the suffix from the end of the body, so it also covers an inner
operand. This starts the named-variant branch of recordFields. The
gate checks 1,493 expression reports. Twelve obligations remain.

### Checkpoint 517, constReplay, constructor scan and argument fuel

Checkpoints 516 and 517 target constReplay. The name scan rules out
a resolution conflict at the span used by SomePayload.recorded.
When the recorded constructor is Some, the actual argument scan
uses the element destination and leaves more than three units in
the call budget. This does not yet translate the argument. The gate
checks 1,492 expression reports. Twelve named obligations remain.

### Checkpoint 516, committed call resolution

`callNameCost` pays for the callee name through the argument walk. `SomePayload.recorded` follows the constructor write through the enclosing operand and assignment interval to the selected recording, conditional on the scanner's conflict check. Deriving that check and the destination budget from the scanner remains next.

Merged whole-bodies through `e1dec0942` and retained both probe names in BodyExprPairs for their existing users. The focused gates check 1,491 expression and 1,323 layout reports. Twelve named obligations remain.

### Checkpoint 515, argument slots across the constructor write

`ConstantRegion.atBody` now covers intrinsic visits as well as full checks. `SomePayload.region` uses the shared argument interval to derive the child's indexed hint, recording and vacancy evidence, and conversion pairs. The call still needs its recorded resolution, scanner budget and translation from that child.

Merged whole-bodies through `1e899f857`. The focused gates check 1,489 expression and 1,316 layout reports. Twelve named obligations remain.

### Checkpoint 514, constructor selected before callable registration

`installedCall` now keeps the constructor selection, argument check and resolution write as `SomePayload` when the lookup succeeds. `shadowReplay` supplies the corresponding expression body exit. Even when the lookup installs a callable, `ComparisonRest.sibling` retains the exact checked child and the write that followed it. This does not assume the callable table stayed fixed. The expression gate checks 1,487 reports. Twelve named obligations remain.

### Checkpoint 513, selected option payload

`someIndex` recovers constructor index 1 from the qualified lookup and its spelling. `oneArgument` recovers the single checked expression, its exact hint, fuel and exit from a successful unary argument check. The expression gate checks 1,486 reports. Twelve named obligations remain.

### Checkpoint 512, scope and constructor spelling

`someSuffix` proves that the scoped final identifier of a qualified Some spelling cannot be None. This uses the actual suffix of the printed path and allows arbitrary identifier text. It lets the shadowed case follow the constructor selected before argument checking. The expression gate checks 1,484 reports. Twelve named obligations remain.

### Checkpoint 511, paired operand replay after qualified lookup

`PairEdge.afterAlias` keeps the original left and intrinsic right checks and records the lookup and full right check at its exit. `Smaller.nonScalar` uses this edge with `afterLookup`, preserving the parent interval and the same decreasing fuel bound. Among calls, only a constructor hit with a newly appearing callable at that same key remains in `ComparisonRest.sibling`. Conditional operands are separate.

The expression gate checks 1,483 reports. Twelve named obligations remain.

### Checkpoint 510, range origins at the qualified lookup exit

`installedCall` derives the result indices immediately after the first lookup from either a constructor hit or a function signature after a miss. `shadowReplay` rebuilds the full operand check there when no newly installed callable shadows a constructor. `ComparisonRest.sibling` carries this evidence for the next induction step. Integration with the paired operand interval remains open.

Merged whole-bodies through `fa1cec388`. The focused gates check 1,483 expression and 1,304 layout reports. Twelve named obligations remain.

### Checkpoint 509, option call at the cached exit

`qualifyAfter` preserves the qualified key. `callAfter` replays the call from the lookup exit under any option hint when a new callable does not shadow a successful constructor. A lookup miss can use a newly available function directly. The expression gate checks 1,483 reports. Twelve named obligations remain.

### Checkpoint 508, repeated qualified alias lookup

`lookupAgain` uses the checker’s alias cache write and read laws to repeat a first lookup from its exit. The run chooses the same constructor or misses again, with no further state change. The expression gate checks 1,481 reports. Twelve named obligations remain.

### Checkpoint 507, operand interval after constructor lookup

`afterLookup` moves the operand region to the lookup exit and preserves both recorded and vacant slots. `lookupIndex` proves the returned constructor type is indexed there, even if alias evaluation established range origins. The expression gate checks 1,480 reports. Twelve named obligations remain.

### Checkpoint 506, range evidence in the remaining alias call

`compatibleIndices` follows the mutual induction for compatibility
including tuple components. Nominal indices transfer from the sibling
hint once the source ranges have origins. `newRangeAt` shows that a
remaining call must contain a range with an origin at the inner exit
and none at entry. This is a difference in origin evidence and does
not assume a particular endpoint was inserted.
The expression gate checks 1,478 reports. Twelve named obligations remain.

### Checkpoint 505, qualified Some constructor replay

`shadowReplay` feeds qualified constructors into the same smaller
operand job as installed functions whenever the return type is indexed
at entry. This includes every cached alias. A residual call now requires
a qualified alias cache miss and a result type lacking an entry index.
The other sibling case is conditional. The test checks equality with
`Option::Some` against an Option Nat alias on first use and a cache hit,
including the constructor, payload, missing conversion and translation.
The expression gate checks 1,475 reports. Twelve named obligations remain.

### Checkpoint 504, one option call replay rule

`optionCallRun` handles a replacement option hint for either Some
spelling and retains the bare replay rule for ordinary names. The
function branch of `installedCall` now uses the same rule that
preserves alias lookup and constructor argument checking.
The expression gate checks 1,475 reports. Twelve named obligations remain.

### Checkpoint 503, qualified alias cache at lookup entry

`lookupChange` shows that a state change in bare constructor lookup
requires a two-segment scoped path, an alias at its qualified type key,
and a cache miss at that same key. It uses `Pass.aliasCached` for hits.
The expression gate checks 1,475 reports. Twelve named obligations remain.

### Checkpoint 502, constructor replay under any option hint

`optionRehint` takes a successful bare constructor lookup back to
any option hint at the identical exit. Qualified alias evaluation
can change the state. The proof retains that change on both runs.
The expression gate checks 1,474 reports. Twelve named obligations remain.

### Checkpoint 501, scoped singleton Some

When no callable is installed, conversion excludes returning the exact
hint. The constructor lookup therefore also succeeds unhinted.
`bareLookup` excludes a scoped path consisting of Some alone, including
an import that leaves just that segment. Qualified constructor and alias
lookup remain separate. The expression gate checks 1,473 reports.
Twelve named obligations remain.

### Checkpoint 500, installed Some replay in the shared induction

`shadowReplay` recovers the full check with the installed return type
as hint. `PairEdge.inner` keeps the actual sibling run and requires the
replacement check to produce that exact value and state. The recursive
step uses the existing smaller operand budget. The remaining sibling
cases are conditionals and Some spellings whose qualified callable key
is absent at entry. The expression gate checks 1,472 reports. Twelve
named obligations remain.

### Checkpoint 499, Some shadowing

`installedCall` separates a missing qualified key from an installed
function. In the latter case its return type is already valid at entry
and every option hint preserves the call result and state. The checker
control exercises both Some spellings in equality. Bare inference
produces Option Int and drops the function resolution. An Option Nat
hint keeps the function and its result. The expression gate checks
1,471 reports. Twelve named obligations remain.

### Checkpoint 498, option-hinted call dispatch

`optionCallRun` replays calls with the same result and state when
constructor lookup does not return the hinted option and the path
does not trigger inferred Some. `callShadow` narrows the remaining
calls in `PendingSibling` to the two Some spellings. The expression
gate checks 1,470 reports. Twelve named obligations remain.

### Checkpoint 497, option lookup misses

`optionLookup` extends constructor replay to a successful lookup
that returns no constructor. This keeps the state for the subsequent
callable lookup, including effects of qualified alias resolution.
The expression gate checks 1,468 reports. Twelve named obligations remain.

### Checkpoint 496, Calls with a converting sibling hint

`callHint` proves that a converting hint outside options leaves the
checker call unchanged. `callPending` narrows the remaining call to a
path callee with an option hint. The special Some dispatch still needs
separate treatment. The gate checks 1,467 reports. Twelve named
obligations remain.

### Checkpoint 495, Struct and variant comparison siblings

`structExit` uses the records construction trace. Nominal results cannot
convert. Paths and brace constructors now share `ctorTarget`, which
isolates the only possible converting constructor result. In that case
`optionStructRun` contradicts dependence on the hint. Only calls and
conditionals remain in `PendingSibling`. The gate checks 1,465 reports.
Twelve named obligations remain, including `constReplay`.

### Checkpoint 494, Option hints on brace constructors

`optionStructRun` replays the full struct checker without the option hint
when its result differs from that hint. The owner lookup takes the same
route, and `optionCtorRun` recovers the identical constructor and checker
state before the variant fields. The gate checks 1,462 reports. Twelve
named obligations remain.

### Checkpoint 493, Typed set chains

`setSpine` follows the first full check and every later accumulator
in `TypedOp.Spine`. The set probe leaves a sibling hint unchanged, so
the first operand starts with no coercion to that hint. `setStep`
preserves the invariant. `binaryExit` uses the recovered spine to remove
binary operators entirely from `PendingSibling`. Structs, calls and
conditionals remain. The gate checks 1,460 reports. Twelve named
obligations remain.

### Checkpoint 492, Set accumulator widening

`siblingFixed` proves idempotence of sibling widening. `widenExit` shows
that widening the source preserves the absence of coercions to a fixed
target, including map keys and values and every nested tuple component.
`setStep` uses it when union widens a set accumulator. Difference and
intersection retain its type, and concatenation fails on sets. The gate
checks 1,457 reports. Twelve named obligations remain.

### Checkpoint 491, Binary operators that read collection hints

`binaryHint` recovers the identical unhinted checker run unless the
operator belongs to `TypedOp` and the hint is a set or sequence.
`binaryPending` rules out sequence hints by compatibility. The binary
alternative in `PendingSibling` now carries the operator classification
and a set hint. Proving preservation across the typed accumulator is
still open. The gate checks 1,454 reports. Twelve obligations remain.

### Checkpoint 490, Match results in right operands

`matchExit` uses `BodyRecords.valueMatchTrace` to identify the result of
a match with a supplied hint. The arm loop keeps that type. For a guarded
match, `guardedRefused` derives a contradiction from the expected scan at
the right operand. `PendingSibling` now lists only binaries, structs,
calls and conditionals. The gate checks 1,452 reports. Twelve named
obligations remain, including `constReplay`.

### Checkpoint 489, Numeric hints at intrinsic comparisons

A pending conversion excludes bit-vector, rational and float destinations.
`numericHint` uses this to show that integer and float literals and unary
operators run identically without the hint. These cases use the unhinted
child in the existing fuel induction. The gate checks 1,450 reports.
Twelve obligations remain.

### Checkpoint 488, Map comprehension results

`mapProjection` recovers the full projection check for the single-name
and tuple-key routes of `mapOfAt`. The latter can infer the key without
a hint. `mapOfExit` uses map compatibility to exclude a key conversion
and the projection check to exclude a value conversion. No comprehension
remains in `PendingSibling`. The expression gate checks 1,449 reports.
Twelve named obligations remain.

### Checkpoint 487, Set and sequence comprehension projections

`collectExit` follows the binders and optional filter to the full element
check for both comprehension kinds. For a matching container hint, the
element leaves no conversion. For other hints the container conversion
test is false. `pendingSibling` removes both forms. The expression gate
checks 1,447 reports. Twelve obligations remain.

### Checkpoint 486, Block tails and remaining comparison operands

`checkedBlockExit` follows all bindings to the full check of the tail.
Returning from the scope preserves its type, including when the checker
drops literal data. `pendingSibling` excludes blocks and the previously
handled operands by cases on the checker syntax. The remaining forms
are integer and float literals, unary and binary expressions, three
comprehensions, structs, calls, conditionals and both match forms.
The gate checks 1,446 reports. Twelve obligations remain.

### Checkpoint 485, Tuple components consume their hints

`checkedExit` proves that a successful full check leaves no pending
coercion to the expected type. `checkedItems` applies this along the
state-threaded list of tuple components. Equal arities use those checks,
and unequal arities fail the length test in `needsCoerce`. This removes
tuple literals from `ComparisonRest.sibling`. The gate checks 1,444
reports. Twelve named obligations remain.

### Checkpoint 484, Exclude converting set, sequence and map literals

`collectionExit` reuses the quantified set and map results. Nonempty
sequences require compatible elements without coercion. Empty sequences
take the requested type directly. `siblingCollection` applies these facts
to the right operand of a left-first pair. The gate checks 1,442 reports.
Twelve named obligations remain.

### Checkpoint 483, Eliminate paths from the converting sibling residual

`siblingPath` now rules out every path in the residual comparison.
A constructor that returns the option hint has no conversion. For
any different returned type, `optionPathRun` contradicts dependence
on the hint. `Smaller.nonScalar` supplies `notPath` to the remaining
comparison case. The gate checks 1,440 reports. Twelve obligations
remain.

### Checkpoint 482, Option hints through the enclosing path

`optionPathRun` lifts constructor selection through the atom,
constant and local branches of `pathExprAt`. When the returned
constructor type differs from the option hint, dropping the hint
preserves both the value and checker exit. The gate checks 1,440
reports. Twelve obligations remain.

### Checkpoint 481, Option constructor selection without a hint

`optionCtorRun` proves that an option hint can change a successful
constructor selection only when the checker returns the hinted type
itself. The proof preserves the exit state through qualified type
aliases. Lifting this result through the enclosing path check remains.
The gate checks 1,439 reports. Twelve obligations remain.

### Checkpoint 480, Contextual sibling paths

`siblingPath` excludes visible locals using the paired child scope
and excludes scoped constants by `constHint`. Atoms and nominal
constructors cannot request the sibling conversion. The remaining
hint-dependent path therefore has option type. The intrinsic
translation for that branch is still open. The gate checks 1,438
reports. Twelve obligations remain.

### Checkpoint 479, Hint independence for scoped constant reads

`constHint` follows the local check and the actual scoped constant
lookup. Both occur before atom and constructor selection. Changing
the hint preserves the entire checker result even when a local
shadows the scoped constant. The gate checks 1,437 reports. Twelve
obligations remain.

### Checkpoint 478, Replay hint-independent inner operands

`Smaller.nonScalar` now applies the same comparison proof to a
reconstructed right check when its body run is unchanged. The edge
keeps the intrinsic check and requires the same checker value and exit
from the unhinted check. The residual comparison requires an actual
difference between the body runs. The gate checks 1,436 reports.
Twelve obligations remain.

### Checkpoint 477, Recover full checks without an added conversion

`intrinsicUnhinted` reconstructs a full expression check at precisely
the intrinsic sibling exit when removing the hint leaves the checked
body unchanged. `ignoresHint` proves that condition for projections,
indexing, method calls, generic paths, ranges and quantifiers. The
gate checks 1,436 reports. Twelve obligations remain.

### Checkpoint 476, Cache preservation through an intrinsic sibling

`PairEdge.beforeInner` retains the left operand through the actual
right-side `exprInnerAt` and the enclosing result. `PairEdge.inner`
retains the right operand at its own exit. `siblingLayouts` constructs
both edges, so the cache and recording owner proofs cover this checker
order without adding an expected write. The gate checks 1,434 reports.
Twelve obligations remain.

### Checkpoint 475, Intrinsic sibling recording and common comparison layout

`siblingLayouts` splits the checker interval at the end of the left
operand. The intrinsic recording on the right supplies its exact type.
The successful expected scan and sibling compatibility give both
operand layouts. `Smaller.nonScalar` derives these facts before returning
the residual comparison. Translating the inner-only operand is still
open under `constReplay`. The gate checks 1,434 reports. Twelve
obligations remain.

### Checkpoint 474, Set inclusion from the shared fuel induction

`Smaller.nonScalar` uses the inferred layout from the actual pair
order to select the set branch. Both ordinary replay and replay under
the right-set temporary now come from `Smaller.children`. This removes
the general subset case from `ComparisonRest`. For equality and set
inclusion the residual comparison is the left-first inner sibling
whose expected wrapper would write a conversion. The gate checks
1,433 reports. Twelve obligations remain.

### Checkpoint 473, Paired operands under generated bindings

`ValueSite.childScope` derives the lack of visible checker names from
the assignment scope and the paired interval. This lets `Smaller.children`
replay either operand with the environment and temporary depth requested
by the translator. The actual checker run, scanner visit and strict fuel
decrease stay on each edge. The gate checks 1,433 reports. Twelve
obligations remain.

### Checkpoint 472, Temporary depth at nested constant reads

`ConstantPath.atDepth` uses scan normalization to transport the value
visit at a nested alias to its actual translation depth. The nested
route passes that depth to destination replay, retaining the recorded
source, target, active keys and strict fuel decrease. The origin lemma
no longer requires translation and scanner depths to coincide.
The gate checks 1,432 reports. Twelve obligations remain.

### Checkpoint 471, Set comparison under the right-set temporary

`PairInput.setCompared` excludes the immediate bit-vector branch using
the recorded set layout. `PairInput.subset` applies `subsetBinary` to
both checked operands and replays the left at greater temporary depth
under the right-set binding. The shared induction still has to provide
that deeper child continuation. The gate checks 1,431 reports. Twelve
obligations remain.

### Checkpoint 470, Isolate converting siblings and subset visits

`Smaller.nonScalar` replays non-scalar equality and inequality for
right-first pairs and for left-first pairs where the sibling needs
no coercion. `siblingExpected` reconstructs the latter full check at
the recorded exit. The remaining equality case retains the actual
inner run and positive coercion test. `subsetDomain` confines the
other remaining comparison to set inclusion. The gate checks 1,429
reports. 12 obligations remain, including `constReplay`.

### Checkpoint 469, Replay equality using recorded operand layouts

`PairInput.equality` takes two checked operands with matching layouts.
It reads both recorded widths to choose value or expected-type replay
for the left operand. A single-field record with bit-vector layout can
therefore take the width branch. This step still needs both operand
runs from the checker. The gate checks 1,426 reports. 12 obligations
remain.

### Checkpoint 468, Dispatch numeric equality and less-or-equal from the checked domain

`Smaller.comparison` replays both operands using their actual visits
and the same decreasing fuel bound. This includes numeric comparisons
whose operands lie outside the old arithmetic trees. `ComparisonRest`
keeps a checked non-scalar domain for any remaining comparison.
The gate checks 1,425 reports. 12 obligations remain.

### Checkpoint 467, Recover the comparison domain at the committed visit

`comparisonVisit` reconstructs the pair check and result computation
from a successful `eq`, `ne` or `le` run. `Smaller.children` exposes
the existing bounded continuation at that exact occurrence, so a
domain-specific rule can consume it directly. The gate checks
1,424 reports. 12 obligations remain.

### Checkpoint 466, Use the scanner branch for comparison arguments

`PairInput.argument` consumes either a value visit or an expected-type
visit at the scanned fuel. `PairInput.compare` applies that choice
to numeric comparisons and is used by the three scalar comparisons.
The assignment dispatcher still needs the domain split for equality
and `le`. The gate checks 1,422 reports. 12 obligations remain.

### Checkpoint 465, Replay scalar pairs through the assignment induction

`ComponentReplay.scalar` sends both operands of `lt`, `gt`, `ge`,
`xor`, `shl` and `shr` to the bounded continuation. Comparisons
recover the operand layout from the right recording, and the bitwise
operators equate it to the result layout. `Remaining` excludes these
six operators regardless of the syntax of their operands. Equality
and `le` still allow other domains. The gate checks 1,420 reports.
12 obligations remain, including `constReplay`.

### Checkpoint 464, Retain both operand visits before the pair join

`PairRuns.inputs` recovers the two checked regions and their hints at
the actual intermediate state. `PairInput.expected` uses the literal
shortcut when available and requests a smaller job otherwise. Both
inputs remain indexed by their pre-join values. The gate checks
1,418 reports. 12 obligations remain.

### Checkpoint 463, Separate source order from the order of checker visits

`PairPlan` extends the range and index checks to binary operations.
The context probes fix which operand runs first and the hint used on
the second. `PairEdge.interval` transports the first lookup through
the second run but charges the scanner walk in source order.
The gate checks 1,416 reports. 12 obligations remain.

### Checkpoint 462, Preserve a cached lookup through the binary result

`BinaryResult.interval` follows the state returned by `pairAt` into
`binaryValuesAt` and through the enclosing expression result. It
recovers the final owner from the checked parent, independently of
which operand ran first. The gate checks 1,414 reports. 12 obligations
remain.

### Checkpoint 461, Keep scalar results in source order at the actual pair exit

`CheckedPair.atExit` returns `PairRuns` for either checker order.
The sibling wrapper and join share an exit on the left-first path.
The arithmetic, typed, bitwise and comparison proofs consume this
evidence before splitting the recording region. Recursive binary jobs
still need the interval through the operator result. The gate checks
1,413 reports. 12 obligations remain.

### Checkpoint 460, Bound all nested assignment visits by the original budget

`ValueSite.fuel` proves `k + 2 ≤ budget` by mutual induction on
assignment routes and value sites. It covers transitions between
paired operands, single operands and nested aliases in other units.
The gate checks 1,412 reports. 12 obligations remain, including
`constReplay` for the other visited forms.

### Checkpoint 459, Descend through range and index jobs

`ValueSite.paired` composes the operand interval with the enclosing
assignment. `Smaller.pair` sends either child back to the shared
induction, including a nested constant lookup on either side.
`Remaining` now excludes ranges and indices independently of
`ConstantTree`. The gate checks 1,411 reports. 12 obligations remain.

### Checkpoint 458, Preserve nested reads across the other operand

`PairEdge.interval` lifts a child resolution cost into the enclosing
occurrence walk. On the left it transports owner and cache evidence
through the right check and the parent result. On the right it obtains
the starting scope from the completed left check. The gate checks
1,410 reports. 12 obligations remain.

### Checkpoint 457, Paired operands share a bounded continuation

`PairChecks` relates the parent trace to the two ordered checker runs.
The first result state starts the second check. Range hints are both
integer, and indexing recovers the key hint from the container.
`PairStep.tree` supplies the existing component proofs through the
same continuation. Both child budgets are strictly smaller. The gate
checks 1,408 reports. 12 obligations remain.

### Checkpoint 456, nested aliases re-enter the shared induction

`Route.nested` carries the checked operand visit, path resolution,
cache lookup and smaller fuel bound. `Smaller.alias` uses the actual
target layout and declaration unit to request a destination from
the same induction as the operand. This covers constant reads below
the connected projection and unary edges. Other child edges and
nonconstant path cases remain open under `constReplay`. The gate
checks 1,406 reports. 12 obligations remain.

### Checkpoint 455, nested assignment lookup evidence

`ValueSite.interval` recovers the committed assignment, the strictly
larger destination budget, and the checker interval around each covered
operand. It carries resolution cost at the name span separately from
the type slot. `ValueSite.alias` uses this interval to derive the selected
constant resolution and the referenced declaration's cache type in
either declaration order. Invoking the destination induction from such
an operand remains part of `constReplay`. The gate checks 1,405 reports.
12 obligations remain.

### Checkpoint 454, recursive operand visits

`ValueSite.operand` links each operand to the parent's checked input,
scan and remaining fuel. `Smaller.single` replays that operand inside
the shared induction. Projections and unary operations now descend even
when their inputs lie outside `ConstantTree`. Folded literals still use
the literal proof. The terminal child may need replay, for example a
constant path inside a projection. The gate checks 1,403 reports.
12 obligations remain.

### Checkpoint 453, bounded operand checks

The existing tuple projection, Boolean inversion and computed negation
rules now take `SingleChild`. This asks for the actual unhinted checker
run at the original state and a smaller translation budget. The same
rules cover the old constant trees through `SingleStep.tree`. Both
routes share the immediate bit-vector and ordinary expected-type
dispatch. The gate checks 1,400 reports. 12 obligations remain.

### Checkpoint 452, one fuel induction for destinations and values

`ConstantPath.replay` now inducts on the fuel of a checked translation
job. A direct alias still follows `Route.alias` with a smaller destination
budget and the committed cache equality. An ordinary assignment enters
the value job with two fewer units. Each job has its own environment and
result layout. The remaining step receives the smaller-job hypothesis,
the actual scan and `ValueInput`. Child visits still need to be connected.
The gate checks 1,398 reports. 12 obligations remain.

### Checkpoint 451, retain scoped assignment inputs

`ConstantPath.assignmentInput` derives `ValueInput` from the committed
check, the retained interval and the slot layout. The checker starts
with a fresh body. The translator clears the receiver and locals and
keeps the caller's conversion marker. Both the existing tree proof and
the remaining assignment case now receive this evidence. The alias
fuel decrease is unchanged. The gate checks 1,398 reports. The 12
open obligations still include `constReplay`.

### Checkpoint 450, close scanVisits

`VisitScan.returnDispatch` derives the scanner's negative action
dispatch from the selected scan and successful checker run. It handles
both retained function writes and skipped built-in writes.
`VisitScan.scans` now supplies the entire `ScanTrace` to the expression
induction, including the actual fuel for each child and the match arm
schedule. The sketch drops `scanVisits`. The other 12 named obligations
remain. The gate checks 1,397 expression reports.

### Checkpoint 449, return calls that skip the resolution write

`VisitScan.skippedReturn` protects the specialized and ordinary slots
through probe and built-in children. `Unwritten.prefix` uses the
statement lane's earlier-write exclusion to cover the prefix too.
`ReturnBlock.silent` applies source span injectivity and the block
boundary to exclude an inherited function target in both tables.
The gate checks 1,395 reports. 13 obligations remain.

### Checkpoint 448, ordinary function writes at returns

`VisitScan.ReturnBlock.interval` derives the statement lane's retained
log and signature interval for a committed return. `ReturnBlock.regular`
uses it across a missed action probe and the ensuing value check. A
recorded function target then has a function signature in the final
table. Calls that can skip the write still need exclusion. The gate
checks 1,392 reports. 13 obligations remain.

### Checkpoint 447, committed action returns

`VisitScan.actionCaller` preserves the owner, unit and selected result
through statement moves. `VisitScan.returnBlock` recovers the exact
step check and the surrounding block from that path, with no scope
assumption on the translation environment. The gate checks 1,390
reports. 13 obligations remain.

### Checkpoint 446, visit induction up to negative action dispatch

`VisitScan.ofDispatch` handles all 40 constructors of `VisitPath`.
Both action roots and returned statement suffixes use the same
`ReturnDispatch` hypothesis. The graph case uses the existing
`replayEntry` proof, now exported, to recover the committed statement
path. Proving that a missed action probe cannot leave a bound action
key at an ordinary return is still required before removing
`scanVisits`. The pending-step rule alone excludes this case by
definition. No sketch premise changed. The expression audit checks
1,388 reports and 13 obligations remain.

### Checkpoint 445, membership scans

`VisitScan.memberBound` uses the direct range endpoint jobs.
`container` excludes a bit-vector layout for the recorded set, so
the probe alone determines the container budget. For a fixed-width
probe, `probe` gets room from the container, the lower endpoint, or
the first indexed set entry. All 1,386 expression reports pass.
The 13 open obligations still include `scanVisits` pending the root
dispatch proof and visit induction.

### Checkpoint 444, typed accumulator visits

`VisitScan.typedChain` follows the checked spine from `VisitPath.typedPair`.
An extended left side is binary. The first pair either keeps a collection
hint or infers its operands in checker order. Both child scans follow
with the equality schedule at that prefix. The expression audit checks
1,381 reports. The named count remains 13.

### Checkpoint 443, flattened Boolean and arithmetic visits

`VisitScan.arith` and `VisitScan.logic` give both child scans for an
actual operation or a skipped accumulator. A binary left prefix cannot
be an immediate literal. At a leaf the first checker run has either no
hint or a Boolean hint, so its retained type excludes the shortcut.
The expression audit checks 1,380 reports. There are 13 obligations.

### Checkpoint 442, pair order and comparison visits

`VisitScan.sourceWidth` uses type history and the site supplied by the
expected scan itself. `firstFree` excludes the shortcut for the first
unhinted operand in either checker order. This gives `operand`,
`compared` and `typedOrder` at the recorded child budgets, including a
typed operation reached as a skipped prefix. The expression audit checks
1,377 reports. The named count stays at 13.

### Checkpoint 441, binary scan schedules

`VisitScan.pairVisits` recovers both child scans. If both pass through
the expected-type scanner, a non-immediate operand supplies fuel for
the other one. If the left walk is direct, the missing width on the
right rules out the literal shortcut there. `widthPlan` identifies this
schedule for equality and typed operators. The expression audit checks
1,372 reports. The 13 remaining obligations include `scanVisits`.

### Checkpoint 440, statement blocks and conditional branches

`VisitScan.names` follows the checked position through successive let
bindings while the scanner keeps its enclosing caller. A Nat destination
uses the recorded layout to exclude an immediate bit-vector shortcut.
`blockChild`, `ifThen` and `ifElseTail` recover child scans with the
corresponding block and wrapper fuel charges. The expression gate checks
1,365 reports. All 13 obligations remain open, including `scanVisits`.

### Checkpoint 439, argument visits and scalar children

`VisitScan.argument` combines the seven slot projections with
`Growth.expectedMore`, including the extra step for a direct set.
`unhinted` uses the committed check to exclude the immediate shortcut
at stored receivers, tuple projections and unary operands. Range
endpoints use the expected Int layout. The new `BodyExprVisitEdges`
target precedes the audit and sketch. The gate checks 1,361 reports.
13 obligations remain.

### Checkpoint 438, scanner monotonicity at fixed recursion depth

`Growth.jobs` discharges the recursive hypothesis by induction on
scanner depth, covering value, action and block jobs. `expectedMore`
now increases the allowance for any successful expected-type visit
without changing depth, scope or expression. The expression gate
checks 1,352 reports. 13 obligations remain.

### Checkpoint 437, statement loops with additional fuel

`Growth.blockFuel` threads ordered residual budgets through each
successful statement and then the tail. This includes guards, pattern
bindings, draws, action calls and ordinary lets in both scan modes.
The proof uses the recursive job hypothesis. The gate checks 1,348
expression reports. The 13 obligations remain.

### Checkpoint 436, call and value scans with additional fuel

`Growth.invokeFuel` preserves successful ordinary and recursive
invocations under the recursive job hypothesis, including receiver
retries, installed signatures and the return check. The path,
record, call, pick and binary rules reuse that hypothesis for their
respective child budgets. The gate checks 1,347 expression reports.
The same 13 named obligations remain.

### Checkpoint 435, match scans with additional fuel

`Growth.probeFuel` shows that a changed flat probe must have
exhausted its old budget. `Growth.matchFuel` uses this with
`orderedFuel` and `flatFuel` to preserve successful scans through
both dispatches under the recursive job hypothesis, including a retry
after a flat prefix. The expression gate checks 1,340 axiom reports.
The 13 obligations include `scanVisits` pending the rest of the
fuel induction and visit traversal.

### Checkpoint 434, successful binder scans with additional fuel

`VisitScan.Growth.patternFuel` preserves checked pattern children at
their respective offsets. `rangeFuel`, `sizeFuel` and `domainFuel`
lift the recursive value hypothesis through bounds and binder lists,
preserving cardinalities and the decision to stop an empty sequence.
These are steps of the scanner fuel induction for the alternate set
walk. The gate checks 1,335 expression reports. 13 obligations remain.

### Checkpoint 433, scanner fuel across all seven argument slots

`Slot.scanBudget` projects an expected scan at the checked position
directly from the parent scan. Record initializers spend two steps,
spread and fallback use the full child budget, and lists and maps
use the source index. A bit-vector probe selects the literal member
walk. Only the alternate set walk can give translation one more step
than scanning. `SlotPath.expected` now uses this projection.
The expression audit checks 1,331 reports. All 13 obligations remain.

### Checkpoint 432, match rows and tuple components

`VisitScan.arm` transports the selected row's expected scan through
the arm bindings using caller agreement. `VisitScan.item` recovers the
tuple component's exact zip index and scanner budget by induction on
the checked element. The gate checks 1,329 expression axiom reports.
The 13 named obligations are unchanged.

### Checkpoint 431, sequence and conditional expected scans

`VisitScan.seqScans` projects both expected-type scans with the same
remaining fuel into the deeper sequence scope. `seqFilter`, `seqValue`
and `ifGuard` use the enclosed checks to exclude immediate emission
at each value visit. The gate checks 1,327 expression axiom reports.
All 13 named obligations remain, including `scanVisits`.

### Checkpoint 430, indices and scrutinees at the parent budget

`VisitScan.checkedChild` uses the enclosing checker history to rule out
a fixed-width shortcut at a nonliteral slot. `indexKey` applies it to
the checked domain. The indexed base and match scrutinee take direct
value scans at the parent's residual fuel. The gate checks 1,323
expression reports. All 13 named obligations remain open.

### Checkpoint 429, scan projection at expression roots

`VisitScan.root` projects the four root positions, with an explicit
dispatch check for an ordinary call or method returning state.
`statementGuard` uses the remaining suffix length to exclude zero fuel.
`composite` and `regular` recover child value scans without assuming
a complete trace. The gate checks 1,319 expression reports.
13 obligations remain, including `scanVisits`.

### Checkpoint 428, transport the recursive walk

`VisitScan.normalVisit` proves equality of scanner results by induction
on walk depth for all three jobs. `VisitScan.move` then transports
value and expected scans at unchanged fuel between contexts with the
same `BodyStmt.scanCx`. The local elaborator names private scanner
helpers only inside the proof. The gate checks 1,314 expression
reports. 13 obligations remain.

### Checkpoint 427, domain and match scan contexts

`VisitScan.normalDomains` and `normalMatching` preserve scan results
when child visits ignore lexical bindings. The latter reuses
`BodyRecords.scanFlatNames` for constructor decisions. A local tactic
unfolds private scanner definitions without changing the scanner.
The gate checks 1,310 expression reports. 13 obligations remain.

### Checkpoint 426, Scanner reads before lexical binding

`VisitScan.normalSite`, `normalPattern` and `normalEnum` show that
the statement scanner's context preserves the results of these checks
in a nested expression. Enumeration uses the observation's own local
environment and receiver. The gate checks 1,306 expression reports.
13 obligations remain.

### Checkpoint 425, match scans from the enclosing visit

`VisitScan.matchArms` obtains the exact constructor schedule at the
recorded scrutinee type. `VisitScan.trace` derives the branch field
of `ScanTrace`. The sketch now asks only for the occurrence walk
under `scanVisits`. No root or child scan is assumed by the match
proof beyond the enclosing value scan. The expression gate checks
1,301 reports. 13 named obligations remain.

### Checkpoint 424, flat selection and ordered retries

`VisitScan.flatRows` uses `BodyStmt.MatchRhs.Probe.arm` to recover
the translator's selected body or a completed refusal. Exhaustion
cannot become a retry. `VisitScan.armsOfPlan` handles empty tables,
whole-value binders and pattern replay checks before flat dispatch.
The gate verifies 1,299 expression reports. 13 obligations remain.

### Checkpoint 423, ordered match scans at the actual depth

`VisitScan.queue` derives `QueueScan` from the scanner's ordered
plan at any walk depth. It follows expansions and stops at the same
unconditional pattern as the scanner. The expression gate builds
`BodyExprVisitScan` and checks 1,297 reports. 13 obligations remain.

### Checkpoint 422, constant empty-block replay

`ComponentReplay.emptyBlock` follows the value scan through both
wrapper charges and uses the committed tail window. It handles a
plain or already marked wrapper. `constantBlockSet` checks two such
scopes around a set. The gate checks 1,296 expression axiom reports.

13 obligations remain. `ConstantPath.Remaining` excludes top-level
paths, generic paths, scanner leaves and `ConstantTree`. A tree may
combine tuples, collections, ranges, indexing, tuple projection, unary
operators and empty blocks. Binary operands are still restricted to
the arithmetic and Boolean chains. For example, an alias inside a
tuple, equality with a projected integer operand and addition with a
projected operand are outside that grammar. Membership and concatenation also
remain. Struct and variant construction, fields, calls and methods,
comprehensions, quantifiers, conditionals, matches and blocks with
statements require separate replay or an exclusion from the check or
scan. The checker visits assignments outside the selected callable
path, so the callable induction hypothesis does not directly apply.

### Checkpoint 421, constant slots across empty block scopes

`ConstantRegion.window` transports saved and vacant slots together
with conversion compatibility through a checker interval.
`ConstantRegion.emptyBlock` applies it to the actual tail check
between scope entry and exit using `orderedInputs`.
The gate checks 1,294 expression axiom reports. 13 obligations remain.

### Checkpoint 420, computed unary minus

`ConstantTree.minus` covers every operand already in the tree.
Integer and suffixed literals reuse `ComponentReplay.number`.
`ComponentReplay.minus` uses the checker layout and expected-type
scan for other operands. `constantMinusProjection` exercises this
path on an erased singleton projection. The gate checks 1,292
expression axiom reports. All 13 named obligations remain open.

### Checkpoint 419, Boolean negation over computed operands

`ComponentReplay.invert` recovers the operand type from the unhinted
check and the recorded Boolean slot. The scanner rules out bitwise
negation. `constantNotIndex` exercises a sequence read outside the
Boolean chain grammar. The gate checks 1,289 expression axiom reports
with 13 obligations remaining.

### Checkpoint 418, replay tuple projections

`ComponentReplay.component` uses the exact type of the unhinted
base to map its fields and select the source index. The
`constantNestedProjection` control projects a singleton tuple out of
a two-field tuple and then selects its only element. The gate checks
1,287 expression reports with 13 obligations remaining.

### Checkpoint 417, replay map and sequence indexing

`ConstantRegion.unhinted` recovers the exact base type.
`ComponentReplay.index` uses that type to distinguish the key
layouts and the scanner's separate value and expected-type visits.
`constantNestedIndex` indexes a Boolean-keyed map and then the
returned sequence. The gate checks 1,285 expression reports with
13 obligations remaining.

### Checkpoint 416, replay both range endpoints

`ComponentReplay.range` recovers the two integer checks and their
separate recording intervals. The scan pays for both endpoints at
the remaining value budget, including when the caller already marked
a conversion. `constantRangeList` covers both forms of range with
a negative lower bound and a computed upper bound. The gate checks
1,282 expression reports with 13 obligations remaining.

### Checkpoint 415, replay explicit map literals in constant trees

`ConstantRegion.mapEntries` obtains the two expected-type scans at
the source row index. It uses `BodyQuant.entries` to follow the actual
choice between direct and guarded updates. `ConstantTree.replay`
supplies the extended environment for guarded values, including nested
collections. The `constantGuardedMap` control uses repeated integer
keys and sequence values. It proves translation success only, with no
claim of successful evaluation on duplicates. The 1,280 expression
reports pass. There are still 13 named obligations, including
`constReplay` outside the covered trees.

### Checkpoint 414, carry temporary depth through collection replay

`ComponentReplay` now permits any temporary depth while retaining
the original scan and conversion marker. `MapCell.expected` supplies
the expected-type translation for a checked column in that context,
including the immediate literal shortcut. The gate checks 1,277
expression reports with 13 obligations remaining.

### Checkpoint 413, replay scalar constants under map temporaries

Numeric and Boolean replay now quantify over the translator's
temporary depth, independently of the original scan. The Boolean
equality control exercises that stronger conclusion. Ordinary
assignments specialize it to the caller's depth. All 1,276 expression
reports pass with 13 obligations remaining.

### Checkpoint 412, preserve both map columns

`ConstantRegion.mapRow` uses the checked intervals to recover a
`MapCell` for each column. The value belongs to the suffix for the
key, while the key belongs to the prefix for the value. Both cells
keep the layout of their own column and conversion evidence. The
gate checks 1,276 expression reports with 13 obligations remaining.

### Checkpoint 411, preserve the checker intervals around map rows

`Rows.ordered` follows key and value checks in order and carries
both inferred hints across type allocation. `Rows.surrounding` selects
a row together with its prefix, suffix, two layouts and the state shared
by its key and value. The gate checks 1,275 expression reports with 13
obligations remaining.

### Checkpoint 410, replay nested sequence and set trees

`ConstantTree.replay` now covers sequences and sets at any depth.
For empty syntax the scanner establishes list fuel and distinguishes
sequences, sets and the map layout of empty braces. The
`constantLaterSeed` control proves that the probe selects index one
for a sequence containing an empty set followed by a Boolean singleton,
then derives component replay for the sequence. The gate checks 1,273
expression reports. The 13 open obligations include `constReplay`
for assignments outside these trees, including explicit map literals.

### Checkpoint 409, replay nonempty sequence and set values

`ComponentReplay.collection` replays each element at the inferred
layout in source order. A set of bit vectors also supplies the direct
list translation for an expected type. `ConstantSource.value` handles
both an inherited conversion marker and a fresh conversion using the
recorded source. The gate checks 1,271 expression reports with 13
obligations remaining.

### Checkpoint 408, translate collection elements in source order

`ComponentReplay.expected` handles the fixed-width shortcut and the
ordinary value scan. `ConstantRegion.collectionList` applies it at
each source index with the exact element layout from the checker
schedule. It also supplies extra list fuel for bit-vector sets.
The gate checks 1,269 expression reports with 13 obligations remaining.

### Checkpoint 407, restore collection slots after seed search

`Schedule.seedChecks` uses the unchanged state from `seedIndexRun`
and permutes the chosen index to the front. The other indices stay
in source order. `ConstantRegion.collectionItem` now protects the
selected check using its actual neighbors, including when the item
itself supplied the seed. The gate checks 1,267 expression reports
with 13 obligations remaining.

### Checkpoint 406, preserve the collection inference order

`Steps.seedChecks` retains the checker interval and common layout
for each actual element check. The reuse step contributes the cached
type to the next hint without adding a second slot writer. The gate
checks 1,265 expression reports with 13 obligations remaining.

### Checkpoint 405, nested tuples of constant operator trees

`ConstantTree.replay` closes the Boolean and arithmetic classes under
tuple formation. It obtains the bounds for a narrowed component from
the value scan, even when the expected-type shortcut would otherwise
apply. The assignment proof uses this induction after any chain of
aliases. `constantNestedTuple` covers a flattened sum between a Boolean
and a singleton tuple with a negated literal. The gate checks 1,263
expression reports. The 13 obligations include `constReplay` for other
assignments, including tuples containing path reads.

### Checkpoint 404, replay the conversion on a tuple

`ComponentReplay.tuple` passes the parent conversion marker to
every child, reuses a marker already at this span, and applies the
recorded conversion when needed. It takes the source from the actual
recording, including for a singleton with scalar layout. The gate
checks 1,260 expression reports with 13 obligations remaining.

### Checkpoint 403, translate tuple components in order

`ConstantRegion.tupleList` applies the component proof at the same
index as the scanner. It supplies the actual checker hint, surviving
slots and recorded conversions to each child. `Items.translateComponents`
assembles the terms at their component layouts before tuple packing.
The gate checks 1,259 expression reports with 13 obligations remaining.

### Checkpoint 402, identify the tuple prefix and suffix

`Element.surrounding` aligns a component with its actual run in
`Items`. The prefix length gives the scanner index. The suffix
starts at the selected component’s output state, and the proof
tracks hint validity through earlier allocations. The gate checks
1,257 expression reports with 13 obligations remaining.

### Checkpoint 401, component slots in constant assignments

`ConstantRegion.element` uses the actual surrounding checks to
preserve both a recorded slot and a skipped accumulator's vacancy.
`ConstantPairs.element` transfers conversion evidence to the same
component. Both use the shared collection isolation proof. The gate
checks 1,255 expression reports with 13 obligations remaining.

### Checkpoint 400, empty tuple assignments

`ConstantPath.emptyProduct` recovers the Boolean layout from the
checked tuple, excludes a conversion and uses the list budget even
for zero components. Replay now calls the records empty-tuple proof
in the assignment context. The gate checks 1,253 expression reports.
All 13 obligations remain, including `constReplay` for nonempty tuples
and other composite expressions.

### Checkpoint 399, exclude scanner leaves from residual assignments

`ConstantPath.noLeaf` uses the successful assignment check to rule
out a receiver and the successful scan to rule out every tagged leaf.
The literal inductions already cover the remaining leaves. The gate
checks 1,252 expression reports. All 13 obligations remain.

### Checkpoint 398, replay specialized paths

`ConstantPath.nullaryReady` translates the payload at the checked
index for both ordinary and specialized constructors. An application
without a member fails during checking. The recursive replay proof
now handles every path, including a generic member behind aliases.
The gate checks 1,251 expression reports. The 13 obligations still
include `constReplay` for other terminal expressions.

### Checkpoint 397, generic constructor resolutions at assignments

`ConstantPath.genericRead` uses the variant after instantiation, so a
fresh specialization needs no entry in the earlier registry. The member
lookup bounds the index. The resolution at the name span and the row
survive through the committed continuation. The gate checks 1,250
expression reports. All 13 obligations remain.

### Checkpoint 396, finish plain path assignments

`ConstantPath.pathReady` handles the conversion marker and fuel for
both alias and constructor lookups. `ctorReady` uses the checked empty
payload and real index, with no extra row premise. The induction now
uses the existing `PathEnd` judgment and rules out a local in the
fresh assignment body. `Remaining` excludes every plain path. There
are 13 named obligations including `constReplay` for other forms.

### Checkpoint 395, nullary constructor reads at constant visits

`ConstantPath.ctorRead` combines the committed resolution with the
registry bounds at entry and row retention through the assignment
continuation. The result supplies a real index and a declaration
in the final table, including the built-in option case. There are
13 open obligations.

### Checkpoint 394, discharge terminal atom replay

`AtomTable.finalRow` identifies the declaration run at the actual
visit, follows its row through definitions and transports it to the
final checker state. `ConstantPath.replay` now invokes `atomReady`
directly, including at the end of an alias chain. The remaining plain
path case is a nullary constructor. The 13 named obligations still
include `constReplay` for that case and non-path assignments.

The expression gate declares two types sharing the label `blue`
alongside a struct and variant. After definition it checks both
expected types, distinct atom bases and rejection without a hint.

### Checkpoint 393, preserve atom kinds during definition

`AtomTable.Row.defined` follows the definition pass in unit order.
Field and payload checks retain the protected row. Lookup excludes
the protected id at each kind update, including generic struct names.
Publishing constructors can change the constructor table without
changing that atom row. All 13 named obligations remain.

### Checkpoint 392, exclude competing writers at the atom id

`GetterOwner.sameItem` shares the selected declaration key argument
between getter owners and abstract types. `AtomTable.Row.apart`
compares the owner recorded for a successful lookup with the actual
allocation. A struct or variant item cannot own that id. No stability
of constructor tables is assumed. There are 13 open obligations.

### Checkpoint 391, declaration provenance for every atom lookup

`AtomTable.allocation` runs the candidate invariant over the model,
unit and declaration loops. A successful local atoms branch contributes
its actual type item, qualified name and row at the freshly allocated id.
An imported abstract type declares an alias and adds no candidates.
The definition pass can still change row kinds. There are 13 open
obligations.

### Checkpoint 390, atom candidates retain their allocation

`AtomTable.Indexed` associates each label candidate with an actual
abstract type item and its allocated row. Pushing another type keeps
all older rows. Publishing a candidate for a shared label includes
both the earlier and the newly appended candidates. Lookup uses the
checker membership proof. All 13 named obligations remain.

### Checkpoint 389, committed atom table at a value visit

`AtomTable.atHeaders` starts at the successful declaration pass and
preserves its table through type definitions and callable registration.
`AtomTable.atVisit` follows both constant loops and uses input stability
to identify the same declaration run on the final recording input.
To use `ConstantPath.atomReady`, it remains to relate a table member
to its allocated type row and exclude overwrites of its kind. The 13
named obligations include `constReplay`.

### Checkpoint 388, atom tables through the constant loops

[BodyExprAtoms](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyExprAtoms.lean)
uses the records checker traversal and the lexical preservation rules.
Both constant loops preserve equality with the atom table produced
by type declaration on the same input. This includes recursion through
range bounds and prior constant values. The initial table at the end
of header checking is the next step. There are 13 open obligations.

### Checkpoint 387, terminal atom translation at an atom row

`ConstantPath.atomReady` combines the two slot proofs with the
paid name lookup, absence of opaque types and `atomTerm`. It proves
both value and typed translation given the final atom declaration.
Deriving that row from the checker table remains inside `constReplay`.
There are 13 open obligations.

### Checkpoint 386, nominal assignment slots

`ConstantSource.nominal` uses compatibility in both directions
of the recording chain to identify the expected and stored types.
A nominal source cannot participate in a recorded conversion.
The 13 named obligations are unchanged.

### Checkpoint 385, atom resolution in a committed assignment

`ConstantPath.atomRead` recovers the exact type id and index at
the name span in the value unit, including for specialized callers.
The terminal case retains the checked label and atom table membership.
Showing that the id still names an atom declaration is separate.
All 13 named obligations remain.

### Checkpoint 384, Alias replay from body reads

`BodyUse.constantAssignment` now starts `ConstantPath.replay` with
the type cached at the original use and the caller obtained from
`BodyUse.constantVisit`. Direct aliases recurse, including chains ending
in a supported literal or operator tree. The remaining `constReplay`
case in `WholeBodyExprSketch` receives the route and terminal trace.
Atoms, nullary constructors and other unsupported assignments such as
collection operations remain open. The audit checks 1230 reports and
the sketch has 13 named obligations.

### Checkpoint 383, Recursive alias replay

`ConstantPath.replay` uses strong induction on destination fuel. Each
edge in `Route` carries the supplying declaration and the actual
checker trace, name write and type lookup. The proof changes units
but retains the caller key, compares caches and recurses only at a
strictly smaller budget. `Remaining` is restricted to terminal visits.
The audit checks 1229 reports. 13 obligations remain.

### Checkpoint 382, Alias dispatch from the declaration check

`ConstantPath.dispatch` reads the path checker in the fresh constant
scope. The empty initial scope excludes a local. A plain path either
supplies the alias lookup or has an atom or nullary constructor trace.
Other syntax stays explicit. The audit checks 1228 reports and 13
obligations remain.

### Checkpoint 381, Shared destination step

`ConstantPath.destination` handles immediate literals, Boolean trees
and arithmetic trees at any committed assignment. It passes the
smaller value visit to the continuation only after excluding all
three cases. The audit checks 1227 reports. 13 obligations remain.

### Checkpoint 380, Recording at recursive targets

`ConstantPath.recording` derives the assignment region, conversion
pairs and source layout for a committed visit using the final state
and caller key. It allows each alias to change the unit and constant
stack. The original body read now uses the same proof. The audit
checks 1226 reports. 13 obligations remain.

### Checkpoint 379, Direct alias replay step

`ConstantPath.ready` reduces a direct alias to a strictly smaller
destination translation for the committed target. It supplies the
target cache layout, follows the scanner to the new declaration unit
and handles both fresh and inherited conversion markers. The recursive
application in `BodyUse.constantAssignment` remains to be connected.
The audit checks 1225 reports. 13 obligations remain, including
`constReplay`.

### Checkpoint 378, Path translation in the assignment context

`constantAtVisit` keeps the actual scan source and allows the
translator to clear locals and the receiver on entry. It takes a
separate destination budget for the recursive translation.
`constantAtPath` is its equal-budget specialization for body visits.
The audit checks 1224 reports and 13 obligations remain.

### Checkpoint 377, Direct alias lookup

`ConstantPath.alias` uses the clash check from the actual path scan,
the committed result continuation and the intervening type lookup.
It recovers the referenced key at the name span and the cached
intrinsic type for any committed visit of that same target. The audit
checks 1223 reports. 13 obligations remain.

### Checkpoint 376, Alias cache agreement

`ConstantCache.atAlias` compares the path lookup and the referenced
assignment at the end of the declaration pass. `throughResult` keeps
the cached type through both recording and expected-type adjustment.
This works in either declaration order. The audit checks 1222 reports
and 13 obligations remain.

### Checkpoint 375, Committed name writes in constant assignments

`ConstantPath.recorded` carries the actual name write through the
rest of its assignment and the later checker passes. It uses the
resolution cost at the name span to rule out a specialized override
and the scanner clash check for the ordinary slot. The audit checks
1220 reports. 13 obligations remain.

### Checkpoint 374, Nested Boolean equality control

`constantBooleanEquality` proves readiness for
`((1 <= 2) == true) != !false` given the constant run, conversion
pairs and scan. It applies the recursive theorem at the declaration
unit and an arbitrary conversion mark. The audit checks 1219 reports.
13 obligations remain, including `constReplay`.

### Checkpoint 373, Recursive Boolean equality

`ConstantBoolChain.equal` permits both equality operators over
Boolean subtrees. The existing constant assignment proof now consumes
these trees through `ConstantBoolChain.ready`. Other assignments,
including paths and set differences, still need `constReplay`.
The audit checks 1218 reports and 13 obligations remain.

### Checkpoint 372, Boolean equality fuel

The two recorded Boolean layouts rule out bit-vector dispatch.
`booleanEqualityScan` extracts the left value visit at `k+1` and the
right one at `k`. `booleanEqualityTerm` consumes those budgets through
`equalityBinary`. The audit checks 1218 reports. 13 obligations remain.

### Checkpoint 371, Boolean equality visits

`ConstantBoolRun.equality` recovers the result layout and both Boolean
operands at the exit supplied by `BodyStmt.Binary.equalityRun`.
`ConstantBoolChain.check` establishes the unhinted type separately,
including the exclusion of bit-vector negation. The audit checks 1216
reports. All 13 named obligations remain open.

### Checkpoint 370, Boolean operands in either checker order

`booleanRhs` turns the inner sibling visit into an expected Boolean
check at the same exit, using the compatibility proof from the join.
`ConstantBoolRun.paired` splits the recording interval in the order
the checker used, then returns both visits and their recorded Boolean
layouts in source order. The input `BoolCheck` concerns only visits
that receive no expected type.

### Checkpoint 369, bitwise AND and OR on numeric constants

`NumberReplay.typed` uses the typed operator form and the scanner's
inferred-left budget. The numeric tree induction applies it to
subtraction and to bitwise uses of union and intersection. The audited
`constantMaskChain` nests two intersections inside two unions, with
a skipped left prefix in each chain. This proves translation success
under the existing check and scan premises. Set-valued operations
remain outside the numeric tree induction.

The expression gate verifies 1,211 axiom reports. There are still 13
named obligations, including `constReplay` for the remaining assignments.

### Checkpoint 368, shared scalar checks for typed operators

`TypedOp.scalarResult` tracks a scalar left type across any successful
typed operation. `NumericChecks.typed` and `ConstantNumber.typedOperands`
generalize the subtraction proofs to the corresponding typed accumulators,
including bitwise AND and OR. The first pair and later operands keep the
same interval and conversion guarantees. The existing subtraction proof
uses the generalized results. The gate follows all five renamed proofs.

### Checkpoint 367, bitwise operations in numeric trees

The new `ConstantArithmeticChain.bitwise` case uses the fixed-width
result in `checks` and `NumberReplay.bitwise` in `replay`. It applies
inside arithmetic constants and numeric comparisons. The audited
`constantShiftChain` composes right-hinted XOR with left and right
shifts. The typed union and intersection operators follow a different
checker path. All 13 named obligations remain.

### Checkpoint 366, XOR and shift translation

`NumberReplay.bitwise` derives conversion absence from the recorded
fixed-width result and uses the two expected-type scans, including
immediate arguments at the minimum budget. Arithmetic and bitwise
operands now share `BodyStmt.Binary.operands` through
`ConstantNumber.scan`. The next step is syntax induction.

### Checkpoint 365, paired bitwise constant operands

`ScalarOp.bitsRun` specializes `scalarRun` to XOR and both shifts.
`ConstantNumber.bitwise` uses the checked pair at its actual exit
to recover operand visits at the fixed result layout. This handles
either order and rules out a skipped arithmetic or subtraction
prefix at the operator itself. Translation is still pending.

### Checkpoint 364, numeric subtraction inside constant trees

`ConstantArithmeticChain.checks` derives the numeric evidence for a
full visit or a subtraction accumulator. `ConstantArithmeticChain.replay`
now covers subtraction in arithmetic assignments and in the operands
of numeric comparisons. The audited `constantSubtractionChain` applies
the theorem to two left-associated subtractions with a right-hand
width hint in the first pair.

The expression gate verifies 1,205 axiom reports. The count stays at
13 named obligations. `constReplay` still covers paths, set difference,
nonscalar comparisons and other assignments outside the proved trees.

### Checkpoint 363, subtraction budgets and translation

`NumberReplay.sub` uses the inferred-left scan. An integer left
value gets the extra unit, while a fixed-width operand can use the
immediate expected-type path. `comparisonWidth` now proves the
scanner and translator agree even without a slot at the left span.
Ordinary arithmetic and subtraction share the proof of the recorded
Nat conversion. The syntax induction still needs the subtraction case.

### Checkpoint 362, recover subtraction operands and layouts

`ConstantNumber.subtraction` handles a recorded check and a skipped
typed accumulator. `TypedOp.values` supplies the target form and relates
the result layout to the checked pair. A real visit recovers the scalar
conversion source. A skipped visit uses the empty slot instead. The
ordinary flattened case now carries the `Arithmetic` evidence already
available at both calls to `ConstantNumber.spine`, keeping the two
checker paths distinct.

### Checkpoint 361, slots through subtraction accumulators

`TypedOp.Spine.interval` reuses the typed traversal for progress,
index bounds and slot preservation. `ConstantRegion.typedSkip`
excludes a conversion or width at the skipped span. For later
numeric operands, `ConstantRegion.subNext` recovers the right check
at the real exit and separates its recording interval from the
left accumulator. The first pair can now use `ConstantNumber.paired`
inside either a full region or an expression body.

### Checkpoint 360, scalar subtraction through typed checks

`NumericChecks.sub` applies `TypedOp.recover` to a checked subtraction
or follows a skipped accumulator directly. A scalar left operand rules
out the collection hint on the first pair. `pairRhsScalar` carries
that scalar through later joins. The result proof uses the checker
operation with that evidence, so it makes no claim about set difference.
This is a checker lemma only. Translation remains under `constReplay`.

### Checkpoint 359, numeric comparisons inside Boolean constants

`ConstantBoolChain.ready` now dispatches all six comparisons of
`ConstantArithmeticChain` operands to `ConstantArithmeticChain.compare`.
This also covers comparison leaves under negation and flattened logical
operators through the existing `BodyUse.constantAssignment` proof.
`constantComparisonChain` checks classification of a left-associated
conjunction with integer equality and a right-hand bit-vector width hint.

The focused expression gate verifies 1,187 axiom reports. All 13 named
obligations remain, including `constReplay` for paths, subtraction and
other assignments outside the covered trees.

### Checkpoint 358, translate numeric comparisons at the scanned fuel

`ConstantArithmeticChain.compare` obtains both layouts from the
right site and transports the arithmetic induction to each operand.
A left value scan excludes an immediate bit-vector literal by
`comparisonRegular`. For equality at integer layout it supplies
the value at the full operand budget. Fixed-width comparisons
and ordering use the two expected-type translations.

`NumericComparison.term` handles all six operators. The ordinary
numeric case of `lessBinary` now uses the same proof. The Boolean
assignment induction still needs to include comparison leaves.
There are 13 named obligations including `constReplay`.

### Checkpoint 357, recover comparison scans

`NumericComparison.scan` extracts the expected-type scan on the
right and the exact left scan after both operator charges. It uses
the statement family operand scans for strict comparisons, greater
or equal, and equality. For less or equal it follows both expected
edges of the scanner directly.

`comparisonWidth` relates the scanner bit-vector test to the
translator lookup on the same two recorded layouts. Equality and
inequality need this distinction because the ordinary left operand
receives a value visit. There are 13 named obligations including
`constReplay`.

### Checkpoint 356, numeric comparison operands in both checker orders

`NumericComparison.body` exposes the successful pair check and the
following result computation for all six comparisons. The left
operand has a full check even when the right operand ran first.
`PairOrder.scalarLeft` follows its scalar type through a pair join.

`ConstantBoolRun.comparison` uses these facts to recover the Boolean
result and both scalar operands. This rules out the subset branch
of less-or-equal for numeric inputs. Translation and scanner fuel
remain under `constReplay`, one of 13 named obligations.

### Checkpoint 355, operand layouts independent of the binary result

`ConstantNumber.paired` keeps both checker runs and scalar evidence
before deciding the layout. Arithmetic still supplies its result
layout. For a comparison, `ScalarOperand.layout` obtains the layout
from the scanned operand slot instead. `ConstantArithmeticChain.numeric`
derives a scalar type for a successful numeric check, even for an
operator that also accepts other types.

The comparison step still belongs to `constReplay`. There are 13
named obligations.

### Checkpoint 354, replay arithmetic constant assignments

`ConstantArithmeticChain.replay` handles addition, multiplication,
division and remainder over numeric literals, including syntactic
minus and bit-vector suffixes. It follows both checking orders and
flattened left operands. The literal cases work at any translation
fuel at least as large as the scanned fuel, so a suppressed Nat
conversion does not require a general fuel monotonicity assumption.

`BodyUse.constantAssignment` applies the induction to the committed
assignment before invoking the remaining callback. The audited
`constantMixedArithmetic` control combines a flattened addition
with a right-hand remainder whose left literal takes its width
from the other operand.

There are 13 named obligations. `constReplay` still covers paths,
comparisons, subtraction (a separate typed operator) and other
assignments outside the two proved syntax families.

### Checkpoint 353, Nat conversion at arithmetic nodes

`scalarConversion` derives Nat as the only possible conversion
destination from the scalar source and conversion pair.
`constantArithmeticValue` uses the scanner charge to handle a plain
operator, a fresh Nat conversion or a suppressed conversion. In the
last case translation supplies one extra fuel unit to the operands.

`NumberReplay.binary` composes both operand hypotheses at that
actual budget and marker. It works for single checks and skipped
prefixes. Applying it recursively to constants still belongs to
`constReplay`, one of 13 named obligations.

### Checkpoint 352, expected-type arithmetic operands

`ConstantNumber.scan` keeps both expected-type scans at the
remaining fuel after the conversion and operator charges. An
immediate bit-vector literal can pass with one unit of operand
fuel. `ConstantNumber.argument` handles it with `immediateBits`
and uses a value induction hypothesis only on the other path.

`arithmeticAt` proves the shared binary translation from the two
`trAt` results. The existing `arithmeticBinary` derives these
results from ordinary values. The constant case still needs to
wrap that translation in any recorded conversion and recurse.
There are 13 named obligations including `constReplay`.

### Checkpoint 351, single arithmetic checks in constant assignments

`ConstantNumber.paired` matches `CheckedPair` to the actual
`PairOrder` and its exit. The left-first case identifies the
reconstructed scalar RHS exit with the inner check using
`joinedState`. The right-first case follows the actual inferred
hint or literal check. Both use `PairPosition.indices`.

`ConstantNumber.binary` now returns both operands for the paired
and flattened paths, the scalar layout and evidence for the
conversion slot. Translating the operands and any Nat conversion
is still part of `constReplay`. There are 13 named obligations.

### Checkpoint 350, arithmetic constant operand slots

`ConstantNumber.spine` splits the actual checker interval of a
flattened arithmetic chain. A real operand has a recorded layout.
A skipped left prefix uses the first leaf's scalar type, and
`ConstantRegion.arithmeticSkip` shows its own width and conversion
are absent. `ConstantRegion.reverse` also handles right-first checks
while keeping occurrence separation in source order.

The single-operation cases and translation still belong to
`constReplay`. There are 13 named obligations.

### Checkpoint 349, Boolean formulas in constant assignments

`ConstantBoolChain.ready` now covers expressions built from Boolean
literals using negation, conjunction, disjunction and implication.
`BodyUse.constantAssignment` starts with the committed assignment.
`ConstantBoolRun.operands` follows the checker spine. Implication
checks its left child directly. For a skipped conjunction or
disjunction prefix, `ConstantRegion.skipped` rules out a conversion
without requiring a layout at that span. The two recursive results
then supply the terms at the fuel required by `logicTerm`.

There are 13 named obligations. `constReplay` still covers other
assignments, including references to other constants and arithmetic
expressions. The frozen interface and executable semantics are unchanged.

### Checkpoint 348, split constant operands at the checker boundary

`ConstantRegion.body` excludes the parent writes when protecting a
proper descendant. `split` carries the proof across the other operand
at the actual intermediate state. For a flattened left accumulator,
`skipped` combines the empty-slot rule with `ArithPrefix.boolean`.
Both the type and conversion lookups are absent there.

`logicalScan` recovers both value visits at three units less fuel
when neither operand takes the immediate shortcut. The expression
induction still needs to combine the two visits. The 13 named
obligations include `constReplay`.

### Checkpoint 347, unwritten slots in constant assignments

`ConstantRegion.assignment` derives the saved operand region and
an empty-slot rule for the same committed checker interval. When
that interval preserves an empty type slot, the declaration prefix,
remaining assignments and callable queues leave it empty at the
selected use. The specialized lookup is absent there too. The final
coercion table therefore has no destination at the skipped span.

`constantRecording` supplies this region. The literal proofs recover
their existing recording from it. Applying the empty-slot rule inside
a flattened binary check is still part of `constReplay`, one of 13
named obligations.

### Checkpoint 346, Boolean literals under repeated negation

`BodyUse.constantRecording` now applies the committed visit's
`valueLookup` at every expression occurrence in the assignment.
`ConstantPairs.single` restricts this conversion evidence to an operand.

`constantNotChild` follows the unhinted operand check and saved slot.
The scanner excludes bitwise negation, so the operand is Boolean
and the expected-type scan reaches an ordinary value visit.
`ConstantBoolChain.ready` spends two fuel units at each negation and
reuses `constantBool` at the leaf. `constantAssignment` dispatches
these chains before the `constReplay` callback. Arbitrary Boolean
expressions remain open. There are 13 named obligations.

### Checkpoint 345, negated suffixed bit-vector constants

`constantBody` recovers the checker body, its layout and the surviving
operand slots from the same value recording, for either checker exit.
`constantMinusRead` uses the shared unary operand region to show that
the suffix has the width read at the minus sign. The scanner visits the
child as a value, so its own successful digit check supplies the parsed
magnitude. Both folding and checked subtraction produce a term.

`constantAssignment` now handles this case before the callback. Direct
and negated suffixes share the digit check and conversion exclusion.
The claim is translation success, including when checked subtraction
can fail at evaluation. The 13 named obligations still include
`constReplay` for other assignment expressions.

### Checkpoint 344, suffixed bit-vector constant assignments

`constantSuffix` recovers the signed width from the committed check
and excludes a recorded conversion at that source. The successful
value visit rules out a rejected suffix via `ValueOperands.Fault.rejects`.
The existing `suffixTerm` then supplies the term. `constantAssignment`
handles a direct `.bitVec` before invoking the remaining callback.
A unary minus around a suffixed literal still needs its own operand
visit. There are 13 named obligations, including `constReplay`.

### Checkpoint 343, ordinary integer constant assignments

`constantDigits` uses the compatible scalar type from the committed
check. A recorded bit-vector would have taken the immediate route.
For the remaining integer layouts, the recorded conversion can only
target Nat. The proof accounts for both possible caller markers and
uses the extra unit of fuel charged for a recorded conversion.
`constantAssignment` now handles unsuffixed digits and their syntactic
negation. The count stays at 13, including `constReplay`.

### Checkpoint 342, Boolean constant assignments

`constantRecording` now keeps the source type and conversion-pair
evidence from the committed assignment. The selected caller cannot
shadow the ordinary type with a specialized recording there.
`constantBool` uses the assignment checker run and source compatibility
to exclude a Boolean conversion. `constantAssignment` handles the
Boolean literal before asking for ordinary replay. The remaining
`constReplay` callback excludes Boolean literals and immediate
bit-vector literals. There are still 13 named obligations.

### Checkpoint 341, immediate constant replay at nested uses

`ConstantCache.atPath` follows every constructor of `VisitPath`, including
the unrecorded binary prefixes. It distinguishes inner membership probes
from full checks, tracks conditional seeds and match rows in checker
order, and retains the state before and after record initializers.

`BodyUse.constantAssignment` now consumes this proof. It derives the
assignment's cached type and recorded layout for either branch. The
immediate bit-vector route needs no replay hypothesis. The remaining
`constReplay` callback is restricted to an actual smaller ordinary
value scan, with the committed assignment, cache equality and recorded
layout in scope. There are still 13 named obligations.

### Checkpoint 340, cached types at statement suffixes

[BodyExprCachePath](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyExprCachePath.lean)
starts with `ConstantCache.atBlock` from checkpoint 339. It identifies
the selected visit, checks scope entry, and follows each value binding
or action statement. `boundary` covers predicate tails, let initializers,
guards, matching guards and the ordinary return after an action probe.
Nested expression paths and ordinary constant replay remain under
`constReplay`. All 13 named obligations remain open.

### Checkpoint 339, cached types at committed block entry

`Registry.visitInputs` carries a checker invariant across direct headers,
both drains and intervening model lowering. `Registry.blockInput` then
uses the actual key and owner checks and the read-only parameter pass.
The registry index and constant cache instantiate the same proofs.
The statements of `visitIndex` and `blockIndex` are unchanged.

`ConstantCache.atBlock` reaches a committed block from the end of the
constant passes. The path to a nested expression inside the block and
ordinary value replay still remain under `constReplay`. The count is 13.

### Checkpoint 338, constant type preservation through checker calls

[BodyExprCache](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyExprCache.lean)
uses the lexical traversal to retain a populated type entry through
the mutual checker. At a lazy insertion the initial miss proves the
inserted key differs from the protected key. The range-bound ledger
also preserves it when reinstalling its saved state.

For an assignment, cut the type pass at the actual row, follow its
entry through the remaining type checks and all value checks, then
compare with the successful path lookup. The immediate branch of
`constantAssignment` now derives layout agreement from preservation
between completed declarations and the expression's entry state.
It handles the resolution write and lookup itself. The intervening
path to the expression and the smaller ordinary value replay remain
open under `constReplay`. There are still 13 named obligations.

### Checkpoint 337, constant type cache hits and misses

A successful `constTyAt` leaves the returned type in the cache. A hit
also leaves the entire checker state unchanged. Each successful type
pass row therefore populates its key, including lazy forward references.
`ConstantCache.agree` compares a populated assignment slot with the
lookup result via their common final state. It still needs preservation
from each visit to that state. Neither chronological order is required.
All 13 named obligations remain open.

### Checkpoint 336, connect both destination routes to constReplay

`BodyUse.constantRecording` now retains the actual assignment visit
and its expected type. The final recorded type has that layout by
`Visit.finalTyped`, compatibility and the assignment trace. Both
ordinary and marked constant paths use `BodyUse.constantAssignment`.

The immediate route still needs agreement between the cached
assignment type and the layout at the use. The ordinary route needs
`Ready` for the smaller value scan with the assignment unit, active
constant stack and caller environment. Neither route asks for a
destination translation. All 1115 expression reports pass. **13**
obligations remain.

### Checkpoint 335, immediate bit-vector destinations

`immediateBits` recovers the sign, width and magnitude check from
the assignment span. `immediateDestination` proves both literal forms
translate with just the two destination steps when the recorded and
destination layouts agree. The proof excludes nested Nat conversions
using the layout, including singleton tuples.

The gate checks signed i8 values 127 and −128 with zero recursive
scan depth. Both the scan and translation succeed at fuel two and
fail at fuel one. All 1114 expression reports pass. **13** obligations
remain, including the link between the assignment and use layouts.

### Checkpoint 334, destination checks for ordinary assignment visits

`constantOfReady` reduces a non-immediate assignment to the smaller
value visit after the two destination steps. It uses the records
family’s field and nested destination proofs. For a nested Nat
conversion, the assignment supplies the recorded source type and the
scanner supplies the conversion check. Neither has to match the
caller’s path type by identity.

All 1112 expression reports pass. **13** obligations remain. Wiring
this into `constReplay` still needs the immediate bit-vector route
and the ordinary value translation at the assignment layout.

### Checkpoint 333, one destination goal for both constant routes

`BodyUse.constantTerm` reads the conversion marker and derives the
exact path fuel from the scan. An ordinary read keeps the existing
marker. A marked read spends the conversion step and marks the
expression span before translating the assignment. Both routes
now use the same `constReplay` step. The remaining `effectiveMeet`
case excludes paths.

The sketch has **13** named obligations. The checked modules have no
admissions. All 1111 expression reports pass. The remaining constant
step is to translate the assigned expression at its destination using
the committed value recording.

### Checkpoint 332, recover the committed constant value check

`BodyUse.committedAddress` extracts the actual caller and its saved
address for both finishing rules. Conversion uses the address, while
`BodyUse.constantRecording` applies #440’s `ConstantRows.committed`
and `Visit.recording` to the same caller. The assignment has its own
unit even when the use was a cache hit in a specialized body.

The sketch now has the value recording at the remaining destination
step. This does not prove translation of the definition. All 1110
expression and 723 generated layout reports pass, with **13** open.

### Checkpoint 331, follow the constant assignment edge

`ScanTrace.pathValue` recovers the value scan even under an expected
type. `constantAtPath` uses the path issues and edge from #440 to
exclude cycles, missing declarations and unassigned values, then
uses the destination scan for exactly the remaining fuel. The name
comes from the path span and the type from the expression span.

The ordinary path case now needs only the recursive destination
translation. Its context clears locals and self, switches to the
assignment unit, pushes the key and preserves the caller environment.
All 1108 expression reports pass. **13** obligations remain.

### Checkpoint 330, constant resolution through a lazy type lookup

`BodyUse.constantRead` applies the same committed write proof as
shorthand fields. The path writes its key before `constTyAt`, so
the proof transports that write through the actual lookup, including
any declaration check. It uses the clash check at the path span.
The assignment and its destination translation remain part of
`constReplay`. All 1106 expression reports pass, with **13** open.

### Checkpoint 329, compose the checked match rule

`expressionsOfCore` builds `BodySound.Expressions` from the other
rules at reached scopes and the action probe. `Cases.ofCore` installs
`BodyUse.checkedMatch` at the root and in every nested scope. The
induction calls this step with its actual scoped descent. Loading the
implementation directly in BodyExprCases would introduce a cycle
through the statement proofs.

The old all-row hypothesis is now called `PatternHistory` and still
supports `ScopedDescent.matchBranches`. The local `MatchHistory` field
instead packages the proved translation step for a visited occurrence.
Quantifier composition can fill `ValueInputsAt.branches` with
`fun _ _ => BodyExpr.matchHistory` downstream of BodyExprIndices.
No change to the shared judgments is required.

`predicateMatchOfCore` checks the predicate-tail consumer without a
pattern premise. The two composition examples explicitly name
`_root_.Surface.Arm` to distinguish the source syntax. All 1105
expression, 27 composition and 691 quantifier reports pass. The
sketch still has **13** named obligations.

### Checkpoint 328, close patternFacts

`BodyUse.checkedMatch` derives the arm plan at an arbitrary nested
visit. The checker runs at depth `d+3` on entry to a match with
translation fuel `n+1`. The path bound therefore implies `n+1 ≤ d`,
as required by `checkedBranches`. This applies even after an ordered
retry. The proof uses the original pattern checks and final lookup
proofs at their actual sites.

The induction sketch now has **13** named obligations. The separate
`Rules.branches` field used by the older family composition still
requests `MatchHistory`. The new proof bypasses this stronger request
and supplies the selected arm translation directly. All 1100 expression
axiom reports pass.

### Checkpoint 327, checker depth through nested expression visits

The local `VisitPath.arm` edge now keeps the selected arm's budget
alongside its scan. Previously it allowed an unrelated, larger budget.
Both constructions of the edge derive the bound from the ordered
queue or the flat selection. The frozen `Reached` judgment, entry
derivation, scanner and translator are unchanged.

`VisitPath.checkerRoom` proves `8 * n ≤ d` by induction from the actual
statement and expression roots. Eight covers even the membership edge
that visits a set element. Zero remaining fuel, skipped prefixes and
saturating subtraction are included. All 1099 expression reports pass.
There are 14 named obligations before applying the bound.

### Checkpoint 326, match arm budgets from the queue

`QueueScan.orderedWithin` follows a row through every skipped head and
alternative expansion. `QueueScan.checkedOrdered` gets the same strict
bound from the selected sibling route. Both dispatches in
`ArmScan.checkedPlan` therefore supply the upper bound on the child's
expected-type fuel. A flat selection uses the entire remaining budget.
This keeps the original checker run, including any failed constructor
lookup caught by a bare pattern. The 1098 expression reports pass.
There are 14 obligations left.

### Checkpoint 325, getter precision through tuple components

`BindingOperand.precise` now follows tuple components through the
checked base, the scanner's expected-value visit and the translator's
actual field projection. A singleton retains the base, so the proof
carries conversion exclusion from the component to the whole tuple.
Larger tuples use the projection proof directly, even for an arbitrary
base. The gate exercises a conditional under a component and the second
component of a pair. All 1097 expression reports pass, with 14 named
obligations left.

### Checkpoint 324, conditional receivers below stored projections

The ordinary conditional constructs an `ite`, including when both
branches read the same receiver. The nominal check excludes an
outer conversion. `BindingOperand.conditional` therefore needs no
binding premise on either branch of a successfully translated
conditional. The gate exercises this case below a stored field,
including the singleton path.

The gate verifies 1,091 expression axiom reports. There are 14
named obligations.

### Checkpoint 323, arbitrary bases for multi-field projections

`Enclosed.storedReplay` now exposes the ordered layout read by
translation. `BindingOperand.stored` asks for precision of the
base only when that layout is a singleton. The `pairBindingOperand`
control takes an arbitrary source expression without requiring it
to be a binding operand. This result concerns the type of an
already translated term. Replay still needs a translation proof.

The gate verifies 1,089 expression axiom reports. All 14 named
obligations remain.

### Checkpoint 322, exact getter bindings through stored reads

`BindingOperand.stored` uses the same field-span absence as
`ReplayOperand.stored`. The induction applies `Enclosed.storedReplay`
and recovers the checked base at its own fuel. A nominal result
excludes a conversion at this projection. `fromExpected` rules out
literal shortcuts and inverts the successful type check on the base.
A singleton then uses the induction hypothesis. A larger layout
gets precision from its projection term.

The control nests two stored reads around an empty block. The
gate verifies 1,088 expression axiom reports. The 14 named
obligations still include `derivedField` for other receivers,
other body shapes and retries requested inside a body.

### Checkpoint 321, recover the stored projection from a visit

`Enclosed.storedReplay` extracts the base check, scan budget,
retained declaration, layout and projection index. Its translation
equation records the actual `trAt` and `Tm.field` calls for both
ordinary and marked reads. The previous forward replay now consumes
that equation. The proof rules out a derived call using the retained
resolution write.

The gate verifies 1,086 expression axiom reports. All 14 named
obligations remain.

### Checkpoint 320, binding types of stored projections

`GetterInline.bindingType.field` uses the base binding only for
a singleton layout. Longer layouts emit projections. Following
the right branch leaves a projected term even at its final
singleton. The audited `widenedGetterFields` checks a widened
range through a singleton and both fields of a widened pair.

The gate verifies 1,085 expression axiom reports. All 14 named
obligations remain. The next step connects the projection lemma
to the checked field visit.

### Checkpoint 319, binding precision through empty blocks

`BindingOperand.precise` follows a direct receiver through any
number of statement-free blocks. Each step derives absence of a
conversion from the nominal check, subtracts the two translation
steps and descends at the checker entry. The local resolution is
protected through each leave and the enclosing field write.
`BodyUse.getterBinding` applies this induction to the term supplied
by the visit. The gate includes a two-block self control.

The gate verifies 1,083 expression axiom reports. All 14 named
obligations remain. Projections that return a variable still need
their own binding proof.

### Checkpoint 318, direct receiver precision at the committed visit

`BodyUse.directGetter` now proves exact lookup for the translated
receiver. It uses the selected resolution for a local path, including
the receiver fallback. `BodyUse.getterBinding` uses determinism to
transfer the equality to the term from the induction. The sketch
passes that proof into `GetterSite.inlineTerm`.

If the ordinary body matches a leaf at the nominal layout but fails
to match at the actual binding, the remaining proof now knows the
source was outside `DirectOperand` and the result was a variable
bound at a different subtype. A computed non-variable cannot cause
that discrepancy. The gate verifies 1,081 expression axiom reports.
The 14 named obligations still include other cases of `derivedField`.

### Checkpoint 317, self returns in both inline paths

`GetterInline.LeafBody` replaces the Boolean-only split. It selects
a statement-free Boolean literal or a self read without a recorded
destination. `GetterSite.inlineTerm` uses the actual receiver binding
for the ordinary case and the parameter type for retry. Both paths
require the leaf result to agree with the requested result layout.
The audited `unpackedGetterSelf` checks the retry at two body steps
for every outer environment.

The gate verifies 1,076 expression axiom reports. All 14 named
obligations remain, including `derivedField` outside this split.

### Checkpoint 316, exact receiver lookup for a self return

`GetterInline.variableBinding` inverts variable typing through
subsumption. `bindingType` reads the actual variable type on direct
calls and uses the translated type for the temporary let. The new
`Tail.selfValue` consumes the exact lookup. Retry gets its binding
from the declared parameter when unpacking.

The audited control `widenedGetterSelf` uses an environment binding
of type `range 1 2` and a term widened to `int`. It proves the
direct body returns the range and excludes an integer result.
The gate verifies 1,074 expression axiom reports. There are 14
named obligations.

### Checkpoint 315, Boolean getter bodies in both inline paths

`GetterInline.tailRoom` extracts the block and tail steps from a
successful empty-statement scan. `GetterSite.inlineTerm` now uses
that bound for ordinary calls and recursive retries when the tail
is a Boolean literal, the declared layout is Boolean and the callee
has no recorded destination at the tail. The callee lookup uses its
own key and unit, including on a cross-unit ordinary call.

Other bodies, retries triggered inside a body and receivers outside
`ReplayOperand` remain in `derivedField`. The gate verifies 1,069
expression axiom reports. There are 14 named obligations.

### Checkpoint 314, receiver bindings for statement-free getters

`GetterInline.Tail` takes a typed receiver variable. A direct read
supplies the original typing derivation, which can include subtyping.
A computed receiver supplies the binding introduced by the temporary
let. Recursive retry binds the unpacked parameter under the extended
function signature. Both paths spend one block step before the tail.
`Tail.boolean` proves the unmarked Boolean literal case.

The gate verifies 1,066 expression axiom reports. The 14 named
obligations still include `derivedField` for getter bodies and
receivers outside the replay induction.

### Checkpoint 313, conditional receivers in the retry induction

`ReplayOperand.conditional` combines the guard, then and terminal
else visits. The proof reads the result layout at the committed
parent, aligns both branch layouts and applies the three induction
hypotheses at their own checker states and fuel budgets. It covers
marked and ordinary translation. The proof controls derive membership
for the two recursive getter controls with nominal `self`.

This covers one row, a statement-free then block and replayable
children with unhinted, Bool or nominal checks. A stripped else
wrapper must have no recorded destination. Other receivers and
getter bodies remain in `derivedField`. The gate verifies 1,063
expression axiom reports. All 14 named obligations remain.

### Checkpoint 312, terminal else replay

`ElsePosition.afterCheck` retains the full expression exit through
the guard and then block for an early inference seed, or through
the final checks for a later else. The existing resolution proof
uses that same interval. `ElsePosition.replayElse` replays either
order under the extended signature.

A direct terminal else uses its own checked site. For a stripped
statement-free block the tail runs in the parent scope. Replay still
pays for the wrapper and requires that wrapper to have no recorded
destination. The direct control fails at fuel three and succeeds at
four. The gate verifies 1,062 expression axiom reports. There are
14 open obligations.

### Checkpoint 311, statement-free then blocks

`IfFirst.replayThen` replays the block after the checked guard.
It enters the scope, recovers the tail visit and preserves its
recording across scope exit and the remaining checks. Both block
steps are charged. `IfFirst.selfHints` proves that a then tail of
nominal `self` needs no search and supplies a replayable sibling
type. The gate verifies 1,057 expression axiom reports. The same
14 obligations remain.

### Checkpoint 310, the guard visit after sibling inference

`replayIfScan` recovers the three child scans after the conditional's
own charge. `IfFirst.replayGuard` starts with the actual prefix of
the checker run. It reuses `IfPrefix.progress` for the seed's writes,
`Anchored.ifGuard` for the guard visit and `IfPrefix.blockAfter`
for the recording interval through the remaining branches. The
guard induction hypothesis is applied at that starting state.
The gate verifies 1,055 expression axiom reports. The same 14
obligations remain.

### Checkpoint 309, conditional guard replay

`ProjectionReplay` accepts the original unhinted checks, Bool guards
and nominal siblings. For the latter two, checker compatibility
forces equality, so the expected-value wrapper returns the original
value and the committed read still recovers its exact type.
`ProjectionReplay.guard` pays the expected-type step at the actual
guard visit under an arbitrary function environment.

The selected recursive getter with receiver
`if !false { self } else { self }` runs out of fuel at four and succeeds
at five. This control exercises the translator. The parent conditional
still needs to supply the visit and both branches to the proof.
The gate verifies 1,052 expression axiom reports. There are 14 open
obligations.

### Checkpoint 308, Boolean negation in getter receivers

The scanner excludes bitwise negation at the operand span. The
committed read rules out a bitvector checker result, and the same
guard forces a full value scan under the expected-type check.
`ReplayOperand.notProjection` uses the operand exit and the
post-body interval to replay the child in the extended function
environment. The control for `(!true, self).1` exhausts fuel six
and succeeds at seven. The gate verifies 1,047 expression axiom
reports. All 14 named obligations remain.

### Checkpoint 307, negative integers in getter tuples

`ReplayOperand.integerProjection` now covers both forms of
`Check.untypedLiteral`. The negative form checks its magnitude without
a width hint and returns Int. The translator reads the outer span
and consumes one step for the whole literal. The gate checks
`(-1, self).1` alongside the positive control at the same five/six
fuel boundary. It verifies 1,045 expression axiom reports. The
14 named obligations are unchanged.

### Checkpoint 306, unsuffixed integers in getter tuples

An expected-type scan can skip an integer literal with a bitvector
recording. Both paths validate the site. For a projection base the
committed read gives a tuple or nominal type, which excludes that
shortcut regardless of the base syntax. For an unhinted integer
element, the checker supplies Int. Replay uses the recorded source
even if a conversion marker already covers that address.

The recursive getter control for `(1, self).1` rejects fuel five
and translates at six. The expression gate checks 1,043 axiom
reports. The same 14 named obligations remain.

### Checkpoint 305, Boolean and fixed-width tuple elements

`Enclosed.scalarPlain` uses the committed source type and conversion
history to exclude a destination on an unhinted Boolean or bitvector.
For suffixed literals the retry scan supplies the magnitude check.
The gate checks membership and recursive getter translation for
`(true, 1u8, self).2`. The receiver exhausts fuel at 6 and succeeds
at 7 under the installed getter signature. All 1,042 expression axiom
reports passed. The 14 named obligations remain, including replay of
other receiver forms in `derivedField`.

### Checkpoint 304, tuple literals in recursive getter receivers

`replayTupleScan` uses the shared collection walk at the retry depth.
`Element.retryIndex` locates each occurrence by the checked prefix.
`Items.replayTuple` accounts for later siblings when preserving each
write and allows the translator to have more fuel than the scanner.
The unhinted tuple replays when each checked item belongs to
`ReplayOperand` in its own entry state.

The gate proves membership for `(self, self).1` and checks the
recursive predicate with that receiver. Under the extended signature
the receiver exhausts fuel at 5 and returns the state layout at 6.
All 1,039 expression axiom reports passed. There are 14 named
obligations, including receivers with other kinds of tuple elements.

### Checkpoint 303, empty blocks in recursive getter receivers

`ReplayOperand` indexes each child by its checker state. For a block
without statements, the tail starts in the scope created by `enter`.
`replayBlockScan` accounts for the expression and block fuel charges
after any conversion. `ReplayOperand.blockProjection` uses that tail
visit under the extended function environment and carries the recording
through `leave` and the enclosing expression.

The gate checks that `{ self }` belongs to this family. The selected
recursive getter `{ self }.test` translates, and the receiver alone
exhausts fuel at 2 and succeeds at 3 under the installed signature.
The gate verified 1,035 expression axiom reports. All 1,102 required
imports are reachable from the preceding build targets. The sketch
retains 14 named obligations, including other computed receivers under
`derivedField`.

### Checkpoint 302, ordinary getter return conversions

`GetterSite.checks` uses `Requirements.invokeReturn` for both local
and foreign ordinary calls. The same invocation supplies the block
visit and `GetterInline.ReturnScan`. The inactive branch of
`GetterSite.routes` carries both to `GetterSite.inlineTerm`, which
now handles the result conversion without a premise from its caller.

The depth controls pass at 2 and 62 sets and for equal types at 63.
Widening at 63 sets reaches `natDepth` at the getter tail. A caller
marker cannot mask the return check. The expression, layout and visit
gates verified 1,033, 618 and 1,039 axiom reports respectively.
There are 14 named obligations. `derivedField` still needs replay
outside self and local projection chains, callee block translation,
and the retry triggered within an inactive getter body.

### Checkpoint 301, direct literal bounds from checked visits

`directLiteralBounds` discharges `bitDigits` using the existing scan
trace and selected checker history. For a nonempty set of untyped
literals, the element check keeps the supplied hint through the loop.
The literal's scalar type rules out a record with the same layout.
The probe recording then identifies the direct membership slot, so
the slot proof applies even to negative literals and repeated elements.

All five fields of `DirectLiteralBounds` are now proved. The sketch
uses the theorem directly and retains 14 named obligations, including
`scanVisits`. The gate verified 1,033 distinct expression axiom reports.

### Checkpoint 300, expected scans at every argument slot

`SlotPath.expected` follows the enclosing scanner visit to the selected
argument. Collection entries use the scanner's own order, including paired
map keys and values. Membership covers both the direct literal-set shortcut
and the ordinary container scan. Record initializers follow the explicit
field or spread edge, allowing shorthand neighbours. Combining this with
the committed layout gives `SlotPath.digits`. The remaining part of
`bitDigits` is the separate literal-set member bound. All 1,029 audit
reports passed. The sketch still has 15 named obligations.

### Checkpoint 299, layout at every immediate argument slot

`Slot.enclosed` follows all seven checker positions to their committed
boundary, including a spread, a terminal else and an element selected
after a collection seed. `SlotPath.immediateLayout` uses the existing
slot progress and lexical preservation proofs to transport the unit
and owner. It needs no recursive value visit at the argument.

The audit covers 1,022 declarations. The scanner side of these slots
and the literal membership case of `bitDigits` remain. There are 15
open obligations.

### Checkpoint 298, index keys and sequence results

`VisitPath.indexDigits` relates the key's result layout to the
index domain through the expected-type check. `VisitPath.seqDigits`
uses the scope after the optional filter for the recording, while
the scanner visits the value before the filter. Both use the
expected-type scan recovered from the parent.

The expression audit covers 1,019 declarations. Argument slots and
literal set members remain in `bitDigits`. The count stays at 15.

### Checkpoint 297, direct bit-vector literals in match arms

`VisitPath.armDigits` establishes the arm case of `DirectLiteralBounds`.
It lifts the actual row through its scrutinee, checker prefix and
pattern scope. `Enclosed.immediateLayout` uses the committed address
and compatibility after the expected-type check to recover the final
width and sign. `ScanTrace.literalAt` recovers the magnitude check
even when the expected-type scan ends without visiting the value.
This covers both positive and negated unsuffixed integer syntax.

The expression audit covers 1,014 declarations. There are 15 open
obligations. The other four parts of `bitDigits` are argument slots,
index keys, sequence results and literal set members.

### Checkpoint 296, all interior projection conversions

`ReplayOperand` now needs only the self or local leaf and the absence
of a function resolution for each stored field. The induction handles
mixed named and positional steps with no premise on any destination.
`Enclosed.nominalPlain` excludes conversions on nominal bases and
discharges the getter argument check. Tuple bases can have a genuine
conversion. The induction uses the recorded pair in that case.

`BodyUse.replayComputed` reaches the committed receiver through its
field parent, including the resolution write after the child. It works
under any incoming marker at the retry budget. The sketch uses this
proof for recursive retries. Other receiver forms and getter bodies
remain in `derivedField`. 15 obligations remain.

The audit covers all public theorems in `BodyExprReplay`. The three
plain-only cases have been replaced by the direct, component and stored
projection proofs. The final gate reports 1,010 expression declarations.

### Checkpoint 295, replay tuple projections with a conversion marker

The projection scan lemmas recover the exact two-step cost after
the conversion charge, and the stored-field scan also returns the
conflict check for the name. `componentProjection` uses the nested
tuple's own source and scan. Its child translation receives whichever
marker the outer conversion selected. 15 obligations remain.

### Checkpoint 294, replay marked projection leaves

`ProjectionReplay` accepts the actual checker exit and a nested
check from the same committed root. `directProjection` handles
both self and local leaves for any incoming conversion marker and
any retry budget covering the scan. `replayName` ties the resolution
to the saved owner across the body and its finishing writes.
15 obligations remain.

### Checkpoint 293, pay the actual interior conversion charge

`Enclosed.replayRead` recovers the source and any conversion pair
from the saved address of an unhinted check. `Enclosed.replayValue`
uses the records lane's `PartsAt.convert` when the marker changes.
If an enclosing marker already names this span, translation may
spend the reserved step on the raw expression. Neither case assumes
that all tuple components exclude conversions. 15 obligations remain.

### Checkpoint 292, derive interior nominal conversion exclusions

`ReplayOperand.stored` no longer asks for an empty destination on
the child. `storedReady` applies `VisitPath.receiverPlain` at the
committed field check using the retained nominal type and retry scan.
That argument covers every named step of a mixed projection chain.
The tuple case still needs separate treatment since the checker can
convert one element of a tuple. 15 obligations remain.

### Checkpoint 291, computed getter retry at the checked visit

`BodyUse.replayComputed` applies the projection induction to the
receiver at the original getter visit. The retry supplies the smaller
budget and the extended function environment. The records lane's
`DerivedSite.markedReceiverReady` uses records roots and a different
scan context, so the proof uses the shared scan and projection lemmas
with expression paths. The sketch now requests receiver replay only
outside unconverted projection chains from self or a local. The scanned
bodies, nested Nat return and body-triggered retry remain in
`derivedField`. 15 obligations remain.

The merge of PatternReplay through `c3ddfc892` carries the ambient scope
through the private guard proof and preserves record pattern bindings
across the role write. The checker-write, limits, statement and visit
scripts passed on the first merge. The follow-up passed all 88 required
limits lines. Neither repair changes a shared judgment.

### Checkpoint 290, replay named stored fields

`storedReady` uses the committed field resolution to rule out a
derived call, then recovers the owner row and translates the selected
slot under the retry environment. The proof uses the recorded owner
at this visit. 15 obligations remain.

### Checkpoint 289, replay tuple components

`componentReady` obtains the tuple layout and indexed result from
the committed operand, then translates its base at the expected tuple
type using the retry budget. This works at any projection depth.
15 obligations remain.

### Checkpoint 288, replay leaves under an arbitrary function environment

`ReceiverReplay` keeps the original checker path and type layout while
allowing the retry scan to supply a different budget. Its self and local
leaves recover the same scope entries and local resolution with any
function environment, including the recursive extension. Both value and
expected-type translations are available. 15 obligations remain.

### Checkpoint 287, retry budgets for computed receivers

`ReplayOperand` covers unconverted chains of stored fields and tuple
components starting from self or a local. `componentScan` and `storedScan`
recover the child scan exactly two fuel units below each projection on
the retry. The original checker visit stays separate. 15 obligations remain.

### Checkpoint 286, discharge receiver layout agreement at retry

`GetterSite.parameterLayout` identifies the actual declared
parameter with the receiver id. `GetterSite.inlineTerm` now uses
the receiver layout directly in the recursive binding, replay
environment and retry block. `derivedField` still needs computed
receiver replay, body translation and the inactive return or retry
branches. 15 open.

### Checkpoint 285, getter parameter identity in the selected model

`GetterOwner.parameter` uses the setup book and the statement
lane's callable links to identify the function and home unit of
the recovered header. The nominal receiver type from registration
therefore agrees with the actual first parameter in the final
declaration, through both drains and model lowering. 15 open.

### Checkpoint 284, preserve receiver-only signatures through registration

`Ordinary.registeredReceiver` follows the successful owner lookup,
empty parameter loop and actual function write. Formula registration
rejects a receiver. Every later header and unit preserves the entry
using the same callable frame, including when type checks enqueue
other methods. The result identifies the parameter as the nominal
owner id. 15 open.

### Checkpoint 283, nominal receiver lookup

`Ordinary.nominalOwner` identifies both the result type and the
unchanged state, strengthening the previous local state-only proof.
`Ordinary.namedReceiver` specializes it to the qualified name and
depth used to register the receiver parameter. 15 open.

### Checkpoint 282, preserve earlier callable entries during registration

The expression lane's registration induction now carries
`Pass.CallFrame` through preparation, individual header checks and
both loops. The duplicate check protects every previously present
key across an ordinary insertion. The read guarantee uses the
existing no-duplicates condition on the final registration log.
`Ordinary.registrationCalls` exports the complete interval. 15 open.

### Checkpoint 281, recover the receiver owner at the getter site

`GetterOwner.registered` traces each final derived row through the
only pass that appends it. The struct, field name, nominal lookup and
valid ordinary header all share the same unit and item.
`GetterSite.owner` applies that result to the key reconstructed by
translation. The remaining receiver step in `derivedField` is to
follow this header's first parameter through callable registration
and establish the layout equality used by recursive retry. 15 open.

### Checkpoint 280, concrete owners at the end of checking

`GetterOwner.concrete` transports nominal name absence through the
definition pass with `BodyRecords.definedNames`, then through header
registration and the committed visits. A selected struct with a final
nominal lookup must have passed the non-generic filter. 15 open.

### Checkpoint 279, generic names stay out of the nominal table

`GetterOwner.genericVacant` follows a selected generic struct's name
through the complete type reservation loop, including imported
aliases and atom registrations. The source struct updates the
generic table. Every nominal insertion has a different key by
`soleOwner`. 15 open.

### Checkpoint 278, unique getter owner source

`GetterOwner.soleOwner` applies the selected declaration-key
uniqueness twice, first across units and then within the file. Any
declaration of the same nominal key must be the original struct,
including when its parameters are nonempty. 15 open.

### Checkpoint 277, getter headers from concrete declarations

For a non-generic struct, every derived function occurs in the actual
ordinary header list with that owner and no trait. The key made from
this header is the qualified field key. Neither proof parses the key
back into identifiers. Establishing that the owner of a registered
row passed this filter remains part of `derivedField`. 15 open.

### Checkpoint 276, active retry in the field case

`GetterSite.inlineTerm` now invokes the recursive equation using
the smaller receiver scan, the block scan and the active predicate
facts. The sketch supplies `BodyUse.replayGetter`. The active branch
still needs agreement of the receiver and parameter layouts,
replay for computed receivers and translation of the unpacked body.
The inactive branch retains the ordinary body, nested Nat return
and body-triggered retry cases. 15 obligations remain.

The merge of whole-bodies `68905d8d2` required refreshing stale
slot and replay imports. Focused builds verified 563 layout and
985 expression axiom reports.

### Checkpoint 275, recursive getter inline equation

`GetterInline.retry` constructs the actual `inlineFn` result from
the receiver translated under the extended signature and a block
translated after unpack. It packs the replayed argument, checks
the installed signature and introduces the recursive binding.
The first receiver term may have a different type. The replayed
term must have the declared argument layout. 15 obligations remain.

### Checkpoint 274, singleton receiver unpack

`GetterInline.unpackReceiver` supplies the packed variable, projects
the singleton and binds self. The ordinary block runs at the scanned
residual fuel. A result block has one extra step because it bypasses
`trBlockAt`. `retryError` separates the recursive sentinel from fuel
exhaustion for every key by length. 15 obligations remain.

### Checkpoint 273, direct receiver replay

`BodyUse.replayGetter` translates self and local operands under the
extended function environment and reduced budget. It reuses the
lexical context and the receiver's own scan. A computed operand
still needs translation at the new indices. 15 obligations remain.

### Checkpoint 272, second receiver scan at a field visit

`ScanTrace.resolvedField` retains the projection from the actual
scanner context to the caller at the reduced receiver budget.
`GetterSite.retry` uses it with the selected predicate's active
stack and empty signature table. Both scans have the same source
lookup. The block has the singleton signature and its own recording
key. 15 obligations remain.

### Checkpoint 271, recursive getter fuel

`GetterInline.retryScan` recovers the second receiver visit at
`n - 1` in caller scope and the block visit at `n - 4` with the
singleton signature installed. The latter implies `4 < n`.
The proof uses the active stack and absence of an installed
signature and excludes Nat parameters and results on this route.
15 obligations remain.

### Checkpoint 270, inline reduction in the field induction

`GetterSite.inlineTerm` applies the ordinary equation at the
visited receiver and scanner budget. The field case now asks for
the scanned callee block and return evidence, or a retry. A retry
needs either the active predicate facts or an actual first-attempt
`recErr key`. The scan alone does not imply block translation.
`derivedField` is still one of 15 named obligations.

The focused builds after merging whole-bodies `061ba2b21` checked
532 layout reports. The expression gate now checks 978 distinct
reports, including the inline equation and its use here.

### Checkpoint 269, ordinary getter inlining

`GetterInline.ordinary` proves the actual `inlineFn (n+2)` equation
from a translated block at `n` and the return scan. It clears the
foreign-method guard using the result layout, checks both stacks,
and uses the exact receiver to choose the environment. It assumes
neither that an inactive call cannot recurse inside its body nor
that its first translation always succeeds. Records can use this
theorem with the marked or unmarked caller. 15 obligations remain.

### Checkpoint 268, getter return conversion

`GetterInline.finishTerm` preserves the declared layout. It skips
already marked tails and reuses the statement proofs for scalar
and nested Nat. Only an unmarked nested Nat needs `ReturnScan`,
which explicitly asks for the tail type under the callee key and
a successful conversion check. The body scan alone has not proved
this premise. 15 obligations remain.

### Checkpoint 267, binding the getter receiver

`GetterInline.runOnce` turns a translated block in the chosen
receiver environment into the first inline result. A variable
keeps its binder. A computed receiver is let-bound exactly once.
`bindEmpty` spends the second step before entering the ordinary
or result block translator. Block success is still a premise.
15 obligations remain.

### Checkpoint 266, fuel for an ordinary getter body

`GetterSite.routes` retains the inactive stack test and the strict
bound `2 < n` from the successful block scan. The remaining block
budget is positive even for a body with no statements. The same-key
predicate route has no such scan and remains separate.

For induct-records at `ff436e96f`, `ScanCases.inlineGetter` already
supplies the translated receiver. Import `BodyExprInline` directly
for shared inlining lemmas with the actual caller (including its
marker) and `n = remaining - 1`. The expression lane owns this
reduction. Records can supply its own `DerivedSite` evidence without
importing the expression visit induction. 15 obligations remain.

### Checkpoint 265, getter dispatch at a selected caller

`VisitPath.pureCaller` recovers the empty recursive signature table
and the signature of a pure root through lexical extensions.
`GetterSite.routes` uses these facts and the active key to obtain
the ordinary body scan or identify a same-unit call to the selected
predicate itself. Only that latter dispatch starts with the getter
already active. An ordinary call can still discover recursion inside
its body. The remaining `derivedField` proof must handle translation
and retry. There are 15 named obligations.

### Checkpoint 264, ordinary getter scans

`GetterSite.checks` extracts positive inline fuel, the declared
parameter layout and the foreign result restriction. For an ordinary
call, `GetterBodyScan` gives the body visit at exactly two fewer fuel
units. A foreign call clears both the active stack and recursive
signatures. A local call enters this branch only when the key is
absent from both. Recursive retry and body translation remain part
of `derivedField`. All 15 obligations remain open.

### Checkpoint 263, receiver-only getter declarations

`GetterSite.declaration` combines `invokeArity` at the scanned call
with declaration correspondence at the committed visit. The getter
has a receiver, an empty source parameter list and exactly one
signature argument. This also applies after a conversion charge.
The `derivedField` case now has the declaration at the point where
it must inline the body. Arity alone does not establish body
translation or the recursive retry. There are 15 open obligations.

### Checkpoint 262, indices at every nested visit

`VisitPath.indices` derives the checker state and expected type
invariant from selection for every visit, including flattened prefixes.
The match case now uses `checkedBranches` whenever the checker depth
covers the resolver fuel. Entry matches already have this bound.
`patternFacts` remains only for deeper matches where the resolver
budget exceeds the checker depth. An arm visit alone gives no such
fuel inequality. There are 15 obligations open.

### Checkpoint 261, record initializer and spread indices

`recordIndices` follows the successful checker prefix through generic
specialization. It establishes validity at the first initializer and
at the end of the override loop, each at its own allocation extent.
`Initializers.indices` transports the declared field types up to a
selected explicit field. `spreadIndices` rules out an out-of-bounds
owner via the successful struct lookup, then carries the owner through
all overrides, including shorthand fields. `Slot.indices` now handles
every expression argument slot. The count remains 15.

### Checkpoint 260, collection indices

A list seed can be checked before the visit to the first element.
`StepPosition.indices` preserves that seed through earlier checks and
uses its result at the skipped position. `RowPosition.indices` carries
the value hint through a key check and both inferred hints to the next
row. The remaining work for nested `patternFacts` includes record
initializer and spread visits, the path induction and resolver depth.
All 15 obligations remain open.

### Checkpoint 259, conditional indices

`IfPrefix.indices` follows the seed search through the whole branch
array and the fallback else. The first guard can therefore start
after an allocating branch. `IfFirst.indices` transports the hint
through that guard. `ElsePosition.indices` distinguishes an early
else at the original input from one checked after the then block.
These steps leave 15 obligations open.

### Checkpoint 258, tuple, comprehension and block indices

`Element.indices` moves the remaining tuple hints through the actual
prefix of checked elements. In a comprehension `FilterRun.indices`
accounts for allocations by the filter before checking the value.
`NameVisit.indices` uses the annotation result at a binding and carries
the block result hint past each completed binding. There are 15 named
obligations open.

### Checkpoint 257, indices after flattened prefixes

Boolean and arithmetic chains advance through every checked leaf.
The arithmetic hint comes from the first scalar and survives each
later check. Typed chains preserve the checker result of each join,
including any type allocated in `binaryValuesAt`. Both the contextual
and inferred right operand use that result at its actual extent.
These proofs cover skipped prefixes in the nested match index
induction. The count remains 15.

### Checkpoint 256, indices for nested operand visits

`PairPosition.indices` uses the state after the first operand in
either checker order. `MemberOrder.indices` covers the inner-only
bit-vector probe and the reverse order where the container supplies
the element type. `Domain.indices` extracts a map key or the sequence
index type. `endpointIndices` handles both standalone ranges and
membership bounds. These are steps toward `patternFacts` for nested
matches. Resolver depth remains separate. All 15 obligations remain.

### Checkpoints 254 and 255, converted getter scans

`ScanTrace.resolvedField` subtracts the conversion charge before
dispatch. For a converted visit with fuel `n+2`, the marked field
has `n+1` and both the receiver and inline call have `n`. For an
ordinary visit with `n+1`, both also have `n`.

`GetterSite` packages the receiver check, resolution write, layout,
registered function and matching scan for either branch. The receiver
scan can now have less fuel than the parent visit minus one. The
self and local path proofs use that exact scan. The records lane's
`ValueScan.scanCx` preserves the original self scan when translation
installs a marker.

`BodyUse.markedFields` reduces a resolved converted field to
`PendingCall` under the marker. In `effectiveMeet` this leaves the
computed receiver and the inline call, along with the other unhandled
forms. The ordinary case still needs only inlining in `derivedField`.
There are 15 open obligations.

### Checkpoint 253, caller markers on direct getter operands

`BodyUse.directGetter` reads self and local path receivers with the
caller's marker. Only the marker changes, so the same bindings, layout
and name recording suffice. As in the records lane at `dbc4702ee`,
`getterArguments` now uses that marker for both the receiver and the
pending inline call. The ordinary field branch specializes it to
`c.met`. Applying the converted field scan to an expression visit is
still part of `effectiveMeet`. There are 15 open obligations.

### Checkpoint 252, marked suffixed literals

`BodyUse.markedSuffix` uses the checked width and signedness for the
literal lookup. The same scanner bounds check used by the ordinary
case supplies the parsed magnitude under the marker. This proves the
conditional re-entry result without assuming that the checker writes
a conversion for a bitvector. There are 15 open obligations.

The shared frame now projects domain support from the second
component of `Good.takeBinder_mk`. The quantifier lane supplied this
adaptation at `8f9e5e20a` after #440 added pattern protection.
The shared judgment is unchanged.

### Checkpoint 251, computed getter receivers

The records lane's `DerivedSite.receiverReady` and `ScanCases.pending`
at `e362ada9c` supply the descent for a records visit. A local
expression visit can also finish at the inner check. Its matching
`VisitPath.getterReceiver` edge requires the actual field resolution,
an unconverted parent and the receiver scan at the exact remaining
fuel. The field anchor and resolution interval already cover the
receiver followed by the getter's name write.

`BodyUse.pendingGetter` fills the receiver side of the shared
`BodyRecords.PendingCall` from the expression induction. Only the
inline call on the translated term remains in `derivedField`.
There are 15 open obligations.

Rechecking the traversal also required unfolding the role-indexed
`countAt` for zero occurrences and qualifying the source `TypeExpr`
in the shorthand proof. The shared judgment is unchanged.

### Checkpoint 250, marked nullary constructors

`ctorAtPath` uses the recorded declaration, index and payload
for any conversion marker. The plain `ctorTerm` and the marked
`BodyUse.markedCtor` share this proof. The latter pays for the
conversion before the lookup.

`BodyUse.markedPaths` handles both simple paths and generic members.
It uses the local path rule, excludes model atoms and applies the
constructor rule. Of these path forms, only a constant can reach
the remaining obligation. The proof passes on its name write and
subsequent type lookup. There are 15 open obligations.

### Checkpoint 249, marked local paths

`PathForm.paid` reads both path forms from the scanner. It keeps
the extra unit paid for the path lookup after any conversion and
the clean resolution at the path span. `cleanReceiverPath` now
uses this same result. `PathForm.marked` reduces a re-entry to
the lookup with the original marker.

`BodyUse.markedLocal` uses the records family's `localPathRun`
and the expression path recording to resolve the checked binding.
It checks the local table before the receiver fallback, including
a local named self. Nonlocal paths remain in `effectiveMeet`.
There are 15 open obligations.

### Checkpoint 248, marked Boolean and self reads

`BodyUse.markedSelf` uses the receiver slot from the checked frame
and its binding in the current target environment. It works for
both finishing rules, including inner visits without a separate
receiver projection. `BodyUse.markedBool` recovers the Boolean
layout from the checker body. Both use the fuel left after the
conversion charge and the marker at the actual occurrence.

These are conditional translation results. They do not assert that
the checker requests a Boolean conversion. There are 15 open
obligations.

### Checkpoint 247, marked value fuel and integers

`BodyUse.markedScan` rules out the immediate bitvector shortcut
using the conversion pair. Even an expected-type visit therefore
supplies the actual value scan and positive remaining fuel after
the conversion charge.

`BodyUse.markedLiteral` uses that fuel and the scanner's bounds
checks to translate integer literals and folded negatives with the
marker set. The other marked translations remain in `effectiveMeet`.
There are 15 open obligations.

### Checkpoint 246, effective conversion inputs

`BodyUse.conversion` follows both the full and inner checker paths to
the committed address. `BodyUse.meetInputs` uses the resulting pair
to prove the destination layout and supply a conversion witness. When
a later write narrows the source to Nat, Int witnesses the existential
without identifying the final read with the original writer.

Only the marked translation at the remaining fuel is still requested
by `effectiveMeet`. There are 15 open obligations.

### Checkpoint 245, exclude a conversion on the receiver

`SavedAddress.noCrossedType` separates the specialized type from
an ordinary fallback address. It uses the ordinary recording frame
for the queued formula case. `SavedAddress.conversion` then obtains
the records family's checked source and destination pair.

`VisitPath.receiverPlain` applies this to the actual receiver under
the field. Its nominal type excludes every conversion source, so the
direct proof covers self and visible local receivers without asking
the caller to prove an empty conversion slot. This also supplies the
absence fact for computed receivers. There are 15 open obligations.

### Checkpoint 244, direct getter receivers

`BodyUse.directGetter` translates an unconverted self or local
receiver. For self, `getterSelfScan` uses the recorded layout to
supply the records family's `ProjectionBase.selfValue`. For a local,
`BodyRecords.localPathRun` identifies the lookup and write. The
enclosing visit preserves the name through both resolution writes.

The induction sketch uses `BodyUse.getterArguments` with the records
family's `PendingCall`. It asks for receiver translation only outside
`DirectReceiver`, and inlining must use the same term returned by
that translation. The registered key is already available.

There are 15 open obligations, including `derivedField` for those
remaining receivers and the inline call.

### Checkpoint 243, resolution of a local getter receiver

`cleanReceiverPath` recovers the path budget and clash check from
the actual receiver scan. `VisitPath.receiverName` uses the local
write at that path, keeps it through the getter write, and excludes
a shadowing specialization via the committed parent. The local name
and field name need not share a span.

The records merge includes the marked receiver proofs at 6e9a1d90.
The predicate let proof now passes the arguments of this branch's
`RhsChildren.translate`. Its separate lookup law still provides the
destructuring read. There are 15 open obligations.

### Checkpoint 242, dispatch a resolved field

`VisitPath.fieldBase` reads the unhinted receiver from the enclosing
field's committed slot before choosing the stored or derived branch.
`ScanTrace.resolvedField` rules out an inherited resolution on a
stored field. For a function it recovers both scans at the same
budget in the original expression context.

The sketch uses `BodyUse.getterTerm` with the committed signature
from checkpoint 241 and the statement family's `Fields.derivedTerm`.
The remaining `derivedField` goal needs the receiver term and
`inlineFn` applied to that exact term. The stored-field visit consumes
a different amount of fuel and requires an absent resolution, so it
cannot serve as the getter's receiver visit.

There are 15 open obligations.

### Checkpoint 241, committed getter signature and key

`VisitPath.getter` follows the field-name write through the remainder
of the visit. `Pass.During.derivedField` supplies a final function
signature with the checked result type. The same preserved row and
`BodyStmt.methodKeys` identify the translator's qualified getter key
with the scanner's effective resolution. This covers a derived lookup
after a stored-field miss. The signature alone does not translate the
receiver or inline the getter body.

There are 15 open obligations.

### Checkpoint 240, match plans at statement depth

`BodyUse.checkedBranches` obtains the final tables, registry and
constructor names from the committed visit. Its child proof receives
the selected checker row in both dispatches. Local absence is passed
as a preservation implication so a caller can use the forward frame
without assuming reverse visibility at an arbitrary nested scope.

`BodyUse.entryBranches` supplies both the indices and the extra
resolver depth for matches at statement boundaries. The induction
sketch uses it there. The remaining `patternFacts` case is nested.
`VisitPath.arm` accepts a scanned child without relating its fuel
to its parent's budget. The nested proof needs the actual queue or
flat selection budget before it can use the same resolver bound.
There are 15 open obligations.

### Checkpoint 239, checker indices through match prefixes

`matchIndices` reads the scrutinee type from the state that checked
it. `Prefix.indices` retains that type and the actual arm hint through
scope entry, pattern checking, the body and scope exit. When the first
arm supplies the hint, `inferredIndex` uses its sibling type. This
also covers a seed arm visited out of source order. `RowAt.indices`
then gives the selected body's entry state and hint bounds.

The target is `patternFacts`. There are 15 open obligations.

### Checkpoint 238, committed checker indices

`Boundary.indices` obtains the checker state and hint bounds from
the selected statement path. `actionIndices` reads the result of
the committed declaration and follows each action step. The final
negative action probe may extend the table again before the value
check. `VisitPath.unitBound` transports the unit bound through caller
agreement, including in nested lexical contexts.

These are inputs to `patternFacts`. The nested checker states and
their actual hints still need to be reached from these boundaries.
There are 15 open obligations.

### Checkpoint 237, shared arm continuation

`ArmScan.checkedPlan` supplies both the forward frame and reverse
visibility to one child continuation. It uses the queue proof on
an ordered dispatch or retry, and `ArmSchedule.selectedFlat` on
a constructor hit. Neither case takes an abstract pattern history
or assumes that an arbitrary `ArmContext` identifies its row.

This proves the arm plan given the checker indices, table suffix,
registry, caller scope, type and fuel facts in its signature.
Supplying them from the committed visit and carrying local absence
to shorthand reads are still open. There are 15 open obligations.

### Checkpoint 236, route costs from the queue

`QueueScan.orderedFrom` lets the existing ordered induction retain
source information at the remaining queue fuel. The original
`QueueScan.ordered` specializes it to `FromArms`. The new
`QueueScan.routed` lifts a route from a pending queue item back
to its source arm, accounting for both skip and expansion steps.

`QueueScan.checkedOrdered` applies the selected-row result at each
visited head. It supplies the original row, actual arm context,
body scan, frame and reverse visibility to the child translation.
It needs depth for the initial queue only. There are 15 open
obligations.

### Checkpoint 235, checked ordered heads

`ArmSchedule.selectedOrdered` selects the row by source membership
and route. It uses `Sibling.Route.checked` and `Sibling.installed`
for the guard frame over the caller's outer scopes, and
`RowAt.orderedLocals` for reverse visibility. Both directions use
the same row and the same translated pattern. This avoids requiring
the later sibling's temporary checker stack to equal the arm entry.

The existing queue induction still forgets the route cost when
expanding alternatives. There are 15 open obligations.

### Checkpoint 234, ordered pattern bindings

`orderedLookup` follows the statement lane's ordered route. Skips
spend queue fuel, and expansions descend one checker level.
For the first alternative it uses restoration of the sibling suffix.
For a later alternative it carries absence through `laterSibling`.
At the leaf it reuses `BodyRecords.guardLocalsAt` with the actual
checked pattern and ordered lookups.

`RowAt.orderedLocals` handles the recorded narrowing to Nat and
composes with the parent scope. It requires a scanned pattern and
a route to that leaf with enough depth. There are 15 open obligations.

### Checkpoint 233, missing names in a later sibling's full stack

An ordered pattern uses the record lane's guard proof on the
actual checker stack. The statement replay's head agreement
alone says nothing about the temporary stack below that head.
`siblingAbsent` combines agreement with the saved first stack.
`laterSibling` follows `Sibling.Visits` to retain this absence
implication with the checked pattern, indices and table suffix.
It uses the statement lane's restoration theorem for each suffix.
There are 15 open obligations.

### Checkpoint 232, one checked row for both directions

`ArmSchedule.selectedFlat` follows `pickedArm` to its pattern hit,
then uses the statement lane's `checkedRow` to obtain that row's
indices. It returns `FieldWrites`, forward `Exports` and preservation
of local absence for the same checker input and arm body. This
avoids identifying an arm by its body when expressions repeat.

`ArmSchedule.flatHistory` projects the existing flat-history goal,
including the narrowing case. These results require the checker
index, registry, table suffix, constructor-name and depth facts.
They do not exclude arbitrary crossed rows in `ArmContext.flat`.
Ordered arms and integration into shorthand reads still remain.
There are 15 open obligations.

### Checkpoint 231, selected alternative payloads

`RowAt.flatLocals` discharges the sibling agreement and write
premises for a successful flat probe on a checked row. It uses
`flatRoute` and `Sibling.Route.visit` from the statement lane,
including the checker depth left after nested alternatives.
`positionalChecked` and `namedChecked` supply the actual field
writes. An empty binding list needs only `RowAt.absentBefore`.

The row has to be selected by this probe, with the checker indices,
depth, constructor table and registry facts in scope. There are
15 open obligations.

### Checkpoint 230, reverse visibility across siblings

`BodyExprArmNames` uses the statement lane's `Sibling.Agrees` in
reverse. A later alternative has a private scope above the first
alternative's bindings. `FieldWrites.under` transports its writes
over the arm caller's outer scopes using `Guard.underPush`.
`RowAt.siblingLocals` then applies `Sibling.exportsOf` with the
checker row as the source. A missing checker name is absent in
the transported writes, so the translated payload cannot bind it.

The start of `FieldWrites.reflects` is now independent of the row's
entry, since the transported writes can start in a different state.
The selected leaf still needs to supply these writes and the sibling
agreement. There are 15 open obligations.

### Checkpoint 229, flat payload names

`RowAt.absentBefore` uses the checker pattern scope to recover absence
before a row. With a parent reflecting absence, `flatLocalLoss` then
locates any new conflict in the selected constructor's binding list.
`FieldWrites.boundNames` proves that every spelling on that list
remains visible after all writes, including repeated spellings.

`FieldWrites.reflects` still needs absence in the checker row to
imply absence after the selected field writes. The existing
`Exports` direction alone does not give that implication. No new
assumption was added to the sketch. There are 15 open obligations.

### Checkpoint 228, isolate the match-arm scope transition

The sibling proofs in `BodyExprVisitContext` now retain the full
checker body and owner. Projecting that pair gives the existing
caller conclusions. `VisitPath.localsOrArm` uses the same equalities
for tuples, arguments, pairs, membership probes and skipped prefixes.

A failure to reflect local absence implies an `ArmLocalConflict`.
The witness includes a parent that reflects absence, a checker
row, an arm context and a child that fails to reflect absence.
This is a disjunction, with no assumed exclusion of such witnesses.
In particular a flat arm selection still needs to line up its
bindings with the original checker row. There are 15 open obligations.

### Checkpoint 227, local absence at statement and block boundaries

`statementLocals` follows the actual suffix and uses the records
lane's exclusion of `LocalConflict` at an action move. `Boundary.locals`
covers predicate results, initializers, guards, require-let scrutinees
and returned values, including a failed action probe.
`NameVisit.locals` transports the invariant through named block
prefixes, preserving the old scope for an initializer and adding the
name for later visits. There are 15 open obligations.

### Checkpoint 226, declaration-order shorthand reads

`BodyUse.shortSources` uses the actual prefix to identify the
checker scope. A visible local writes its spelling, including
`self`. With no checker local, the scan rules out constants and
atoms. The remaining constructor uses a registered, empty payload
at the recorded index. `BodyUse.orderedFields` instantiates
`BodyRecords.RecordScan.orderedRow` for ordinary and computed
spread scopes, including the receiver fallback and local precedence.

This still takes `ReflectsLocals` for the free-name case, the row
scan, and translations of the explicit children. The expression
induction has to supply those inputs. There are 15 open obligations.

### Checkpoint 225, committed shorthand writes

Merged the records proofs at `41fd69ecb`. Their `Visit` requires
a full expression check. `BodyUse.nameWrite` uses the body endpoint
instead, so the same argument applies on a left-first inner check.
`BodyUse.shortWrite` takes the records lane's `RowChecks`, `FieldRoute`
and `RecordScan.shortResolution` and follows the identifier write
through source-order siblings, a spread or constructor tag, and
the enclosing run. There are 15 open obligations.

### Checkpoint 224, explicit struct fields

`FieldsBuilt.published` recovers the checker loop for ordinary and
specialized declarations from the records lane's `FieldPublication`.
A reserved row uses the empty loop. `BodyUse.rowWork` combines
`checkedPublications` at the final table with `VisitPath.afterExit`
at the struct body. This supplies both parts of `RowWork` for the
existing explicit-field and spread translation, including fresh owners.

The sketch now invokes that proof directly. Only variants and
shorthand remain in `recordFields`. There are 15 open obligations.

### Checkpoint 223, stored and derived field recording

`fieldOwner` uses the same interval for a stored field as for its
base. This retains the owner's row even if the base allocated it.
On a miss, `ScanTrace.fieldClean` obtains conflict freedom at the
field identifier. The base check preserves the caller, recording flag
and owner, so the derived function write reaches the effective read.
This discharges `fieldOwner`. The translation of a derived call
remains separate, as does deriving the scan trace. There are 15
open obligations.

### Checkpoint 222, path recording and constructor rows

`IntervalGap.impossible` exhausts the visit constructors.
`VisitPath.afterExit` places each successful expression body exit
before the final state of the selected run. It applies to full and
intrinsic checks and needs no scan premise.

This closes two obligations. `pathRecorded` transports the actual
resolution write using the existing `ScanTrace` for conflict
freedom. Deriving that trace remains the separate `scanVisits`
obligation. `ctorPayload` transports every allocated constructor
row, including a fresh unlisted owner, from the body exit. Neither
proof changes a judgment or the selection. There are 16 open
obligations.

### Checkpoint 221, typed prefix resolution intervals

`VisitPath.typedInterval` handles each typed accumulator from
its enclosing run, including a skipped left prefix. A kept hint
checks both operands in source order. An inferred pair or sibling
uses the actual full or intrinsic check. There are 18 open obligations.

### Checkpoint 220, Boolean and arithmetic prefix intervals

`VisitPath.logicalInterval` and `VisitPath.arithmeticInterval`
recover the enclosing check for skipped prefixes. The continuation
includes all right operands still to run. The coverage and interval
proofs share `VisitPath.logicalFlat` to rule out skipped implication
nodes. There are 18 open obligations.

### Checkpoint 219, match arms and paired operands

`IntervalGap.arm` follows the selected row through scope exit,
the remaining arms in checker order and exhaustiveness. For
`PairOrder.exitInterval`, a left-first pair uses the intrinsic
right check. A right-first pair uses both full wrappers. The
interval for an ordinary pair includes the final binary operation.
There are 18 open obligations.

### Checkpoint 218, argument and sequence intervals

`IntervalGap.argument` covers every `Slot` constructor. An explicit
initializer crosses later fields and any spread check. A spread
uses its own terminal check. For a binder-free sequence accumulator
the filter precedes the value, and both precede scope exit.
There are 18 open obligations.

### Checkpoint 217, conditional resolution intervals

`IfPrefix.blockAfter` locates the first then-block after the
actual guard and follows the rest of the flattened chain. Both
the guard and nested then-block visits inherit that interval.
`ElsePosition.exitInterval` accounts for a terminal else that
supplied the seed before the guard or ran after the block.
There are 18 open obligations.

### Checkpoint 216, nested block resolution intervals

`NameVisit.exitInterval` follows the exact binding prefix to a
right-hand side or tail. For an initializer it accounts for the
pattern and all remaining statements. `NameVisit.blockInterval`
also crosses the matching scope exit, so it applies to a standalone
block and a then-block. There are 18 open obligations.

### Checkpoint 215, seeded collection resolution intervals

`ListPosition.exitInterval` locates a sequence or set element
in the actual inferred order. A selected seed must survive the
entire loop. A later element needs its own suffix, with no new
check at the reused seed. The set result also covers direct
membership descent through a literal set. There are 18 open
obligations.

### Checkpoint 214, tuple and map resolution intervals

`Element.exitInterval` follows the remaining tuple elements from
the chosen check. `RowPosition.exitInterval` also includes the
current value when the selected expression is a map key. It works
for a direct value and for a value under the duplicate-key guard.
There are 18 open obligations.

### Checkpoint 213, membership resolution intervals

`MemberOrder.intervals` gives the probe's body interval and the
full container check in both evaluation orders. For a bit-vector
probe it uses the actual intrinsic exit. A range bound can use
the container's continuation even if translation jumps straight
to the bound. These cases still need the final nested-visit split
for `pathRecorded`. There are 18 open obligations.

### Checkpoint 212, nested resolution intervals

`VisitPath.intervalOfGaps` rules out all statement boundaries as
first failures, using the successful checker run and selection. The
remaining `pathRecorded` goal in the sketch concerns a nested
visit whose enclosing value checks already have their intervals.
Both full and intrinsic checks supply a body interval. The direct
lemmas cover projection, unary, index, range and scrutinee visits,
including the resolution write after a derived-field lookup. There
are 18 open obligations.

### Checkpoint 211, statement continuations for path reads

`Boundary.followed` places the actual expression exit before the
end of the selected recording. It uses `BodyRecords.rootEnd` for
the committed visit, then cuts the statement suffix at the expression
check. This includes the pattern check after a let, the refutability
check after a matching guard, and the action probe before a returned
value. Nested visits still need the interval to their enclosing
boundary. There are 18 open obligations.

### Checkpoint 210, path writes and instance conflicts

`VisitPath.pathWrite` obtains the resolution write at the path span
in either recording mode, including the constant check after the
write. `VisitPath.anchored` exposes the actual full or intrinsic
check used by the slot proof. That same committed address excludes
instance shadowing for ordinary writes. For specialized writes, a
missing final entry would itself be uncontested, contradicting
preservation. `VisitPath.resolution` still needs a resolution frame
from the body exit to the final state. There are 18 open obligations.

### Checkpoint 209, path conflict checks

`ScanTrace.pathClean` projects a successful scan to the resolution
check at the path span for both simple and generic member paths.
Expected-type shortcuts can only skip integer literals. The selected
owner depends on final instance-table membership. Transport to the
actual write still needs the recording interval and exclusion of
shadowing entries for ordinary writes. There are 18 open obligations.

### Checkpoint 208, type history closed

`Initializers.keep` threads the incoming slot through the earlier
fields and the saved slot through later ones. `RowEnd.keep` covers
both exits, with or without a final spread. `StructSlot.enclosed`
therefore covers the two positions left by `VisitGap.remaining`.

`visitSites` eliminates the first missing boundary at every expression
scope. `typeHistory` uses the selected roots and successful scan to
recover the recorded type for each successful inner visit. Both are
audited. The sketch now has 18 named obligations, down from 19.
`recordFields` still concerns translation of the struct itself,
including shorthand and unlisted declaration owners.

### Checkpoint 207, struct preparation and spread bases

`Anchored.recordChild` isolates a source field or the last spread in
the occurrence walk using `BodyLayout.Operand.focusItem`. It uses the
checker input and depth from the expression slot. `recordStartSlots`
carries the saved address past the overrides, including shorthand, so
`Anchored.spread` covers the base. `recordFirstSlots` stops before the
overrides for the remaining explicit initializer case. There are
19 open obligations.

### Checkpoint 206, exhaustive first-gap reduction

`VisitGap.remaining` splits every `VisitPath` constructor. It eliminates
the typed cases, including skipped parents, and all non-struct slots.
A guarded map value reuses its row position. A held field changes the
scope but keeps the caller and struct slot. The sketch now invokes
this reduction before the single `typeHistory` admission.

Exactly two `Slot` constructors remain in `StructSlot`.

* `initializer` needs preservation past the other fields and optional
  spread, starting at the explicit field's checker input.
* `spread` needs the state after record preparation and the initializer
  list, then preservation of the checked base through the parent exit.

The enclosing caller and parent check are already available in both
cases. There are 19 open obligations, including `typeHistory`.

### Checkpoint 205, inferred pairs and sibling checks

`PairSite.ordered` handles all four operand positions, including a
right-first check that supplies the left hint. `FoldSite.sibling`
uses the actual inner check and the state preserved by the join.
`VisitGap.typedOrder` and `VisitGap.typedSibling` apply those arguments
at the first pair and at later accumulators, including skipped parents.
There are 19 open obligations.

### Checkpoint 204, typed operands with a kept hint

`VisitGap.typedLeft` and `VisitGap.typedRight` cover both parent forms.
The right check starts after either the first left check or the full
typed prefix. The latter has a unique value and exit by
`TypedOp.Spine.sameExit`. The existing recording proof now lives beside
that theorem, so both sibling and expected-type visits can reuse it.
There are 19 open obligations.

### Checkpoint 203, shared binary child intervals

`VisitPath.typedPair` recovers the checker spine and the same two
source intervals for a regular parent or a skipped accumulator.
`PairSite` factors the left and right slot arguments used by the
logical and arithmetic chains. It retains the original caller even
when the immediate parent has no wrapper. There are 19 open obligations.

### Checkpoint 202, skipped typed accumulators

`FoldStep` covers both a direct right check and a typed step followed
by its binary value check. `VisitPath.typedSite` uses that preservation
to recover the actual typed accumulator at a skipped prefix with its
original expectation and depth. Individual typed operand positions
still need to use that interval. There are 19 open obligations.

### Checkpoint 201, operand gaps under skipped binary parents

`VisitGap.noDirect` now excludes left and right operand gaps for
Boolean and arithmetic chains even when the parent is skipped.
The left leaf of a flattened arithmetic chain must belong to a
skipped node. Each right operand uses the prefix exit and the
recording mode of its own checker run. Typed chains remain separate.
There are 19 open obligations.

### Checkpoint 200, checker depth at skipped visits

`VisitPath.flatParent` and `VisitPath.typedAncestor` retain equality
of the skipped and enclosing checker depths. The earlier projections
keep their signatures. `VisitPath.logicalSite` and
`VisitPath.arithmeticSite` use the actual parent to recover the
skipped interval and branch at precisely that depth. A skipped
implication contradicts the ordinary left depth. There are 19 open
obligations.

### Checkpoint 199, descending through skipped prefixes

`FoldSite.left` protects the saved slot through the right sibling.
`FoldSite.right` preserves the incoming slot through the left interval.
The two prefix inductions carry the actual checker tree and exit
state through any number of skipped left branches. There are 19 open
obligations.

### Checkpoint 198, left operands and skipped intervals

`FoldSite` retains a committed boundary for an interval whose root
may have no expression check. `Anchored.foldLeft` obtains it by
protecting the left write across the right operand. For an actual
Boolean leaf, `Anchored.logicLeft` recovers the full check there.
There are 19 open obligations.

### Checkpoint 197, right operands of arithmetic chains

`ArithSpine.sameExit` proves agreement on the scalar hint and
the state left by a prefix. `Anchored.arithRight` uses the shared
arithmetic replay spine with the same slot proof as Boolean chains.
`VisitGap.noDirect` rules out right operands for both kinds when
the parent is a value visit. Descents through skipped intermediate
nodes are still open. There are 19 open obligations.

### Checkpoint 196, right operands of Boolean chains

`Anchored.foldRight` uses the replay spine at `8d73e117` and its
`intervalSpine` to preserve the incoming slot across a flattened
prefix. `Spine.sameExit` recovers the precise state for the logical
right operand. An implication's left operand keeps its ordinary
depth even when it is itself an implication. There are 19 open
obligations.

### Checkpoint 195, paired visits in type history

`VisitGap.noDirect` now excludes paired arithmetic, comparisons,
subset under its temporary, and inferred typed operands with a direct
value parent. Caller agreement transfers the boundary for either exit.
The replay proof at `8d73e117` uses the same occurrence split and
checker intervals. Its existential operand does not identify the
input required by `PairPosition`, so we keep that position throughout.
Flattened typed prefixes still need their own descent. There are
19 open obligations.

### Checkpoint 194, all paired positions

`Anchored.pairRight` keeps a right-first write through the left check.
`Anchored.paired` covers all four `PairPosition` constructors. The
successful left run supplies the sibling depth, so this requires
no added fuel premise. There are 19 open obligations.

### Checkpoint 193, left operand slot preservation

`Anchored.pairLeft` splits the source walk once for both orders.
A right-first interval preserves the incoming slot. A later sibling
check preserves the saved left write. The shared binary result frame
covers the final value check. There are 19 open obligations.

### Checkpoint 192, actual sibling checks

`UsesPair.body` exposes the pair check already used for sibling
retention. `Anchored.bodyRun` uses the shared `ValueRun` to recover
the body for either exit. `Anchored.pairSibling` now gets the right
operand's inner check from that run and the left position, without a
full expected-value check. There are 19 open obligations.

### Checkpoint 191, order of paired operand checks

`PairOrder.leftRuns` and `PairOrder.rightRun` rule out conflicting
orders using the checker's context probes. For a right-first pair,
the right check fixes the state and the exact hint for the left,
including the bit-vector literal case. There are 19 open obligations.

### Checkpoint 190, first then-block visits

`Anchored.ifThen` covers a name initializer or tail under the first
guard of a flattened conditional. The parent supplies the committed
boundary and the occurrence budget, while `NameVisit` supplies the
lexical scope and slot. `VisitGap.noDirect` now rules out that missing
child for either checker exit. There are 19 open obligations.

### Checkpoint 189, first then-block in flattened conditionals

`IfSeed.laterIndex` rules out seeding row zero. Consequently
`IfSeed.beforeGuard` no longer needs the first block to be disjoint.
`afterThenSlot` follows the pending check through the remaining rows,
the optional final check and the closing writes. It shares the last
two steps with the guard proof. There are 19 open obligations.

### Checkpoint 188, nested value blocks

`NameVisit.blockKeep` carries the saved address through scope exit.
`Anchored.blockChild` and `VisitGap.noDirect` now cover initializers
and tails in value blocks under either parent exit. The child keeps
its extended lexical context. There are 19 open obligations.

### Checkpoint 187, slot survival through value statements

`NameVisit.keep` splits the occurrence budget at the visited name.
For an initializer the annotation preserves the incoming slot, then
pattern binding and the remaining statements preserve the saved write.
For a tail every binding precedes the write. Neither case requires an
expected block type. There are 19 open obligations.

### Checkpoint 186, checked positions inside named blocks

`NameVisit.checked` follows successful bindings to the exact initializer
or tail check. `NameVisit.sameCaller` permits changes to the bound names
while retaining the caller. `NameVisit.cost` accounts for a nested
occurrence in the statement suffix. There are 19 open obligations.

### Checkpoint 185, terminal alternative coverage

`Anchored.terminalElse` uses the shared chain cost to pay for the
expression the checker visits. `DirectParent.fallback` covers a direct
alternative and `DirectParent.ifElseTail` covers the tail of a stripped
empty block. Both now contradict a missing visit in `typeHistory`.
There are 19 open obligations.

### Checkpoint 184, early and late alternative writes

`ElsePosition.keep` protects a nested write across the guard and
then-block for an early alternative. For a late alternative, those
checks instead preserve the incoming slot until the alternative runs.
Both orders include the final `Closing` check. There are 19 open
obligations.

### Checkpoint 183, terminal conditional suffix

`IfPrefix.finish` follows the single loop iteration through the guard
and then-block. When the hint changed, the remaining work is exactly
`Closing` with no nested spans. Otherwise the checker first evaluates
the alternative under the expectation inferred from the block.
There are 19 open obligations.

### Checkpoint 182, first row and final alternative at loop entry

The expression-local `IfSeed.resume` and `IfChain.resume` now retain
an empty first then-block slot. In a single-row chain, the final
alternative is pending exactly when the hint equals the original
expectation. Both facts reuse `IfSeed.laterIndex`, the checker proof
that the first block cannot win the seed search. There are 19 open
obligations.

### Checkpoint 181, terminal alternative input

`IfPrefix.terminal` excludes an early then-block when the conditional
has just one guard. `ElsePosition.guardInput` identifies the state
at that guard. It is the early alternative’s output when that
alternative supplied the sibling type, and the initial state otherwise.
The alternative’s recording still needs to survive the suffix.
There are 19 open obligations.

### Checkpoint 180, first conditional guard coverage

`Anchored.ifGuard` connects the prefix, guard and suffix at both
parent exits. `VisitGap.noDirect` excludes `VisitPath.ifGuard`,
including nested guard writes when inference ran another branch
first. The conditional branch bodies and flattened prefixes still
need coverage for `typeHistory`. There are 19 open obligations.

### Checkpoint 179, guard slot through the conditional suffix

`afterGuardSlot` starts at the selected guard’s output and follows
the shared `Conditions.loop` through both checked and reused blocks.
The final alternative may already have supplied the seed. The shared
`closeSafe` handles the writes to nested conditional spans.
There are 19 open obligations.

### Checkpoint 178, conditional seed preservation

`IfChain.away` uses #440’s `Chain.cost` to exclude all flattened
rows, nested type writes and the final alternative from a protected
slot. `IfSeed.beforeGuard` applies that separation to the block or
expression checked before the guard. There are 19 open obligations.

### Checkpoint 177, conditional guard input

`IfChain.shared` converts the visit cursor to #440’s `Chain`.
`IfChain.resume` uses `Chain.unique` to align the flattened rows,
nested spans and stripped alternative with the actual checker run.
`IfSeed.resume` recovers the continuation at the guard input even
when a later block or the final alternative ran first. The remaining
`typeHistory` proof needs slot preservation through this continuation.
There are 19 open obligations.

### Checkpoint 176, sequence comprehension leaves

At a binder-free `seqOf` leaf the occurrence walk counts the value
before the optional filter. `Anchored.seqFilter` preserves the filter
write across the value check. `Anchored.seqValue` recovers the input
after the filter, including when it is absent. Both proofs follow
the checker through scope exit and retain the enclosing caller.
There are 19 open obligations.

### Checkpoint 175, recording through match arms

`Anchored.arm` applies #440’s `ValueArms.separate` to the actual
arm order. The prefix and suffix preserve the nested write through
pattern scopes and the exhaustiveness check. `ArmContext.sameCaller`
retains the enclosing caller through ordered and flat bindings.
`VisitGap.noDirect` excludes these arm visits. There are 19 open
obligations.

### Checkpoint 174, match arm schedule alignment

`armOrder.unique` fixes the checker order for one input state and
expectation. `Prefix.remaining` and `RowAt.suffix` recover the
remaining checks after the chosen arm, including its scope exit and
the final exhaustiveness check. The proof works for a later source
arm selected first for inference. There are 19 open obligations.

### Checkpoint 173, match scrutinee recording

`Anchored.scrutinee` uses the shared `MatchSlot` cost, separation and
value lemmas from #440. `During.viaValueRun` carries a nested snapshot
through either checker exit via `ValueRun.finish`. `VisitGap.noDirect`
now excludes scrutinees independently of the order in which the checker
visits the arms. There are 19 open obligations.

### Checkpoint 172, map visit coverage

`Anchored.mapElement` derives the selected run from the map body
for either parent exit. `VisitGap.noDirect` excludes both direct
entries and the deeper context of the #493 value guard. The latter
uses caller agreement in `DirectParent.guarded`. The guard adds no
checker visit. There are 19 open obligations.

### Checkpoint 171, key and value recording through map rows

`RowPosition.run` recovers the exact key or value check from `Rows`,
including the inferred expectations after each preceding row.
`RowPosition.keep` carries the selected write through the rest of
the row and the map. `RowPosition.cost` counts the two visits per
row separately. There are 19 open obligations.

### Checkpoint 170, set and sequence visit coverage

`VisitGap.noDirect` excludes the sequence and set cases of
`VisitPath.argument`, including `Slot.member` when translation
jumps to a set entry. `Anchored.memberElement` recovers the
intermediate container from the checker order before applying the
set element proof. There are 19 open obligations.

### Checkpoint 169, sequence and set elements

`Anchored.elements` uses the shared collection walk to take a
descendant through either parent exit. The sequence and set cases
recover the actual schedule from the checker body. The position
excludes an empty list and `VisitPath.argument` supplies the
successful child check. There are 19 open obligations.

### Checkpoint 168, collection seed preservation

`ListPosition.keep` compares the recorded position with the successful
schedule. The seed's descendants survive the entire loop because a
fresh check cannot use the cached index. For a later element, the
seed must be at a different index, so its check preserves the input
slot and recording flag. Conflicting seed choices contradict the
same search result. There are 19 open obligations.

### Checkpoint 167, collection loop preservation

`StepPosition.keep` aligns the selected visit with the committed
loop. Earlier checks preserve the input and recording flag, and
later checks preserve the saved address. `Steps.preserve` requires
disjointness only for fresh indices. The cached seed has no second
checker call. There are 19 open obligations.

### Checkpoint 166, collection occurrence isolation

`ListPosition.index` recovers a valid index for both the ordinary
loop and its inference seed. `ListPosition.isolate` uses #440's
`Operand.focusItem` with a permutation of indices. The remaining
occurrences must be disjoint even if another element has the same
syntax. This is the occurrence part of the set and sequence proof.
The checker schedule still needs to carry the slot through each
other element. There are 19 open obligations.

### Checkpoint 165, membership containers and integration

`Anchored.memberContainer` derives a full check at the domain's
actual input. It reuses the shared `Operand.intrinsicInterval` for
a preceding bit-vector probe and preserves descendants through a
later probe in the reverse order. `VisitGap.noDirect` now eliminates
both `VisitPath.probe` and `VisitPath.container` from the sketch's
remaining cases. No translation of the container is assumed. There
are 19 open obligations.

### Checkpoint 164, membership probes

`Anchored.memberProbe` handles every `MemberOrder`. For full probes
the shared `Operand.Pair.walks` separates the two occurrences. The
container check preserves the probe's descendants when it runs last,
and carries the initial state and recording flag when it runs first.
The bit-vector branch instead uses `Anchored.bitProbe`. There are
19 open obligations.

### Checkpoint 163, membership checker order

`MemberOrder.stages` ties the path's two inputs to the final state
of the checker body. The bit-vector case stops at the inner probe.
For an integer literal set with a full probe, the successful expected
value check rules out a bit-vector type. The contextual and
container-first cases retain opposite orders. The proof keeps the
path's depth indices, which the shared replay result existentially
hides. There are 19 open obligations.

### Checkpoint 162, statement initializer interiors

In `BodyExpr.Ordinary`, the four helpers `genericReference`,
`structOperands`, `callOperands` and `methodOperands` now accept
`Good k e.k`. They walk `Check.exprBodyAt (n+1) e w` up to the
initializer's own stamp. In `Want.Pending`, pass `below _ depth`,
`BodyQuant.wantPassive _`, `BodyQuant.wantValues _` and the child
disjointness proof. The full expression induction still supplies
`Good k e` and projects it with `src.ofExpr`. This leaves the 19
expression obligations unchanged.

### Checkpoint 161, membership bounds

`MemberOrder.rangeInput` recovers the initial state as well as
the successful container check. This lets `Anchored.memberBound`
compose the membership and endpoint proofs even when translation
skips the range node. `VisitGap.noDirect` now excludes this route.
There are 19 open obligations.

### Checkpoint 160, direct parent exclusions

`DirectParent` groups sufficient evidence for a complete child check
three levels below its parent. `VisitGap.noDirect` discharges this
alternative in the sketch. It covers projections, both unary cases,
stored field receivers, index receivers and keys, range endpoints and
tuple items. It does not assert that every visit has such a parent.
There are 19 open obligations, including `typeHistory` for the rest.

### Checkpoint 159, fields, indexes, endpoints and tuple items

The nested slot proofs for these operands now work at either checker
exit. The full-parent theorems are specializations. The shared
`Anchored.descend` proof lives with `Enclosed` so that child checks
can use it without importing the visit induction. Index keys still
require the base run and domain, upper endpoints require the lower
run, and tuple elements use the checker order. There are 19 open
obligations.

### Checkpoint 158, first missing value visit

`VisitSites.ofGaps` inducts on the distance to the checker depth
limit. At the first missing value visit, each strictly larger parent
depth has a successful check and one fixed caller boundary. Statement
roots supply those facts directly. Skipped prefixes are excluded from
the induction hypothesis.

The sketch now eliminates a single-operand parent before the
`typeHistory` admission. The audited specializations rule out
`component`, `negated` and `minus` with the nonliteral guard. This
proves those transitions for both exits. The stronger intermediate
claim for the remaining parents still needs proof. There are 19 open
obligations.

### Checkpoint 157, inner operand visits

`Anchored.inner` preserves the enclosing statement when a bit-vector
membership probe or an ordinary or typed sibling stops after recording.
The three applications reuse the existing `During` proofs. They take
the inner run as evidence and do not claim an expected-type check
succeeded for the operand. There are 19 open obligations.

### Checkpoint 156, single operands through either exit

`BodyExprCoverage` uses the shared `Operand.Single.visit` from #440.
A tuple projection, Boolean negation or nonliteral minus checks its
operand in full even when the parent stops at its inner write.
`Anchored.descend` keeps the successful run and one caller boundary
for all descendants, then returns the existing `Enclosed` proof for
the child. The wrapper lemma in `BodyExprNested` is now public so
the shared operand module can be used downstream without a cycle.
There are 19 open obligations.

### Checkpoint 155, typed prefix recording

`Ordinary.typedRecordings` uses the ordinary frame to exclude a
fallback type at an omitted formula-shaped method. The effective
type slot is empty by `VisitSites.typed`, so neither a bit-vector
read nor a recorded coercion is possible. This discharges
`typedPrefixRecording` with the same site coverage premise as
the other flattened expressions. There are 19 open obligations.

### Checkpoint 154, typed slot preservation

`ArithPrefix.typed` follows the first pair and each subsequent
accumulator check. `During.typed` rules out a fresh first pair when
the left branch is already a prefix of the same operator.
`VisitSites.typed` uses the actual ancestor check to recover
`PrefixVacancy` at the skipped span. There are 20 open obligations.

### Checkpoint 153, parent of a skipped typed prefix

`VisitPath.typedParent` follows skipped left links to an actual
check of the same operator. A typed fold preserves the initial
expectation and checker input on those links. An arithmetic or
Boolean link cannot be a typed prefix, since the operator sets
are disjoint. There are 20 open obligations.

### Checkpoint 152, both ordinary fallback exclusions

[BodyExprDispatch](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyExprDispatch.lean)
proves `Ordinary.intrinsic` by induction on checker fuel, with every
expression constructor covered. It uses the shared binder and lifted
action proofs from `BodyRecordingIntrinsic`. The same induction supplies
the ordinary type and coercion observations for generated methods
whose return syntax resembles a formula.

`Ordinary.absentFallback` derives `SkippedWrites` and `BooleanFallback`
from selection and final state agreement. `Ordinary.flatRecordings`
combines these with the existing `VisitSites` premise. This discharges
`flatArithmeticRecording` and `booleanMeet` in the induction sketch.
There are 20 open obligations, including `typeHistory` for that site
coverage and `typedPrefixRecording` for the separate typed fold.

### Checkpoint 151, binary recording

`binaryOperands` follows the checker's flattened Boolean and arithmetic
chains. `Below.typedChain` handles the first pair and each subsequent
operand in a typed fold. For membership in a literal set, the separate
integer expectation after the inner stamp leaves the protected slots
untouched. There are 22 open obligations.

### Checkpoint 150, paired operands

`Below.pair` covers both evaluation orders. When the left operand
supplies the type, `Below.right` follows the inner expression stamp
and the sibling check. `Below.defaultBinary` also covers the path
where a collection hint reaches both operands directly. The operator
result uses the checked values without visiting another operand.
There are 22 open obligations.

### Checkpoint 149, method operands

`methodOperands` checks the receiver, then follows direct dispatch,
builtin argument checking and the pure impl fallback. The static
`reachable` case checks its starting expression directly, with a set
hint for the empty set. The singleton argument supplies its support.
There are 22 open obligations.

### Checkpoint 148, builtin impl lookup

`Below.pureMethod` uses signature support for the synthesized impl
head and for registration on a miss. It runs each candidate at its
declaring unit. `Below.stamp` covers an empty impl with one unit of
fuel, where no declaration is possible. `Below.selfCall` checks the
arguments and records a resolution only after the receiver matches.
There are 22 open obligations.

### Checkpoint 147, match arm recording

`matchOperands` handles guarded matches and the checker's embedding
of plain arms with absent guards. The context probe can change which
arm runs first. Its returned index is in range, and filtering the
remaining indices preserves that bound. The scoped pattern, optional
guard and body therefore use the source arm at each iteration.
Exhaustiveness only sees unguarded patterns. There are 22 open
obligations.

### Checkpoint 146, named and generic calls

`callOperands` follows the actual call dispatcher. A generic struct
method can instantiate a type and register methods before checking
arguments. A constructor fallback can resolve an alias. The action
probes in `enabled` and `steps_to` use the smaller fuel for their
receiver and arguments. The target of `steps_to` is checked against
the probed state type. There are 22 open obligations.

### Checkpoint 145, struct and named constructor operands

`structOperands` uses the checker's field loop in each branch.
Shorthand goes directly to path lookup. Explicit fields and a
struct update's base call the expression checker. The constructor
branch rejects a spread and records its resolved name. There are
22 open obligations.

### Checkpoint 144, path resolution

`pathReference` covers locals, constants, atoms and constructors.
The proof tracks name recording directly. A constant type miss and
a qualified constructor alias may visit a declaration unit, so both
use `Below.type` at that unit with reduced fuel. There are 22 open
obligations.

### Checkpoint 143, set and sequence operands

`sameTypeOperands` follows the initial search for an element that
can be checked without context. The checker can visit that element
early, reuse its result and change the expectation for later visits.
`setOperands` and `sequenceOperands` use this proof for nonempty
literals and the checker's own hint branches for empty ones.
There are 22 open obligations.

### Checkpoint 142, tuple and map operands

`tupleOperands` uses the source side of the checker's zip even
when the tuple hint has the wrong arity. `mapOperands` follows the
key and value checks in order with their separate expected types.
These statements concern recording during successful checks. They
make no claim about map evaluation. There are 22 open obligations.

#### Coordination with induct-quant

Use one induction, `BodyExpr.Ordinary.intrinsicOfStep` in
[BodyExprRecording](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyExprRecording.lean).
The expression lane will assemble the syntax dispatch and supply the
literal cases, including tuple, sequence, set and map. The quantifier
lane can supply the `quant`, `setOf`, `seqOf` and `mapOf` cases from
`Below pol k.key n`, `Passive pol`, `ValueRules pol k.key` and
`Good k e`, concluding `Walks pol k (Check.exprBodyAt (n+1) e w)`.
`Below.expression` and `Below.type` give all smaller calls in the
current or declaration mode. Keep these cases in the quantifier
lane's module so the final dispatch can import both sets of cases.
The shared `intrinsicBranches` at induct-quant 445aafe2 already
supplies the fairness branch requested in checkpoint 138.

### Checkpoint 141, projections and operands

Fields and components follow the recorded base check. Only the
derived-field path needs a name update. Indexing takes the map key
or sequence index type from that base. Unary checking allows the
early fixed-width negation result. Ranges check both endpoints as
integers. These five cases use the smaller body hypothesis directly.
There are 22 open obligations.

### Checkpoint 140, intrinsic recursion and generic references

`intrinsicOfStep` makes smaller body checks available at any mode.
`Below.type` uses that decrease to frame range bounds and revisit
aliases at their declaration units. `genericReference` applies the
result to the constructor path, including type instantiation and
name recording. This case needs no additional premise for an
executable body. There are 22 open obligations.

### Checkpoint 139, ordinary recording from recursive checks

`BodyExprRecording` joins the temporal and fairness traversal to
`RecordingFrame.Rules.ofChecks`. The same `Intrinsic` hypothesis covers
integer endpoints, constant initializers, block expressions, formula
operands and type annotations. Its fuel bound accounts for both
outer expression checks. `FairBranches` is the full-depth action
entry used by a lifted fairness closure.

`fallbackWrites` proves `SkippedWrites` and `BooleanFallback` together
from those two inputs under selection. Both inputs still need proofs.
The sketch retains all 22 named obligations until the inputs are
discharged.

### Checkpoint 138, temporal calls and syntax

`temporalFormula` follows the checker fuel through operators,
closures, quantified bodies and installed formulas. `temporalCall`
handles the nested `eventually` operand of probability properties,
history predicates, branching and linear operators, and both
fairness primitives. The frame follows only successful runs.
There are 22 open obligations.

For the shared recording traversal, the temporal and fairness
arguments of `Rules.ofChecks` now follow from `FormulaCalls`. The
remaining action call needed by a fairness closure is
`Check.stepBranchAt checkDepth` in the model unit. A public corollary
of the private `actions` induction in `BodyRecordingActions` would
supply it by applying `Walks.stepBranchAt` to the step and block
results at `checkDepth - 1`. This would reuse the same `BlockCalls` and
pattern checks as `Blocks.ofCalls`.

### Checkpoint 137, fairness entries and formulas

`fairnessEntries` follows lists, quantified tails, paths and calls by
induction on checker fuel. The argument loop carries the support of
the action and optional changes view independently. Registered
formulas get support from the installed row at their home unit.
`fairFormula` consumes one more level of fuel. Both depend on the
expression, type and step-branch runs in `FormulaCalls`. There are
22 open obligations.

### Checkpoint 136, closures and quantified names in formulas

`formulaFunction` and `formulaAction` preserve the frame through
capture lookup, supported parameter types and entry into the new
body. The expression and step checks remain the recursive inputs.
`formulaNames` uses the shared binder traversal at the domain check's
actual depth, three below the entry. There are 22 open obligations.

### Checkpoint 135, recording through model lowering

`Ordinary.modelLowering` now proves the interval for
`Check.lowerModel false` with four recursive inputs. These cover
integer range bounds, temporal expressions, fairness formulas and
fairness entries. The predicate checks use the actual settings
collector at both arities. Inline properties stay in the model unit.
A path to a formula uses the installed callable row and follows the
body tail in its declaring unit. The proof also covers assumptions,
action settings, view, symmetry, deadlock, terminal, refinements
and the final expectation.

There are 22 open obligations. The first two targeted by this work
are `flatArithmeticRecording` and `booleanMeet`. Once the supported
expression and formula checks give the model, block and setup
intervals of `RecordingFrame.Rules.ofBodies`, `ordinaryFrames` gives
both table projections. The type projection suffices for both cases
via `skippedWritesOfFrame` and `booleanFallbackOfTypeFrame`.

### Checkpoint 134, refinement settings

`Ordinary.refinementStep` follows the spec lookup and its behavior
in the declaring unit, records the map when recording is enabled,
and checks the spec’s fairness list there. It then follows the map
lookup in the caller’s unit. Its remaining inputs are range evaluation
and the fairness checks on supported expressions. There are 22 open
obligations.

### Checkpoint 133, path-only action settings

`Ordinary.pathCallable` isolates the non-generic path in model
callable lookup. `modelActions` applies it to the checker’s hidden,
inputs and environment lists. Each successful lookup must have
passed the path test, so the interval requires neither range
evaluation nor a method-registration hypothesis. There are 22
open obligations.

### Checkpoint 132, generic method registration

`Ordinary.ensureMethods` follows the actual mono cache, origin,
impl list, argument pairing and substitution checks. Only the
matching impl reaches `stampMethods`. `registerInstance` discharges
the recursive matcher by induction on its checker depth and applies
the result to `ensureMono` at full depth.

`modelCallable` now derives the method interval from the supported
type traversal. Its only recursive input is range evaluation, the
same input as for declaration types. The model suffix, block
intervals and final connection to the expression cases remain.
There are 22 open obligations.

### Checkpoint 131, impl type patterns

`Ordinary.matchMethodType` frames one level of the checker’s
`matchPatAt`. A type variable reads or extends the substitution.
For a structured match, each recursive check uses support from the
corresponding type argument. Generic struct names are qualified in
the impl unit. The fallback lowers the pattern under the bindings
already accumulated there. There are 22 open obligations.

### Checkpoint 130, specialized method signatures

`Ordinary.monoHeader` checks parameters and return type and registers
only a function or an action. Even a return with formula syntax gives
no new executable formula body at this step. `stampMethods` enters the
impl declaration with its substitution and self type, checks each
method and appends its pending job. The later body check remains a
separate visit. Both proofs use signature support alone.

The merge of whole-bodies `014925b7` also makes the expression proofs
select the type role where the checker induction now covers both
type and resolution sites. There are 22 open obligations.

### Checkpoint 129, callable paths in model settings

`Ordinary.nameRecord` frames the two name resolution tables and the
clash flag. `Ordinary.modelCallable` handles plain paths and uses the
type arguments of the actual generic path for instantiation. Model
lookup starts at full checker depth. The private generic traversal
now includes that depth, since its type arguments and their range
endpoints already use smaller depths.

This still needs the supported range checks used in setup and the
`ensureMono` interval for generic methods. The remaining model
settings after behavior selection and the block intervals are still
open. There are 22 named obligations.

### Checkpoint 128, behavior settings and stateless models

`Ordinary.stateless` covers the settings and refinement restrictions,
existing State structs and allocation of an empty State. The latter
also covers a State name whose definition is not a struct.
`Ordinary.behaviorActions` obtains support for init and next from the
two successful settings lookups. `behaviorStep` now uses both proofs
directly and needs only the supported callable interval. The generic
callable path can still instantiate types and register methods.
There are 22 open obligations.

### Checkpoint 127, model settings and spec selection

`Ordinary.modelValues` proves that collecting model settings preserves
the checker state and gives supported expressions. With contract
feasibility disabled, the contracts branch fails before calling its
resolver. `foundSpec` and `specValues` recover the selected spec's
declaring unit and support for the settings read there. `selectSpec`
passes that evidence to the actual continuation, including the case
with no spec.

`behaviorStep` separates spec, local model and stateless behavior.
It still takes the behavior and stateless intervals as inputs. The
rest of model lowering remains to be framed. There are 22 open
obligations.

### Checkpoint 126, callable registration

`Ordinary.callableInterval` derives the recording interval for a
successful `Check.declareCallables` run. It uses the supported type
traversal and the actual headers at registration. The preparation
and header proofs now consume the same unit runs as the earlier
owner lookup proof. Preparation preserves the environment read by
`fnItems`. Each completed unit preserves the header list needed by
later units, even while extending the callable table.

`Ordinary.setupActive` no longer takes a registration interval as an
input. The remaining recursive checks in setup are range endpoints
and scheduled assignment bodies. The shared frame also needs block
checks and model lowering. There are 22 open obligations.

### Checkpoint 125, trait and impl preparation

`Ordinary.prepareHeaders` follows the per-unit preparation loop.
Trait methods accumulate declared return types locally. Built-in and
generic impls extend the corresponding signature tables. The generic
case keeps prior entries under the same name and leaves other keys
unchanged. Neither insertion requires support for method bodies.

The next step connects this loop and the header checks to the actual
registration run. There are 22 open obligations.

### Checkpoint 124, shared assignment traversal

After merging induct-quant `94f342fa`, the expression proof uses
`RecordingFrame.definedConstants` for both passes. The expression
registry supplies `AssignmentSources.ofRegistry` for the actual
assignment rows and `Entries.ofRegistry` for registration. The local
`valueVisits` and file projection proofs are removed. The expression
audit retains `Ordinary.declarationVisits`, which now checks the
shared traversal with the expression lane's constant type proof.
The quantifier audit also checks the shared proofs directly.

There are 22 open obligations.

### Checkpoint 123, callable header checks

`Ordinary.headerChecks` follows the registration loop over supported
headers, including trait return shapes and duplicate-key rejection.
The owner, parameters and return use the supported type traversal.
Registering a formula adds the body at the current unit to the lookup
invariant. Function and action rows require only the signature.

Connecting the header loop to the enclosing unit loop still requires
the preceding trait and impl pass and transport of the header list
across units. There are 22 open obligations.

### Checkpoint 122, constant type and value visits

`Ordinary.declarationVisits` splits the successful constant pass at
its actual intermediate state. `Ordinary.constType` handles cache hits
and checks uncached annotations in the declaration unit. For a value
visit, the remaining checks preserve the constant table, so the row
can be traced to its assignment in the final state. This recovers the
source unit of imported givens as well as local assignments.

`Ordinary.setupActive` derives the final constant interval from these
visits. Its remaining inputs for checks are callable registration,
range endpoint bodies and supported assignment bodies checked against
the row type. There are 22 open obligations.

### Checkpoint 121, preliminary constant declarations

`Ordinary.preliminaryConsts` establishes support for the declared
type of every installed constant row. It follows successful imports,
dependency calculation, sorting and insertion. `Ordinary.setupActive`
now supplies both preliminary declaration walks.

The shared table invariant at `a5348cb6` defers values to scheduled
assignment checks. The expression registry retains its prior coverage
of inline values, model assignments and imported givens at the source
item. `Registry.EntryInputs.assignment` projects this fact for use at
the scheduled visit. The skipped occurrence lies in an impl, so the
one-occurrence argument gives each assignment item a disjoint span.
The ordinary frame still takes the same three registry inputs.

Intrinsic range checks, callable registration and constant definitions
remain as inputs. There are 22 open obligations.

### Checkpoint 120, preliminary type declarations

`Ordinary.preliminaryTypes` proves the declaration walk for every
passive policy. Generic structs and types retain their file unit.
A local alias records its current unit, while an abstract type bound
through a use clause records the importing unit. The import search
preserves the checker state and returns a supported binding even
when the matching given ends the search early.

`Ordinary.setupActive` now supplies this walk directly. Preliminary
constant declarations, intrinsic checks of range bounds, callable
registration and constant definitions still need proofs in setup.
There are 22 open obligations.

### Checkpoint 119, recording through the type pass

`Ordinary.pairValues` supplies the shared value rules for the ordinary
pair. A bare intrinsic stamp preserves the coercion table and the
protected type lookup. For expected checks the shared location rule
excludes an ordinary write to the protected address.

`Ordinary.definitionBodies` takes this through the type pass. Its
remaining expression input is the intrinsic body at depth `d` with
`d + 3 < checkDepth`, after opening the bound, value and stamp calls.
`Ordinary.setupActive` obtains the initial sources from the signature
and resolution proofs. It threads them and the interval through the
committed registration prefix, callables, derived fields, specs and
constant definitions. The two preliminary declaration walks, intrinsic
body, callable registration and constant definitions remain inputs.
There are 22 open obligations.

### Checkpoint 118, generic type instances

`Ordinary.instanceTypes` follows cache hits, fresh struct and variant
instances, and generic aliases. The field loop now works at any depth.
The same loop handles ordinary declarations and named constructor
payloads. The instance proof uses `Walks.inDeclaration` to re-enter the
source unit. The alias and endpoint proofs also use the shared scope
lemmas, including `Walks.withBody` for endpoint checks.

`Ordinary.generic` checks written arguments in the caller's unit.
`Ordinary.genericDefinitions` uses the decreasing checker depth to
connect those calls to `typeWalk`, including further instantiations
inside the declaration. Only supported Int-hinted range expressions
remain as recursive input for this pass. There are 22 open obligations.

### Checkpoint 117, range endpoints

`Ordinary.endpoint` uses the actual endpoint run recovered by
`BodyLayout.endpointWrite`. After the value check, the checker restores
the surrounding body and interns the bound. Both a fresh entry and
reuse of an existing key preserve the recording pair.

`Ordinary.supportedDefinitions` composes the declaration and type walks
with this interval. The remaining inputs are value checks at Int hints
and generic instantiations below the enclosing depth. There are 22
open obligations.

### Checkpoint 116, supported type expressions

`Ordinary.typeStep` covers every constructor of `Check.tyAt`. The path
branch threads the committed interval through `Lexical.Keeps`, so the
checker’s shared continuations are proved once. It uses the supported
type arguments for each nested check. The allocation for a fresh
`Result` updates the type tables and preserves the recording pair.

`Ordinary.typeWalk` inducts on checker depth across units. It discharges
the recursive type and alias calls, leaving smaller-depth interval
proofs for range endpoints and generic instantiation. The sketch still
has 22 open obligations.

### Checkpoint 115, named type intervals

`Ordinary.declaration` switches to the declaration unit with ordinary
recording, clears the caller context and restores it after a successful
check. `Ordinary.typeNamed` walks the bounded alias loop. A hit reads the
cache, and a miss either follows another bare name or checks the
supported target in declaration scope. The stack and cache updates
preserve the protected observations.

`Ordinary.definitions` applies the walk to checkpoint 114. This leaves
only supported type-expression checks at `checkDepth` and
`checkDepth - 2` inside the type-definition interval. There are 22
open obligations.

### Checkpoint 114, the type-definition pass

`Ordinary.defineTypes` walks the unit and item loops under the shared
recording policy. Each struct field, named payload and positional
payload gets type support from the file entry at its declaring unit.
The alias branch uses a named lookup. The walk still requires the
individual type and named lookup intervals and the active input
invariant at the end of the declaration prefix. There are 22 open
obligations.

### Checkpoint 113, setup intervals

`Ordinary.registrationStart` proves the interval through type and
constant declarations and the givens check. `Ordinary.setup` cuts the
actual declaration run at registration, carries the shared header
evidence and proves the derived-field and spec intervals without
an additional source invariant. The proofs use `Lexical.Keeps` on the
pair of ordinary observations.

The remaining setup checks are type definitions, callable declarations
and constant definitions. Each receives its actual input and output.
Lowering and marked blocks still need intervals. There are 22 open
obligations.

### Checkpoint 112, owner lookup across registration and visits

`Ordinary.jobInterval` reduces a committed job to its marked block.
It recovers the actual earlier receiver lookup from the two registration
loops. A later signature hit rules out a formula-only declaration.
The table history then reaches the direct visit at the declaring unit,
so `ownerReplay` proves the second lookup leaves the state unchanged.
A queued job carries its owner directly.

The proof uses the existing unique-key premise for the direct lookup.
It does not postulate a lookup or cache law. Setup, lowering and block
intervals remain. There are 22 open obligations after ICR 12.

### Checkpoint 111, derived fields and specs

`Ordinary.derived` and `Ordinary.specs` prove the two corresponding
`RecordingFrame.Rules` intervals for every passive policy. The first
reads signatures and installs the derived fields while restoring the
unit. The second uses the actual file entry for each new spec, so
later lowering can still use its source at the declaring unit.
Both preserve the full `Active` invariant and compose the committed
intervals. There are 21 open obligations.

### Checkpoint 110, replay of a named owner

`Ordinary.ownerReplay` proves that a later successful lookup leaves
its input state unchanged when an earlier lookup of the same name
succeeded in the same unit and `Pass.Tables` relates the intervening
states. For an alias, `Pass.aliasRun` supplies the precise cache entry
and `Tables.cache` carries it forward. This proves state preservation
only. The earlier lookup still has to be located in the committed
history. There are 21 open obligations.

### Checkpoint 109, named owners and shared dispatch

`Ordinary.named` reduces the shared owner rule to a missing alias
entry at the qualified key in the input state. It proves state
equality for a nominal declaration, a cached alias and a successful
scalar fallback. It makes no assumption about cache hits under a
different unit or substitution.

`Ordinary.passive` and `Ordinary.shared` use the shared dispatch and
queue rules with the paired expression policy. This route needs the
shared `Active` invariant through setup, model lowering and blocks,
plus the owner rule above. The visit-specific proof at checkpoint
108 can instead use the actual registry and run without requiring
`Active` on arbitrary input states. Its key read now uses
`Pass.keyRun`.

There are 21 open obligations. Neither route yet supplies all the
local intervals for `SkippedWrites`.

### Checkpoint 108, completed jobs

`Ordinary.visit` follows the successful job through unit and
substitution changes, key resolution and callable dispatch. A missing
signature returns with both observations intact. A signature leads to
the real owner check and the marked block returned by `blockAt`.
Parameter binding, restoring the checker environment and clearing the
recording mode preserve the observations. The owner and block runs
still need local interval proofs. There are 21 open obligations.

### Checkpoint 107, ordinary observations over both drains

`Ordinary.scheduled` instantiates `ordinarySchedule` with
`Registry.Indexed`. The registry proof supplies the initial invariant
and carries it through committed visits and model lowering.
`Ordinary.pop` proves that removing the next job preserves both
observations and the remaining queue's provenance.

Three local interval proofs remain for this route. Declarations
receive the registration cut. The inner model run receives the
unit-zero settings, imports and registry after the first drain. Each
completed job receives its actual input registry and block support.
The schedule composes those intervals across both drains. There are
21 open obligations.

### Checkpoint 106, registration and committed blocks

`Ordinary.overlapSources` applies the shared `ordinarySources` rule
to a selected `FormulaOverlap`. The three registry facts provide the
actual registration cut and support for every committed block in its
installed mode. The callable table at each block start separately
supports the bodies of registered formulas.

`Ordinary.policy` now uses the shared `ordinaryPolicy`. The paired
type and coercion proof uses `specializedStamp` and
`specializedExpected` even when a keyed write has the same coordinates
as the protected slot. This replaces the local expected-value proof.

There are 21 open obligations. The source inputs fit the shared frame.
`SkippedWrites` still needs preservation through the checker intervals
from resolution to the end of the second drain.

### Checkpoint 105, formula paths

`Ordinary.fairnessPath` follows the successful `fairnessInAt`
path branch through qualification and `noteRes`. The name recording
preserves both ordinary observations. The child sees the registry
after that recording and the unit supplied by the formula lookup.

`Ordinary.temporalPath` handles a successful `temporalAt` path.
A predicate signature returns a result without executing the function.
A temporal or fairness registration enters the corresponding tail at
one less fuel. Both path proofs take the recursive interval for that
tail as an induction hypothesis. There are 21 open obligations.

### Checkpoint 104, recording support during model lowering

`Ordinary.modelInputs` supplies the resolved model settings, imports,
impl signatures and executable formula support at the actual input
to `lowerModel`. The settings and imports follow from source stability.
The registries come from the end of the first drain, which can
include work queued by direct checks.

`Ordinary.formulaTail` uses a successful formula lookup to recover
support for the tail in its source unit. `Ordinary.formula` gives
that support and the actual registry to the recursive check.
`Ordinary.inUnit` preserves the two observations through the unit
switch and return, retaining the result state of the inner call.
It still requires an interval for that call. There are 21 open
obligations.

### Checkpoint 103, registry inputs at committed blocks

`Registry.visitIndex` recovers the registry at each visit's input.
For a queued job the pop precedes the visit. The late drain starts
with the registry after model lowering. `Registry.blockIndex` follows
the actual key, owner and parameter checks to the block start.

For induct-quant, `Ordinary.blockInputs` takes the three existing
`OrdinaryFrame` premises, the ordinary address and the committed
visit. It supplies the pilot's `RecordingFrame.SignatureSupport` for
both generic and builtin impls and `RecordingFrame.RegisteredBodySupport`
for the callable table at block entry. It also supplies `Good` for the
executed body in that state's recording mode. This use of the pilot
does not require support for every method body in the file.

The remaining traversal must preserve the observation through
declarations, the visits themselves and model lowering. No new
assumption was added to the expression induction. There are 21 open
obligations.

### Checkpoint 102, shared recording intervals

Merged the induct-quant pilot at `d01552ed`. Its generic
`RecordingFrame.Policy`, `complete`, `Direct.keeps` and `frame`
fit the expression proofs. The pilot's `ordinaryPolicy` requires
distinct coordinates. An instance can use the same unit and span
as an ordinary slot, so `Ordinary.policy` accepts either a keyed
stamp or distinct coordinates. It observes the ordinary type and
coercion together. A whole subcall must preserve this pair at its
actual input state.

`Ordinary.finish` consumes entry support and a committed interval
for the intrinsic body. `Ordinary.direct` uses the shared recursion
for receivers, tuples and ranges. The audited `keyedLiteralFrame`
applies the policy to an Int literal checked against Nat, observing
the very same address in the ordinary tables.

The pilot still needs to cover the checker schedule from `w.source`
through `p.drained`. The inputs to `OrdinaryFrame` are unchanged.
There are 21 open obligations, including `flatArithmeticRecording`
and `booleanMeet`.

### Checkpoint 101, recording mode at the intrinsic stamp

`intrinsicMode` proves that every successful `exprBodyAt` restores
the caller's unit, owner, instance flag and synthetic flag. The
lexical induction now tracks the three recording fields together.
For an alias loop it follows the checker directly, including the
temporary reset and restoration in `inDeclaration`. The existing
pass effect supplies the unit. The `Keeps` predicate and the public
lexical projections retain their previous statements.

A traversal can therefore supply address support at body entry and
transport it to the actual state used by the stamp. The body may
still write other slots while running. There are 21 open obligations.

### Checkpoint 100, intrinsic stamps and sibling joins

For an inner-only check, use `ordinaryInner` with the actual body
and inner runs. The stamp preserves the recording mode and both
ordinary observations under the same address support used for
`Trace.ordinarySuffix`. It never writes a destination. A change to
the ordinary type table requires ordinary mode and an insertion at
the checked expression's own address.

`ordinarySibling` applies this to a successful `pairRhsAt`. It
recovers the actual intrinsic run, including its depth and sibling
expectation. The join may coerce both values but leaves the state
unchanged by `joinedState`. This covers the suffix without requiring
a separate `expectedV` call. For the shared traversal, the body
interval and support at its exit still need to come from descent.
There are 21 open obligations.

### Checkpoint 99, value suffixes at the same address

For the shared `RecordingFrame.Preserves.value` case, the expression
side now supplies `Trace.ordinarySuffix` in `BodyExprCases`. Use a
policy whose value condition requires `Good ⟨a,Mode.ofState u⟩ e` at
the state `u` after the intrinsic body, with `a.owner = none`. The
result covers both ordinary observations. This condition also works
when the local span equals the protected span in keyed mode.

`Trace.keyedOrdinary` proves both ordinary tables unchanged across
the intrinsic stamp and expected check, including synthetic copies
and in-place literal narrowing. Ordinary mode uses `Trace.otherSite`
after excluding a hole and projecting span separation. The proof
begins at the end of the intrinsic body. A traversal must still cover
that body's calls and supply the actual recording mode.

The controls start with an ordinary Int and Nat destination, then
narrow a keyed literal at the same address. A second control starts
with an ordinary Bool and records a keyed Int and Nat destination.
Both inspect all four slots in instance and synthetic modes. There
are 21 open obligations.

### Checkpoint 98, committed block recording modes

`Registry.blockMode` follows the real job key lookup and owner check
to recover the unit at block entry. For a generated job it also
recovers the installed instance key. `DirectWritesApart.committed`
therefore supplies body support in the actual starting mode for
**every** committed block at a protected ordinary address. It uses
source disjointness for a direct job. For a queued job the owner
prevents an ordinary write, even if the source span is identical.

The support proof concerns entry to the block. A change of mode
inside a declaration still needs support at the new unit and owner.
The committed interval remains open, with 21 named obligations.

### Checkpoint 97, direct header signatures

`Registry.SignatureSupport.source` projects parameter and result
support from the source inventory for free functions, derived
methods and impl methods. For `header`, membership in the direct
header list also supplies the body through `RegisteredBodySupport`.
The omitted impl case still only gets its signature.

`SignatureSupport.fnItems` uses the checker's actual header read
and `Pass.Env`. It applies before the callable table is complete.
`SignatureSupport.direct` recovers support on each scheduled direct
job by transporting the declared slots to the final environment.
Neither result assumes declaration names alone identify the body.

For induct-quant, the impl predicate `Registry.Signatures` has the
shape of `RecordingFrame.SignatureSupport` at a single impl.
`Registry.RegisteredBodySupport.table` supplies the callable table
input to `RecordingFrame.registeredBodies` via the registry invariant.
The ordinary type observation is `ordinaryType s u sp`, with the
state argument last in `RecordingFrame.ordinarySlot u sp s`.
The per-call preservation and construction of a committed interval
are still needed for the full schedule. There are 21 open obligations.

### Checkpoint 96, resolved settings and imported givens

`Registry.SignatureSupport.resolved` supplies `Good k st.model` and
support for the `used` field of every source unit. Model resolution
only inspects the ordered projection of model items. Projecting the
entry file to those items preserves resolution exactly, so the
existing inheritance proof applies. The unit links send each set of
givens back to the importing unit, where `EntryInputs` covers the
original use item.

The shared traversal can use this projection at resolution alongside
`SignatureSupport.registries` during instantiation. It requires no
body support for an unlisted method. The count remains 21.

### Checkpoint 95, applying the shared traversal

For induct-quant, the consumer is
[`BodyExpr.OrdinaryFrame`](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyExprCases.lean).
It is a proposition parameterized by the observation and final checker
state. The generic traversal can remain independent of this file.
The expression lane will specialize it to the following endpoints.

* Use `p : BodyHistory.Phases w` for the actual committed run.
  Set `k := Slots.quiet ⟨unit,none,sp,none,none⟩` and take the three
  inputs from checkpoint 94.
* Preserve `read p.drained unit sp = read w.source unit sp`.
  `ordinaryType` reads `tyAt` and `ordinaryWant` reads `wantAt`.
  No claim about an unrelated span or an instance table is needed.

`Registry.FormulaOverlap.absent` supplies all three inputs from
selection and the overlapping source's history. It proves initial
absence from resolution and handles the read-only recursion check
and final effects replacement. The type instance then discharges
`SkippedWrites` via `skippedWritesOfFrame`. It also suffices for
`BooleanFallback` via `booleanFallbackOfTypeFrame` using coercion
coverage. If the coercion instance lands first, `booleanFallbackOfFrame`
uses it directly.

These implications are proved. The frame itself is still needed.
The sketch retains both named obligations, 21 in all.

### Checkpoint 94, committed interval inputs for induct-quant

The expression side of the shared traversal lives in
[BodyExprRegistry](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyExprRegistry.lean)
under `BodyExpr.Registry`. Use `k : BodyHistory.Slots.Focus` at
the ordinary address (unit, no owner, span, no expected value,
no reserved key). For `w : BodyHistory.History g m st`, the three
inputs to the traversal are as follows.

| Input | Where to use it |
| --- | --- |
| `SignatureSupport k st` | Declaration files via `EntryInputs`. The `registries`, `pending` and `generated` projections supply impl signatures, pending methods and jobs from either drain. |
| `RegisteredBodySupport k st` | A body from a listed header in its declaration unit. Use `table` with `Formulas st calls` to get `Good k calls`, including partial tables during registration. |
| `DirectWritesApart k w` | For a committed visit, use visit membership, a successful `blockAt` and a non-generated job. The `body` projection gives block support at the home unit. |

The first two inputs depend only on the final source. The third
uses `w.visits`. For any phases of that history, the three proofs
follow from `FormulaOverlap` with span injectivity and declaration
uniqueness from selection. The existing `calls` and `registries`
theorems retain their signatures. The traversal must keep keyed
writes separate and preserve the ordinary slot across declarations,
direct calls, the first drain, model lowering and the late drain.
Requiring `Slots.Files` for omitted impl bodies would recreate the
checkpoint 90 obstruction. No change to `Keeps`, `BodyExprCoercion`
or the frozen judgments is needed. There are still 21 obligations.

### Checkpoint 93, the ordinary Boolean coercion lookup

`Descent.logic` uses only the final `wantAtRec` lookup for a
skipped branch. The local `FlatBoolean` goal keeps the successful
checker spine. It no longer asks for preservation at every operand.
The original `Spine.vacant` result remains independently audited.

`booleanOfWrites` now applies the parent result in both the cases
theorem and the induction sketch. `PrefixVacancy.noMeet` uses the
checker’s coercion coverage to rule out a keyed coercion. An ordinary
coercion would need an ordinary type entry, which forces a queued
instance and `Registry.FormulaOverlap`. Only absence of the ordinary
`wantAt` entry in this last case remains under `booleanMeet`. This
is weaker than requiring absence of the ordinary type itself.

The queued method control checks two skipped prefixes for both
`and` and `or` at each of `T`, `Temporal` and `Fairness` alongside the
registered property. Both prefixes have all four slots empty in
each check, with a keyed Bool at the enclosing expression. These
six checks leave the general proof open. There are 21 obligations.

### Checkpoint 92, finding the checked Boolean parent

`VisitPath.booleanParent` follows skipped left children up to an
actual check of the same operator with the same input and context.
The induction also handles arithmetic. A typed prefix cannot have
one of these operators, and an atomic operand has an actual visit.

`VisitSites.boolean` applies `During.boolean` at that parent. It
recovers the empty entry slot, final keyed vacancy and the ordinary
fallback split, including for inner checks. Only the queued case
with `Registry.FormulaOverlap` can still need an ordinary lookup
argument. The count remains 21 pending the link to `booleanMeet`.

### Checkpoint 91, preserving a skipped Boolean prefix

`ArithPrefix` records only the same-operator left path. The new
`ArithPrefix.boolean` uses it with the Boolean checker spine. Each
checked operand is disjoint from the skipped span. A same-operator
prefix cannot be an atomic operand for either `and` or `or`.

`During.boolean` retains the empty active type slot through a full
or inner parent check. It shares the final right-operand and wrapper
proof with arithmetic. The link to an actual enclosing visit and the
final coercion lookup remain open under `booleanMeet`. There are
21 named obligations.

### Checkpoint 90, why plain fallback remains open

The remaining `flatArithmeticRecording` goal in `BodyExprCases.lean`
is to prove that the final ordinary `tyAt` entry is absent for the
skipped prefix of a queued method satisfying `Registry.FormulaOverlap`.
The active instance slot is already empty. A missing keyed entry makes
`Cx.tyAtRec` fall back to the ordinary table.

**Reproducer.** The gated `ReceiverFixture` in `WholeBodyExprTest.lean`
uses `Seq<Temporal>` with `Temporal` a type parameter. The method
`total` returns `(1 + 2) + 3` at that parameter. Instantiation resolves
it to an Int function. The model also selects a separate registered
property `watch` returning `Temporal`, whose body refers to
`State::test`. The control checks the two callable variants, selection,
the scan, direct header membership and the prefix recordings. It also
runs the `Fairness` and ordinary `T` parameter cases. The observed
prefix at 600–605 has neither a type nor a coercion in either table.

**Proof obstruction.** `BodySlotFrame.lean` requires `Good` for every
method body with formula return syntax through the file and impl
tables. At an ordinary address in the declaring unit, this requires
the entire body to be disjoint from its own skipped span.
`Registry.prefixExcludesFiles` derives a contradiction directly from
the left operand of the outer addition. `Registry.prefixExcludesStart`
therefore rules out the conclusion of `Slots.startAt` on this shape.
The stronger starting invariant fails before the declaration pass.
This is a limitation of that proof route. The control checks the
recording outcome. It makes no claim about translation success.

**What would close it.** A preservation lemma for ordinary addresses
must separate the signatures read through files and impl registries
from the bodies read through formula callables. Checkpoints 88–89
derive both inputs. The missing proof must thread them through
the declaration, job and model checks that preserve `Address.stored`,
including any instantiation during those checks. Then the existing
zero ordinary visit count and direct-body disjointness apply. Weakening
only `startAt` cannot work because its result contains `Files`.
No shared judgment, checker rule, selection premise or limit changed.

The three-checkpoint budget ends with 21 named obligations.
The next target is `booleanMeet`.

### Checkpoint 89, separating the impl signatures

`Registry.entryInputs` derives the usual file support for non-impl
items. For an impl it derives support for the type arguments, method
parameters and returns. These are the inputs used to instantiate the
impl. The proof splits the single occurrence first at the containing
item, then at the containing method, then between signature and body.
It charges the skipped span to the body even when the return type is
spelled `Temporal` or `Fairness`.

`FormulaOverlap.registries` supplies these facts at both registry
lookups. The body of a registered formula is covered by the preceding
checkpoint. Combining these facts into ordinary slot preservation
remains open. There are 21 named obligations.

### Checkpoint 88, tracing a registered formula to its direct header

`Registry.Formulas` records membership in the direct header list at
the unit stored in each formula callable. The header loop now follows
`itemsRun` and the unit in effect at insertion. The mutual induction
checks that a new instance installs only a function or action signature,
so it cannot introduce a formula. This covers overwrites as well as
fresh keys.

`FormulaOverlap.beforeModel` establishes the shared callable-table
support predicate immediately before model lowering, after the first
queue drain. `FormulaOverlap.calls` gives the same result at any indexed
state. The lookup cannot read the omitted source method. The separate
file and impl table predicates still ask for its body. The arithmetic
fallback remains one of 21 open obligations.

### Checkpoint 87, separating every direct header

`Registry.FormulaOverlap.headers` proves that each body listed by the
direct header pass is disjoint from the skipped span. This includes
formula headers that have no ordinary block visit. If a second body
consumed the span, file injectivity would put its header in the very
impl that the checker classified for stamping. The header loop would
then have to return both Boolean results for the same `monoImpl` call.

The remaining step is to relate formula evaluation to these headers
while preserving the plain table. The shared file support predicate
also checks the omitted source body. Header disjointness alone does
not establish that stronger predicate. There are 21 named obligations.

### Checkpoint 86, eliminating regular queued overlaps

`Registry.registered` derives the index from the empty recording
start and the actual declaration pass. The checker’s header environment
agrees with the final one by the subsequent declaration, ordinary and
queue effects. `Registry.formulaOnly` therefore takes only selection
and the overlap. It excludes the regular direct-header case.

`VisitSite.arithmetic` now supplies `Registry.FormulaOverlap` to the
skipped-write proof. Any remaining candidate is a queued source method
with formula return syntax missing from the direct headers. Its span
has zero ordinary body weight and is disjoint from direct block visits.
The two-addition prefix control exercises the narrower case.

The missing step for `flatArithmeticRecording` is to exclude plain
writes from formula evaluation at that span. A check against **all**
formula-shaped source items would include the omitted method itself.
It must account for which formulas the checker actually registered.
There are 21 named obligations.

### Checkpoint 85, checking the two impl registries

`Registry.Install.callables` follows the two file loops inside
`declareCallables`. The built-in branch uses the successful
`builtinHead` test to establish `monoImpl`. The generic branch uses
the checker’s actual `monoImpl` result. Both results replay at the
same unit using the preserved names, generic structs and source units.
An insertion at an existing generic key retains all earlier origins.
Checking the signatures can then enqueue methods using that index.

The proof still needs the empty initial index and the environment
agreement supplied by the surrounding declaration and body passes.
There are 21 named obligations.

### Checkpoint 84, deriving both queue logs from registration

`Registry.step` proves preservation by induction on the mutual checker
depth. Only `stampImplAt` needs the source impl classification. Both
callers supply it from the registry. `Registry.schedule` follows
ordinary header visits, the first drain, model lowering and the second
drain. A job enqueued during model lowering receives the same source
guarantee as one enqueued by an ordinary check.

`Registry.formulaOnly` now needs the registry invariant only at the
end of declarations. Deriving it there and ruling out plain writes
by registered formulas remain open. The sketch still has 21 named
obligations, including `flatArithmeticRecording`.

### Checkpoint 83, retaining the declaring impl through method dispatch

`Registry.Indexed` records which source impl supplied each pending
method and that `monoImpl` accepts it at its declaring unit in the final
state. Given this index and preservation by the recursive calls,
`Registry.ensure` and `Registry.builtin` follow the actual registry
lookups. `Registry.stamp` ties each appended job to a method of that
impl. `Registry.Log.drain` saves the source before popping the job.

`Registry.formulaOnly` rules out the regular direct header branch of
`QueuedOverlap` **given** that log for the two drains. The remaining
work is to derive the log from registration and the intervening checker
runs, then exclude an ordinary write from a formula check. The latter
needs to distinguish registered formulas from omitted impl methods
whose return syntax looks like a formula. `flatArithmeticRecording`
remains one of 21 named obligations.

### Checkpoint 82, matching a queued method to a direct header

`queuedSource` obtains an impl containing the queued method from the
schedule. If the method is also listed directly, `directImpl` shows
that the checker ran `monoImpl` on this very impl and returned false.
The proof uses the header loop's actual classification and the unique
body span to identify the source item. It needs no unique-name premise.
`DirectSource.concrete` rules out type parameters, type arguments and
trait arguments in that case.

The regular branch of `QueuedOverlap` now carries this classification.
The selected-model control checks that the direct headers omit all
three methods, including a neighbour with the ordinary parameter name
`T`. It still checks the keyed outer sum and both tables at the skipped
prefix. Connecting the queue to the registering impl and handling
formula lookup remain open under `flatArithmeticRecording`. There
are 21 named obligations.

### Checkpoint 81, formula return syntax in the queue

The checker can queue a function whose return syntax looks like a
formula. In a selected model, a method on `Seq<Temporal>` uses
`Temporal` as its type parameter. The checker resolves that parameter
to Int before checking the reserved spelling. The same holds for
`Fairness`. Both controls check the keyed result of a three-operand
sum and the absence of all four records at the skipped prefix.

`formulaWeight` counts the queued occurrence in addition to the
ordinary weight of the file. Span injectivity forces that weight to
zero. `formulaDirectApart` then excludes the span from each direct
job that actually enters a block in the unit. `QueuedOverlap` now
carries this fact on the formula branch. The regular branch requires
an actual direct header.

This does not yet prove that the ordinary table is empty there.
The shared slot proof treats every formula-shaped body as potentially
available to model lowering. It requires disjointness even for an
impl omitted from the direct headers. The remaining proof must
distinguish the bodies actually registered as formulas. The count
remains 21, including `flatArithmeticRecording`.

### Checkpoint 80, coercion coverage from a completed model check

`Coercion.checked` proves that every recorded conversion has a source
type in the corresponding table. Resolution starts with empty tables.
The proof follows declarations, ordinary callable checks and their
pending instances, model lowering, the second drain and recursion
marking. The final effects update preserves all four tables.

`VisitSite.arithmetic` obtains this fact from the model check on the
parent path and the final state of the committed visit. The four-operand
control now concludes that the first skipped prefix has no effective
conversion without assuming coverage. `SkippedWrites` and the sketch
ask only for ordinary fallback absence at overlapping queued sources.
That part of `flatArithmeticRecording` remains among 21 obligations.

### Checkpoint 79, coverage through recursive checks

`Coercion.step` carries `CoercionsTyped` through all 45 mutually
recursive checker functions at every depth. An expression reaches its
body two levels down. The separate membership probe requests Int,
which can neither narrow a literal to Nat nor create a conversion.
Flattened conditionals insert a joined type at each nested span.
Both ordinary insertion and keyed insertion that retains an existing
entry preserve the source of every conversion.

The audited `declarationTrace` now derives coverage through an entire
scoped expression without a premise about the body. The outer checker
passes and the overlapping queued-source fallback are still needed for
`flatArithmeticRecording`. The sketch retains 21 named obligations.

### Checkpoint 78, coverage across scopes and declarations

`Lexical.Keeps` generalizes the expression lane's traversal of the
checker to a predicate on states. The lexical proof still uses the
same observation of the caller's scope and owner. The coercion proof
uses membership in the four recording tables. A state saved by an
earlier read must itself carry that observation before it can be
restored.

`Coercion.checkedExpr` and `Coercion.checkedInner` pass coverage
through the two wrappers given coverage through their checked body.
The audited `declarationTrace` applies the former under a fresh scope
inside `inDeclaration`. Coverage through the full recursive checker
and the pass schedule remains open. The count stays at 21.

### Checkpoint 77, coercions in expression traces

`CoercionsTyped` requires a source type for each destination in the
corresponding ordinary or owner-specific table. `Trace.coercions`
carries that invariant from the result of `exprBodyAt` through the
intrinsic write and `expectedV`. Even a conflicting keyed write leaves
a type present. It need not equal the new value's intrinsic type.
`CoercionsTyped.literalProbe` handles both exits of the separate
literal-set membership probe, including the bit-vector exit that
skips `expectedV`.

The four-operand proof now derives coercion absence from type absence
given this invariant. A second control checks a real Int sum meeting
Nat in all three recording modes and verifies the source and destination
in the same table. The sketch has 21 named obligations. In particular,
`flatArithmeticRecording` still needs the checker-wide invariant and
the fallback argument for overlapping queued sources.

### Checkpoint 76, queued methods omitted from direct headers

`omittedFallback` handles a source function whose return type is
outside the checker's formula class and which does not occur in
the direct headers. Its body accounts for the one allowed occurrence.
Removing that function strictly decreases the occurrence count, so
direct checks spend zero at the chosen span. The ordinary address
starts empty, and the complete visit history preserves it. The proof
uses a label outside the queue to track that address. It makes no
assumption about the names chosen for actual instances.

`QueuedOverlap` records the remaining possibilities with a witness
from the checker history. The queued source has formula return syntax
or also appears among the direct headers. The proof does not assume
that the checker rules out either possibility. The four-operand
control now covers a queued visit when neither applies.

The 21 named obligations still include `flatArithmeticRecording`.
It needs ordinary fallback exclusion in those remaining cases and
a type for any recorded coercion.

### Checkpoint 75, ordinary fallback for synthetic declarations

A law copy can record under its owner even though it runs in the
direct pass. `syntheticFallback` follows the ordinary address through
the same history as the keyed write. The unique occurrence bounds
other direct visits. The copy itself writes under its owner, so the
ordinary entry remains empty. `SavedAddress` now carries that result.

The audited four-operand proof `doubleAddPrefix` requires only that
the visit is direct. This includes synthetic copies. The fallback
part of `flatArithmeticRecording` now applies only to queued instances.
The coercion part remains open. There are 21 named obligations.

### Checkpoint 74, arithmetic prefix vacancy

For a flattened chain such as `((x + y) + z) + t`, the checker visits
the four operands and the outer addition. `VisitPath.arithmeticParent`
traces either skipped prefix back to the enclosing visit with the same
checker input. `ArithPrefix.preserve` uses the occurrence budget to show
that none of the operands can fill the prefix's active type slot.

`VisitSite.input` recovers the initial vacancy and occurrence budget
from a committed lift. Without them the lift could accept any saved
state, even one with recording disabled, contradicting commitment.
`VisitSites.arithmetic` carries the vacancy through the enclosing run
and later visits. This rules out an instance type in every mode and
an ordinary type in ordinary mode.

`flatArithmeticRecording` still needs ordinary fallback absence for
keyed checks and evidence that a coercion requires a recorded type.
The sketch retains 21 named obligations. The gate audits the two-prefix
example from a boundary and checks both skipped spans and the enclosing
width in ordinary, instance and synthetic runs.

### Checkpoint 73, nested lexical contexts

Review of checkpoints 68–72 found that the old coverage goal required
a statement boundary with exactly the child's lexical context. That
fails for a receiver predicate whose only expression is the block
`{ let y = 1; y in 1..=2 }`. The outer predicate has no statements.
The tail is reached with an extra binding for `y`.

`CallerBoundary` keeps the original statement context and uses
`BodyStmt.caller` to compare it with the child. This allows differences
in locals and temporary depth while preserving the checker state, unit,
owner and receiver. Both `Enclosed` and `InnerSite` use that relation.
`Nested.letTail` follows scope entry, the actual binding and scope exit,
using the shared `Slots.afterHead` proof for the statement.

The audited `nestedLetRange` control starts from a reached predicate,
proves that binding the name changes the context, and recovers the
range's recorded set type under the new binding without assuming
`VisitSites`. The concrete graph also passes selection and scanning,
and its translated block evaluates to true. The sketch has 21 named
holes, including general `typeHistory` coverage. Review accepted the corrected
use of that coverage for `rangeRecording`.

### Checkpoint 72, descendant writes at inner exits

`VisitSite.lift` threads a descendant through either parent exit.
The bit-vector membership probe, the right operand of a left-first
pair and the right operand after a typed accumulator now carry that
descendant. Their direct slot proofs specialize the same argument
to the inner write itself. The gate puts range membership on the
right of an equality, derives its checker order from `pairRhsAt` and
recovers the container's final set type without assuming `VisitSites`.
General coverage remains open. See the checkpoint 73 correction.

### Checkpoint 71, range container width

`VisitSites.ranges` derives `rangeRecording` from shared visit coverage.
Checkpoint 73 corrects its scope requirement.
The checker always runs a range container first with no hint.
`During.rangeContainer` carries its slot past the element and through
either exit of the membership check. `VisitSite.rangeRead` uses the
committed address and the checker result to prove the final read is
exactly `some (.set .int)`. Consequently `bvAt` returns `none`.
The proof never requires a scanner visit to the container.

The remaining `typeHistory` obligation has a stronger local induction
goal. For nested value visits without a full enclosing check it must
now lift any surviving descendant of the inner check to a committed
boundary. Previously it needed only the exit slot for the visit itself.
`VisitSites.history` recovers that result. This coverage still needs a
general proof. The gate exercises the range lookup at a statement
boundary without assuming general coverage. No shared judgment changes.

### Checkpoint 70, inner writes on the right of a pair

`Nested.sibling` follows the actual left-first context probes, the
left check and the right inner write through `pairCheckedV` and
`binaryValuesAt`. It covers comparisons, scalar operations, single
arithmetic operations and inferred typed pairs. `Nested.typedSibling`
also follows a right operand after an accumulator prefix. Induction
on that prefix proves both agreement on its result and preservation
of the still-empty right address.

Together with checkpoint 69 this proves direct `RetainedSlot` for the
inner-write cases when the enclosing expression has an `Enclosed`
path. The gate instantiates the result at `VisitPath.typedSibling`.
Coverage of arbitrary parents (including the intermediate prefixes
with visit index `false`) is still needed for `typeHistory`. The count
remains 22. The frozen statement and checker judgments are unchanged.

### Checkpoint 69, direct retention after an inner write

`snapshotInner` takes the state immediately after `exprInnerAt`.
It uses the child occurrence budget to show the owner slot was empty
before the recording step. `InnerSite.retained` then gives the direct
`RetainedSlot` alternative of `ExitSlot` when the enclosing check
transports this snapshot to its statement boundary. `TypeHistory.ofSlots`
uses this alternative without requiring `expectedV`.

`Nested.bitProbe` proves the transport for bit-vector membership in
an untyped literal set. It follows the check of the set, the enclosing
write and the parent's expected-type check. The gate applies the result
to `VisitPath.probe` alongside the control that rules out a full check
of the element with its Int hint. The parent must have an `Enclosed`
path. Deriving coverage for every path remains part of `typeHistory`.
There are still 22 open obligations.

### Checkpoint 68, following the saved address

`savedAddress` uses the selected declaration and its occurrence cost to
transport the saved address through `BodyHistory.Slots.through`. On an
ordinary write, `Slots.absent` excludes an owner entry that would take
priority over the ordinary table. On a keyed write the saved state
provides conflict freedom and `innerSlot` proves presence, so the read
cannot fall back to the ordinary table. `SavedAddress.inner` returns
`RetainedSlot` directly for a saved inner write. `SavedAddress.full`
recovers the original committed proof given the completed check.

The expression path now transports the saved state and recording flag.
It still needs to capture the inner write and follow subsequent checks
inside its parent. All 22 named obligations remain open.

### Checkpoint 67 blocker for typeHistory

**22 obligations remain open.** `Enclosed.exit` proves the final type
slot survives for a completed child check connected to a statement
boundary. `Boundary.committed` covers predicate tails, unannotated
predicate lets, action guards, pattern guards and ordinary returns
after a reached prefix. `RootSite.boundary` includes all four graph
roots. The descent composes through field reads, tuple components and
items, non-folded unary operations, both index operands and range
endpoints. The gate exercises a component nested under Boolean negation.

`TypeHistory.ofSlots` still needs `ExitSlot` for deeper visits without
an `Enclosed` proof. Two pieces are missing.

1. **Checks that stop at the inner write.** In the membership control
   `2i8 in {-1, 2}`, `MemberOrder.bits` probes the element with
   `some .int`, sees a bit vector and checks the set at that width.
   [The gate](../../formal/Pipeline/scripts/WholeBodyExprTest.lean)
   proves that a successful bit-vector inner check at this hint rules
   out a successful full check at the same input, hint and depth plus
   one. So `Enclosed.checked` cannot hold there. Similarly,
   [pairRhsAt](../../formal/Surface/Surface/Check/Expr.lean#L2043)
   calls `pairCheckedV` directly after the inner write. `joinedState`
   handles that join, but the proof still needs the write to survive
   the enclosing checks and the rest of the recording run.
2. **Coverage of enclosing checks.** A general induction over
   `VisitPath` still needs the child replay and disjoint sibling
   arguments for conditionals, scoped blocks and sequences, calls,
   record and collection entries, matches, pairs, membership and the
   flattened operators. It must track intermediate prefixes separately
   from actual value visits.

The next proof needs the direct `RetainedSlot` alternative of `ExitSlot`.
[Recorded.checked and Committed.typed](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodySlotSave.lean)
both require evidence of a full check ending at the saved state.
For an inner write, use `innerSlot` and carry the saved address through
the enclosing run and `BodyHistory.Slots.through`, including the absence
of a shadowing owner entry for a plain write. This is a gap in the
expression proof. The control does not refute `typeHistory` or require
a change to the frozen judgment. Work on `rangeRecording`, `booleanMeet`,
`flatArithmeticRecording` and `typedPrefixRecording` remains deferred.

Checkpoint 66 proves how a completed child check keeps its write across
a parent expression. `Nested.here` takes the actual post-`expectedV`
slot. `Nested.unary`, `component` and `field` transport it through the
parent write. `indexed`, `indexKey`, `endpoint` and `item` also account
for the checks before and after the chosen child. In each case the
source walk leaves no second occurrence at the same type address.
`committedGuard` and `committedReturn` now accept the nested witness
and carry its slot all the way to the final recording. The sketch still
has 22 obligations, including `typeHistory` for general nested visits.

Checkpoint 65 isolates nested checks in `typeHistory`.
`RootSite.covered` classifies all four graph positions.
`VisitPath.depth` also covers reached predicate tails, action returns,
guards and pattern guards. It proves every remaining value visit has
checker depth at most `checkDepth - 4`. A flattened intermediate can
keep its parent's depth, but its visit has index `false`.
`TypeHistory.ofSlots` now asks for retention only below that boundary.

At checkpoint 65, 22 named obligations remained open in `WholeBodyExprSketch`.
The first target was `typeHistory` for nested visits, including checks
that end at the inner write. The related `rangeRecording` needed the
container's final width lookup even though only the bounds are visited.
The other recording obligations are `booleanMeet`, `flatArithmeticRecording`,
`typedPrefixRecording`, `effectiveMeet` and `pathRecorded`.
The declaration and dispatch cases are `ctorPayload`, `constReplay`,
`fieldOwner`, `derivedField`, `callableIdentity`, `methodDispatch` and
`recordFields`. Scan projection and scoped expressions account for
`scanVisits`, `setBinder`, `mapBinder`, `sequenceBinder`, `quantifierBlock`,
`branchJoin`, `nestedBlock` and `patternFacts`.

Checkpoint 64 covers ordinary values returned by `init` and `next`.
`returnedValue` recovers the expression check from the state left by
a negative action probe. The probe can check a receiver. Its children
are disjoint from the tail slot. `committedReturn` identifies the
selected state type from the committed declaration at the entry key
and carries the value slot through block exit and later visits.
`ActionSlot.returned` covers a tail after a statement prefix, and
`ActionSlot.rootReturn` covers a direct return. The open `typeHistory`
case still includes nested expressions outside the covered suffixes.

Checkpoint 63 carries the guard slot into `TypeHistory.ofSlots`.
`ActionSlot.guard` covers a reached guard after a prefix, and
`ActionSlot.rootGuard` covers a guard in first position using the
graph entry. The suffix determines the actual Boolean check.
`ActionSlot.exit` identifies the committed unit and key using the
expression visit and transports the recorded type through `expectedV`.
Ordinary guards are now excluded from the open retention case.

Checkpoint 62 connects an ordinary `require` guard to the committed
action visit. `committedGuard` follows the selected statement path,
isolates the guard span from earlier and later statements, and saves
the post-check type at that occurrence. The shared slot proof carries
it through scope exit and subsequent visits. This covers a Boolean
guard checked after a statement prefix without changing the shared
statement slot judgment.

Checkpoint 61 extends the slot proof to let statements after a checked
prefix. `valueLetHistory` derives the annotation run and the value check
from the reached suffix. For an action let outside the `one_of` draw
case, `actionLetHistory` distinguishes a bound action from an ordinary
value. A negative probe supplies the exact input of the value check.

In both value cases, `RhsHistory` gives a statement slot and the
intrinsic type history before `expectedV`. Both the inner check and the
expected-value transition start from the states identified by the
checker run. The shared statement proof applies before the pattern
binds any names. Slot retention for nested operands remains open.
The sketch still has 22 named obligations.

Checkpoint 60 covers both direct predicate positions with
`RootSite.suffixSlot`. The successful model check identifies the graph
input with the statement replay input. Transporting the two committed
entry equations keeps the entire entry state. The actual root trace
then supplies the predicate tail or the first unannotated let RHS at
its post-check state. Action roots remain separate.

Checkpoint 59 derives the intrinsic type history from the slot retained
after a check. `ExitSlot.typeAt` follows `expectedV` for ordinary and
keyed writes. A separate coercion leaves the type slot unchanged. A
nonnegative literal can replace it with `Nat` only when
`narrowsToNat` holds for the intrinsic type. The proof recovers that
type from `innerSlot`. A sibling going directly to `pairCheckedV` can
use its inner slot without invoking `expectedV`.

`SuffixSlot.exit` uses the shared committed expression slot at the
post-check state and the same caller. `SuffixSlot.predicate` and
`SuffixSlot.guardLet` recover that occurrence from a reached predicate
tail or pattern guard, including after a statement prefix.
`TypeHistory.ofSlots` leaves slot retention open for visits outside
this coverage. There are 22 named obligations.

Checkpoint 58 derives `VisitPath.owner` alongside the exclusion of
model constants. The committed entry or reached statement frame
identifies the active callable. The lexical proofs preserve that key
through checker visits, including lets, reordered operands and match
arms. On the translator side, bindings and temporary scopes preserve
the caller key.

`VisitPath.innerRecording` and `VisitPath.bodyRecording` supply the
recording flag, unit and key at intrinsic type writes and terminal
resolution writes. This removes the active-key premise from both
`TypeAt` and `ResolutionAt`. The 22 named obligations still include
conflict and slot stability, fresh unlisted owners and identifying the
callee of a call.

Checkpoint 57 proves the checker unit agrees with the translator
unit at each selected visit. Direct roots use `requestedCaller` and
the committed entry. Statement roots use their reached frame. Checker
progress preserves the unit across prefixes, and `NameVisit.caller`
and `ArmContext.caller` cover changes to the translator scope.
The pattern induction now transports any property preserved by
binding a name and entering a deeper scope. Both the temporary-name
proof and caller identity use it.

`TypeAt` and `ResolutionAt` now take unit agreement from the visit.
There are 22 named obligations. For instance writes, linking the
checker's active callable to the translator key was still open.

Checkpoint 56 uses `VisitPath.facts` to carry the recording flags
alongside the constructor tables. The committed entry gives the
flags from the start of the recording pass. Checker progress carries
them through statement prefixes, nested scopes, probes and operand
visits, including the saved state before the first record initializer.
`VisitPath.innerRecording` gives the flag at the intrinsic type write
before `expectedV`, including siblings that go directly to a join.
`VisitFacts.body` gives it at terminal path and field resolutions.
Neither `TypeAt` nor `ResolutionAt` assumes the flag. The remaining
22 obligations include instance identity, later conflicting writes
and stability of fresh unlisted owner rows.

Checkpoint 55 derives owner row stability for any ID in the type-name
or constructor registry. The visit snapshot bounds each listed ID.
The job and its suffix preserve that row in the final model, and the
prefix to the expression preserves the same row locally. This works
even for both owners of the ambiguous `Make` control. The checker
still rejects the ambiguous bare name.

`GlobalCtors.retains` applies this result to constructor payloads,
record construction and stored field reads. Only unlisted owners
need the separate row premise, for example a generic instance
allocated during the visit. There are 22 named obligations.

Checkpoint 54 derives `VisitPath.facts` in
`BodyExprVisitTables.lean`. It follows the checker order through
collection elements, operand spines, branch probes, match prefixes,
record initializers and nested scopes. Both the allocation bound and
the unchanged constructor table reach the body exit. `ctorTerm` now
uses these facts for a global hit, and `BodyUse.recordTerm` uses them
to exclude a constructor at an ordinary record. The two remaining
premises no longer ask for these facts. Row stability for nominal
types is still open, including types allocated during specialization.
There are 22 named obligations.

Checkpoint 53 proves `recordStartProgress` from the successful checker
prefix. It relates the state at the record expression to the saved
state before the first initializer. Generic specialization can allocate
types on this path. The proof preserves previous rows and constructor
lookups without requiring equality of the two type tables. For the spread base,
`recordEndProgress` carries the same facts past the full initializer loop,
including any shorthand fields.

Checkpoint 52 carries the global constructor facts through a
`StmtPath`. It recovers the committed occurrence using the graph's
recording input and handles each action step or predicate binding.
`NameVisit.progress` also covers prior named lets and the type annotation
of the current right-hand side. The remaining work is to propagate
these facts through the expression child visits. There are 22 named
obligations.

Checkpoint 51 derives the global constructor facts at every direct
`RootSite`. The committed visit supplies both the allocation bound
and an interval from the shared declaration table. Lookup, owner and
parameter setup preserve the table. The returned action case also
accounts for the probe before its value check. `VisitFacts.body`
carries these facts to the end of the expression body.

Statement prefixes and nested visits still need this transport.
The result does not settle row stability for types allocated inside
a visit. There are 22 named obligations.

Checkpoint 50 shares `ctorSource` with nullary paths.
`CtorSource.bound` gets the index from the actual resolution. A
direct search supplies its own bound. For a global name the proof
uses the selected model's registry, the preserved row and
`GlobalCtor`. The latter records owner allocation at the body exit
and persistence of the singleton entry. The constructor list read
before the resolution write agrees with the list at exit.

The new control checks an unqualified global name and a qualified
name without an expected type. Both select slot one after a payload
constructor and need the extra path fuel step. There are 22 named
obligations, including the remaining `ctorPayload` table laws.

Checkpoint 49 derives constructor exclusion for an ordinary struct
row. `ctorSource` identifies either a variant search with an in-bounds
index or a singleton entry in the global constructor table. The latter
uses the checked model's registry from `VisitPath.checkedModel`.
`BraceCtor` retains the checker effects from resolution through the
field arguments and the resolution write. `BraceCtor.exclude` rules
out both sources at a final struct declaration.

`RowWork` retains declaration origin, post-body row stability and,
for ordinary literals, preservation of the global constructor table.
The control rejects an ambiguous bare name and checks the second
slot of a different variant via qualification and expected type.
There are 22 named obligations.

Checkpoint 48 derives the explicit initializer translations for
ordinary structs and spread overrides in the same induction step.
`recordInitializers` recovers the actual loop and `RowEnd` distinguishes
an immediate return from a base check. `Slot.initializer` retains the
prefix and suffix of the loop. A temporary binding is available only
for a computed base. Without a spread, `Covered` rules out every
missing field.

`RowWork` no longer asks for child translations. It retains declaration
origin, post-body row stability and exclusion of the named constructor
fallback for an ordinary struct row. The control evaluates a singleton
Nat tuple beside a byte literal with and without a spread. There are
22 named obligations, including variants and shorthand.

Checkpoint 47 generalizes the prefix replay to `recordStart` for
both ordinary literals and spreads. On a struct, it returns the
declaration and state before the loop, finishing after the last
initializer. On a named constructor, it stops before `resolveCtorAt`.
The constructor case retains that lookup and the final resolution write.

For an ordinary explicit struct, `ordinaryRun` recovers the checked
children in source order and proves `Covered`. The checker accumulates
names in reverse order. Its final missing-field check implies that the
translator can find an explicit input for every declaration. The control
checks reversed fields, rejection of an omitted field and the same
fields in a named constructor. Child translation and the constructor
case remain in `recordFields`. There are 22 named obligations.

Checkpoint 46 proves `FieldsBuilt.specialized` for a successful
`instTysAt` on a cache miss with a generic struct entry. The proof
recovers the declaration loop under the actual substitution and the
completed row at the reserved index. The control checks two distinct
substitutions in the same table and rejection of a duplicate field.

A cache hit still needs the origin of the earlier reservation. This
step also leaves the link from a completed row to the final table
open. There are 22 named obligations.

Checkpoint 45 retains the owner and the actual result of `defOf` at
the start of the initializer loop. `Initializers.progress` composes the
checker effects in source order. `Initializers.declaration` includes
the base check and uses `RetainsType` for the continuation after the
record body. This derives agreement with the final row even when
another type is allocated during the expression.

The control instantiates a generic struct twice in an equality
override, checks the table grows by one row, and evaluates the update
with an inherited integer. The remaining spread premises are the
origin of the declaration and stability from the body result to the
final state. There are 22 named obligations.

Checkpoint 44 derives the first matching field from declaration
construction. `FieldsBuilt.concrete` takes a successful `Check.fields`
run. `buildFields` also takes a depth parameter for the field loop in
generic instantiation. At each append, the duplicate-name check
preserves uniqueness. `FieldsBuilt.reads` derives both lookups when
the checker and translator use the same row.

The remaining premise for an explicit spread is that the final row
comes from a successful declaration loop and that `recordStart` sees
that same row. This does not yet establish the origin of every
generic instance. The control checks the second lookup and rejection
at the repeated name's span with both the ordinary checker and the
depth-indexed loop. There are 22 named obligations.

Checkpoint 43 removes the Nat recording premise from both forms of
spread. `bitLayoutNoNat` rules out the literal shortcut whenever the
field type mentions Nat. It follows singleton tuples through the
layout recursion. This leaves a checked argument visit, where
`LayoutRecording.argument` uses the inner write and the checker's
intrinsic and expected layouts. Both translation environments read
the same recording. `OverrideReads` now requires only agreement of the
declaration lookups.

The control combines a singleton tuple of Nat with an unsigned byte
literal and checks the recorded types and evaluated pair. There are
22 named obligations.

Checkpoint 42 derives computed spread overrides under the `base`
temporary. `VisitPath.baseSpace` excludes a collision with any live
source binding. `Frame.temporary` then preserves the receiver and all
visible locals. `VisitPath.heldField` and `NestedScopes.spread` keep
the same initializer check and argument budget in that deeper scope.
The bit-vector literal shortcut needs no recursive value visit.

Both forms of spread now require only `OverrideReads` for explicit
initializers. The control reads the Boolean from the receiver, where
it is false, while the computed base supplies true. The result must
combine the integer from the base with the receiver's false field.
The sketch retains 22 named obligations.

Checkpoint 41 recovers the explicit overrides on a variable spread.
`recordStart` now retains both the chosen declaration and the state
immediately before the initializer loop. `Initializers.cut` splits
the checker sequence around the supplied expression. The earlier
checks determine its starting state. The later checks preserve its
frame through the end of the loop. `BodyUse.initializers` uses that
position and the expected-type scan to obtain the argument translation
from the induction hypothesis.

The control overrides both fields in reverse declaration order and
checks the recordings at the loop boundaries and the resulting pair.
The 22 named obligations still include `recordFields`. For variable
spreads this needs the declaration lookup agreement and Nat recording.
Computed spreads need the deeper scope. Rows without a base, variants
and shorthand still need their own checker arguments.

Checkpoint 40 derives the spread base from the enclosing checker run.
`spreadRun` follows owner resolution, rules out the constructor
continuation and recovers the last check with the record type as its
expectation. That check and the entire record check have the same end
state. `recordPreserves` uses both restoration proofs to recover the
frame at the base, including any effects of the initializers.

`Slot.spread` also requires `recordStart` to reach the exact state
at which the base check starts. Agreement at the endpoint alone
would allow a different pre-existing recording at the base span.
A mixed update control checks the initializer recording is present
and the base recording still absent at the boundary.
`BodyUse.spreadTerm` applies the smaller induction at the argument
budget. A fully inherited record now requires no initializer evidence.
Controls evaluate both a computed base and a receiver variable, with
distinct values in both fields. The sketch has 22 named obligations.
`recordFields` retains variants, shorthand, declaration coverage and
the checks of explicit initializers.

Checkpoint 39 recovers the explicit initializer checks from the scan.
The loop visits supplied fields in source order. `ExplicitReads` keeps
the first declaration lookup, the conversion-depth check when needed,
the expected-type scan for each initializer and the spread visit.

`FieldValues.terms` consumes these facts in declaration order. It
derives the destination wrapper from a typed argument and, for a
destination mentioning `Nat`, the recorded layout. `RowValues.children`
applies this proof in both the original scope and the deeper scope for
a computed spread. The control supplies a Boolean and a natural number
in reverse order, checks the resulting pair, and requires the duplicate
field diagnostic on a second initializer for the Boolean.

Checkpoint 38 recovers the declaration and field budget for record
literals from the selected scan. `ScanTrace.recordRoom` uses the actual
field lookup. A successful constructor lookup outside `Option` requires
a variant declaration. For a struct, `BodyUse.recordTerm` pairs the
effective owner with the intrinsic checker write through `TypeHistory`
and uses the visible declaration to derive the entire tuple layout.
This works even when there is no field to project.

`RowWork` now asks for child translations only when the declaration
has fields or the expression has a spread. The empty, spread-free row
needs none. Controls check the recorded owner and the Boolean layout
at fuel two for an empty record, then the integer layout at fuel five
for a singleton, with exhaustion one unit below each boundary.

Checkpoint 37 handles a terminal else wrapped in a block with no
statements and no recorded expectation at the wrapper. `strippedElse`
identifies the only rewrite of a terminal expression. The checker
checks just the tail, in the enclosing scope. The translator still
spends one unit each for `trAt`, `tr` and `trBlock` before translating
the tail. `VisitPath.ifElseTail` carries that smaller budget and the
actual early or late checker state.

The control checks that the tail alone receives a type recording,
selects the wrapped Boolean at fuel five and checks exhaustion at
four. The remaining parts of `branchJoin` are destructuring, flattened
else-if rows and a recorded expectation at a stripped wrapper.

Checkpoint 36 derives the translation of a direct final else.
`IfChain.final` excludes a later row when the else is not another
conditional. In that case `ElsePosition` recovers either the early
check that seeded the first block or the check after leaving that
block. Both give the joined layout and restore the enclosing lexical
context. `Slot.fallback` then uses the same induction as a collection
argument, including the fixed-width literal shortcut.

The new control selects the direct else after an annotated then
block, and the checker rejects a reference to the then-local from
that else. The existing empty-sequence control exercises the early
seed.

Checkpoint 35 removes the first branch layout from `IfBranches`.
`valueChainRun` now proves equality of the first then block's layout
and the result layout at every layout depth. Later iterations can
check a block or reuse a seed. Neither changes index zero or the type
used for the sibling join. Filtering the completed array therefore
leaves the first result at the head. Its layout survives coercion to
the joined type and the final loop's widening of integers to `Int`.

The control joins a `Nat` local from the first block with an `Int`
literal, checks the separate recordings and the selected value at fuel
seven, and checks exhaustion at six.

Checkpoint 34 recovers the first then block's actual expectation and
check. The checker starts searching for a sibling only if the first
tail needs context. The first search probe sees that same tail and
state, so a chosen block has a strictly positive index. Reusing that
block cannot skip the first block. `IfFirst` retains the guard result
state and the expectation supplied by the selected sibling or caller.

`Descent.ifTerm` applies the named-let induction inside this block,
including an empty statement list. `ScanTrace.valueBlockReads` supplies
annotation replay at the block's own fuel. The new control evaluates
a conditional with two annotated, shadowing bindings at fuel nine and
checks exhaustion at eight.

Checkpoint 33 proves the guard translation for every value conditional.
[`valueChainRun`](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyExprIf.lean)
inverts the bounded loop, retaining the source order of the blocks,
the nested spans and the final expression. `IfPrefix` recovers the
actual state before the first guard. The checker can first check a
block at a selected index or the final else expression, unwrapping a
statement-free block for that probe. The context tests preserve the
state. Checking a sibling preserves the frame and can change recordings.

`Descent.ifGuard` applies the depth induction at that state and the
Boolean argument's fuel. `BodyStmt.valueIf` assembles the result.
The controls infer an empty sequence's type from the final else at
fuel six and from a later then block at nine. They check both recorded
types, the selected value and exhaustion one unit below each boundary.

Checkpoint 32 removes value conditionals from `Pending`.
`ScanTrace.valueBranches` recovers the mandatory else expression.
For an uncoerced conditional it also recovers the two expected-type
scans and the then-block scan one fuel level lower. There are 22
named obligations.

The controls evaluate both outcomes at fuel four, require exhaustion
at three and reject a missing else with the checker's diagnostic.

Checkpoint 31 limits the Boolean recording obligation to skipped
`and` and `or` prefixes. `Descent.logic` now uses the dispatch test for
a direct branch. Both operands of implication take the recursive
hypothesis, so that operator needs no skipped-prefix premise.

For a skipped prefix, `Trace.boolVacant` proves that the two recording
wrappers preserve an absent coercion lookup after the operand body.
The inner wrapper writes no destination. A change in the outer wrapper
would require a coercion to `Bool`, which `changedWant` rules out with
`needsCoerce`. `Spine.vacant` composes these facts in checker order.
`LogicHistory` still needs absence on entry, preservation by the
intrinsic operand bodies and persistence through subsequent writes.
These remain in `booleanMeet`, one of 22 named obligations.

The controls compare a skipped left prefix with a checked implication
operand in ordinary, instance and synthetic recordings.

Checkpoint 30 applies ICR #8 to the expression induction.
`VisitPath.unmet` proves that the source path starts with an empty
conversion marker and preserves it across changes of scope.
`ScanTrace.recordedConversion` recovers the depth check from the
actual site for every recorded destination except scalar `Nat`.
`MeetInputs.value` uses that check for `natMeetTerm` and takes
the scalar `toNatTerm` branch separately.

`NoMeetLayout.reject` proves that `needsCoerce` cannot target a
Boolean, bit-vector or bit-vector set layout. It follows singleton
tuples down to their member. In particular, a genuine coercion
write excludes the direct nonempty bit-vector set path of `trAt`.
`MeetInputs.ready` therefore needs no separate list translation.

`changedWant` follows a successful `expectedV` that changes the
effective lookup for a fixed unit, key and span. It recovers the
destination, compatibility and `needsCoerce` from that check, including
the case where a specialized entry can mask an ordinary write.
`MeetInputs.ofWrite` uses the writer's source layout to get the
destination layout. Locating such a writer in the recording run is
still required.

The local `Rules.meet` now asks for the recorded destination layout,
a witness that some source needed this coercion, and the recursive
translation with the current span marked and one less fuel unit.
Those facts remain open in `effectiveMeet`. The proof of conversion
success is conditional on them. There are 22 named obligations.

Checkpoint 29 pairs a literal domain's checker and scanner visits.
`seqLiteralDomainRun` recovers the sequence check, its element type
and the checker schedule. The domain supplies no expected type, so
the checker rejects an empty literal even though the scan alone can
stop there. The control checks that rejection alongside the successful
empty range.

`Schedule.element` recovers the checker state, expected type and layout
at each source index. When the checker selected a later sibling as
the seed, the proof uses its original check and skips the cached entry.
`SeqPrefix.literal` pairs every index with a scan at the same fuel
and retains the scan of the suffix. It requires a final sequence type
read. Agreement with the pattern recording and child translation in
the extended scope remain open in `sequenceBinder`.

Checkpoint 28 follows the scan across consecutive nonempty literal
sequence domains. `ScanTrace.seqHeads` reads the actual indexed loop.
At each binder, `SeqPrefix` gives the name, pattern type, layout and
positive budget. If the domain is a nonempty sequence literal recorded
at a sequence type, the scan visited every element two fuel units below
the binder budget and continued with one less unit for the next binder.
`ScanTrace.firstSequence` retains the depth of these visits.

This projection requires no assumption about the length of an
enumerated type or set. Recovering their visits, relating the pattern
writes to the final reads and applying the child induction in extended
scopes remain in `sequenceBinder`. The sketch has 22 named obligations.

Checkpoint 27 recovers the first sequence binder from the scan.
`ScanTrace.firstSequence` proves that the first binder has fuel,
binds a single name and has a recorded type with a valid layout.
`SeqHead` uses the binder pattern's own span for this lookup.
`seqConsRun` recovers the domain check, pattern write and local binding
from the actual checker run. `seqChecksRun` retains the state after
each single name so the next domain sees earlier bindings.
`seqValueDomainRun` recovers the expression check and its set or
sequence element type. Agreement between the pattern write and final
read remains part of `sequenceBinder`.
That obligation still covers the first domain, the children in the
extended scope and subsequent visited binders. An empty enumeration
can end the fold early, so the proof makes no claim that the scanner
visited the entire suffix. The count remains 22 named obligations.

Checkpoint 26 proves the sequence fold given the reads and child
translations at each visited binder. [BodyExprSequence](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyExprSequence.lean)
uses the same `foldTerm` for literal sequences and enumerated domains.
The latter first enumerate in the outer environment, then read each
element in the accumulator's scope. `closedLength` proves that quoting
there still succeeds with the same length. This suffices for every
index in the fold. It makes no claim about evaluation of the result.

`SeqInputs.term` extends the environment with the accumulator and then
the source binder. Its recursive premise applies only to nonempty
inputs. `SeqInputs.translate` starts the fold with the empty sequence.
The binder-free proof now supplies the leaf of this induction.
`seqBodyRun` recovers the actual binder, filter and body checks in
order for any number of binders. The sketch has 22 named obligations.
For nonempty binder lists, `sequenceBinder` still needs to derive
`SeqInputs` from those checks and the scan, including binder recordings,
initial domain enumeration and child translations under extended scopes.

Checkpoint 25 proves translation of sequence comprehensions with
no binders. `seqLeafRun` recovers the checker states in order, including
the optional Boolean filter before the projected value. `VisitPath.seqSpace`
keeps the translator's accumulator separate from source names, tuple
slots and the receiver. `Descent.seqLeaf` uses the resulting frame for
both children and handles a literal checked at a bit-vector type directly.
The scanner pays for entry, the final fold step and the expected type.
An ordinary child needs its own translation budget as well.

`ScanTrace.setBinders` excludes a set comprehension without binders.
`ScanTrace.mapBinders` recovers the exact key check and rules out a map
comprehension without binders, even with an empty tuple key. The sketch
still has 22 named obligations. The three comprehension obligations now
require nonempty binder lists, and `mapBinder` requires matching keys.

Checkpoint 24 removes the source-type restriction on nested `Nat`
destinations. For single-name lets it suffices that the replayed
destination and effective recording have the same layout.
`ScanTrace.blockReads` now extracts `NatStep` from the scanner's
destination path. When there is no recorded coercion, the check applies
to the actual recorded source type and the replayed destination.
The context used for conversion diagnostics can differ from the
translator's extended locals.

[BodyExprNat](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyExprNat.lean)
proves `natPartsTerm` by induction on the conversion depth. It uses
the destination layout for option payloads, set elements and map
values. For tuples, each indexed field comes from the same zipped
pair that passed the scan. `natMeetTerm` constructs the result at the
original layout. This proves translation success. Evaluating the
generated guard may still reject a negative value. The sketch retains
22 named obligations, including `nestedBlock` for the remaining layout
agreement and destructuring cases and `effectiveMeet` for re-entry
through a recorded coercion.

Checkpoint 23 covered single-name lets whose replayed type mentions
`Nat` when the destination and recorded right-hand side have the same
layout and one of three cases applies. `NatStep.term` handles a recorded
coercion, a scalar `Nat` conversion or an exact source type match.
`toNatTerm` proves that constructing the checked conversion succeeds
even when evaluation will reject a negative integer. `natMeetSame`
uses the equality test at the start of `natParts` for compound types.

[NameRoute](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyExprReach.lean)
indexes the extra translation cost. On the destination path the same
induction hypothesis supplies `trAt` after reserving two more units for
`trDest` and `trAt`. The suffix still loses just one unit for the name.
`NameRoute.term` compares the layout from the actual RHS visit with the
destination layout through the same effective recording. It does not
assume that source types at those two sites are identical.

Checkpoint 22 extends the nested block induction to any mix of
unannotated names and names whose replayed type does not mention
`Nat`. [ScanTrace.blockReads](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyExprScan.lean)
extracts the declaration check and the replay comparison from each
iteration of the nested scan at its actual walk depth. This includes
the bare `Self` rule via `BodyStmt.replayRead`. The existing `scanVisits`
obligation still connects the selected root scan to that occurrence.

`BodyStmt.rhsRun` supplies the actual checker expectation and the state
after checking the annotation. `annotationPreserves` carries the frame
to that state. `Finish.layout` relates the recorded layout to the result
after coercion. `DirectAnn.term` uses the replayed type to select the
direct translation branch of `BodyStmt.letTerm`. That branch needs no
equality between the replayed and checker types. The selection and scanner are unchanged.

Checkpoint 21 proves nested blocks with any number of unannotated
single-name lets. `NameVisit` follows the actual binding runs. It charges
one unit per statement and another for the right-hand side wrapper.
`NamedLets.translate` obtains the right-hand side layout from the recorded
type and the site check. Only after translating that expression does
`Frame.namedLet` use `BodyStmt.Frame.afterName` to extend the environment
for the suffix. This works with shadowing and preserves the original
expectation for the tail.

The ICR #7 merge separates pattern testing from binding. Ordered arms
use `matchPat .testing`. A single name uses `BodyStmt.valueName` and
destructuring uses `matchBinding`. The proof that temporary names
remain free follows named struct fields as well as
tuple components. The checker now sends ordinary matches through the
guarded arm loop with every guard absent. `plainArmAt` recovers the
original arm and shows that the coverage filter retains every row.
`guardedMatchRun` exposes the scrutinee check in a value context. The
selected scan rules out that expression via `Scanned.notGuarded`.
The checker records Result continuations separately in `ResultTrace`.

Checkpoint 20 narrows `nestedBlock` to blocks with a nonempty statement
prefix. The count stays at 22 named obligations. For a block with only a
tail, `emptyBlockRun` recovers the checker input after scope entry, the
tail's full value under the original expectation and the state at scope
exit. `Descent.emptyBlock` applies the induction hypothesis in that scope
and uses `BodyStmt.valueNil` and `BodyStmt.valueBlock` to account for the
two translation steps. The remaining case needs to translate each let and
extend the frame for the suffix.

Checkpoint 19 removes `atomLayout` from the case split, leaving 22 named
obligations. The checker requires `ctxIsModelConst` for a bare model atom.
[BodyExprContext](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyExprContext.lean)
derives its negation from the actual parameter installation selected by
`CommittedEntry`. This works for both graph and state recordings.
[BodyExprVisitContext](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyExprVisitContext.lean)
follows that fact through successful statement prefixes and child visits.
A tuple, an out-of-order collection seed, a right-first comparison and a
match arm can all change the checker state before the selected child.
The proof uses the context of the resulting state at each edge.

Checkpoint 18 discharged `operandBindings`, leaving 23 named obligations.
The same proof removes the negative probe premise from `checkedReached`
and the local effects premise from `PatternFacts`.

* [BodyExprLexical](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyExprLexical.lean)
  tracks the owner's identity and the checker body. A binding operation may
  extend the innermost scope. Its projection after leaving that scope must
  still agree with the caller's. Ordinary expressions preserve the entire
  body. The proof keeps the reference state across reads and writes,
  including writes based on an earlier snapshot.
* [BodyExprRestores](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyExprRestores.lean)
  proves this property by induction on checker depth. It handles
  `letPatternAt` separately from `matchPatAt`. The shared `Pass.step`
  supplies the current unit, recording flag and static mode.
  `exprPreserves`, `innerPreserves` and `probePreserves` apply to actual
  successful runs. `armPreserves` composes entry, pattern, body and exit.
  These results leave cache and recording table changes unconstrained.

Checkpoint 17 covered membership, the last binary operator.
`rangeRecording` replaced the whole `membership` case.

* `memberRun` recovers the four successful checker paths. A nonempty
  set of untyped literals first probes the element with Int. A
  bit-vector result ends the probe at `exprInnerAt` and fixes the
  width of the literals. Otherwise the checker finishes `expectedV`.
  A container that needs context takes its type from the element.
  A self-typed container runs first and supplies the element type.
* `Descent.memberTerm` uses these checks in their original order.
  `Finish.probe` retains the inner-only check. `exprPreserves` supplies
  the frame for the element when the checker runs the container first,
  even if translation bypasses that container. Ordinary sets use the translated
  value. A nonempty bit-vector set goes straight to `trListAt`.
  `ScanTrace.budgetAt` derives the list budget from either scan path.
* For a range, `trBinary` reads both operand spans for a bit-vector
  width before translating the bounds directly. The checker types the
  range as a set of integers, but the scan visits only its endpoints.
  `RangeRecording` requires the final width lookup at that skipped
  container to be empty. The existing `TypeHistory` applies to value
  visits. It does not provide this lookup.

Checkpoint 16 removed `RootLookup` and `RecordingModes` from
`checkedReached`. It left lexical restoration as a single obligation
for operands and direct collection slots.

[BodyExprTyped](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyExprTyped.lean)
recovers the first pair and each subsequent accumulator from the checker
for subtraction, union, intersection and concatenation. `TypedOp.recover`
accounts for both the ordinary binary case and the flattened chain.
The first pair can use a supplied set or sequence expectation, infer from
the right, or check the left first and join a sibling. `TypedOp.values`
classifies the supported target layouts, including bit-vector subtraction,
bitwise OR and bitwise AND. It also proves that combining the operands
preserves the checker state. `joinedState` handles the separate sibling
join.

`Descent.typedSpine` passes the checked frame forward and the required
layout back through the chain. Only actual operand checks can use the
smaller-depth hypothesis. `typedBinary` pays the extra level for a
bit-vector left operand even when only the right span has a recording.
The four operators now use `Descent.typedTerm` and are excluded from
`Pending`. The proof establishes translation success under the visit,
scan and recording premises.

For a joined sibling, `Descent.typedSibling` applies `innerPreserves`
directly to the inner check. It uses `joinedState` to recover the frame
after the join without introducing another `expectedV` step.

`typedPrefixRecording` remains open. It excludes an effective coercion
or bit-vector read at a skipped prefix. ICR #6 preserves slots after
actual checks. A flattened prefix has no check of its own.

Checkpoint 15 discharged `subsetLeft`. `Descent.subsetLeft` recovers the left operand's checker
input in all three cases of `PairOrder`. When the right operand runs
first, its lexical effect transports the frame. The sibling join
preserves the left layout. `VisitPath.subset` keeps that checked visit
and its comparison fuel under the right set's temporary. The proof
uses `VisitPath.subsetSpace` and `Frame.temporary` to descend with
the extended target environment.

`VisitPath.noOpaque` follows each path back to a successful model check.
The shared `BodyHistory.Pass.noOpaque` theorem then gives an empty list
of opaque types at the final state. This supplies visibility for
constructors, stored fields and match scrutinees. `RetainsType` asks
only for stability of the relevant nominal row, which follows from
`Pass.Tables.rows` once the checker interval to the final state is
known. `RetainsType.declaration` rules out an out-of-bounds default
for struct and variant reads. The interval itself remains open.

Checkpoint 14 narrowed two obligations. `patternFacts` and `scanVisits` replace
`patternHistory` and `scanPathBudget` respectively.

* [BodyExprScope](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyExprScope.lean)
  derives `VisitPath.matchScope` and `VisitPath.entrySpace` from the
  request root, statement prefix and expression edges. The proof tracks
  source names, the receiver and the tuple and let slots through pattern
  writes. Match and map temporaries cannot overwrite these bindings.
* [BodyExprReach](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyExprReach.lean)
  proves `Prefix.restore` by induction on the actual checker prefix.
  Each completed arm restores the incoming frame. `RowAt.mode` recovers
  the static mode directly from the pattern run.
* `pickedArm` recovers the source pattern and body together from a
  successful `ctorArm` search. `flatLeaf` follows nested alternatives.
  `ArmHistory.flat` recovers a checked row and proves agreement without
  field writes for wildcards and bare constructors. The latter uses the
  ICR#4 lookup premise to exclude a whole-value binder. Only named and
  positional payloads need `PayloadHistory`.

Checkpoint 13 proved `ScopedDescent.matchBranches` for uncoerced value
matches. Its checker premises contain no assumption that a branch body
translates.

Checkpoint 12 supplied `Descent.matchTerm`, which translates the scrutinee
by induction with one less unit of fuel. `TypeHistory` identifies the
recorded type up to narrowing Int or a range to Nat. For each selected
source arm, `ArmSchedule.atArm` now recovers the checker prefix, fresh
scope, pattern run and checked body with its original expectation.
`VisitPath.arm` carries the parent match, this row, the actual pattern
context and the scanned body budget. Both matchers apply the same
smaller-depth induction hypothesis in the resulting environment.
Direct bit-vector literals use the existing `trAt` shortcut.

* [Ordered matching](../../formal/Pipeline/Pipeline/Surface/Tr/Families/Match.lean)
  expands alternatives in place. `ArmHistory.prepare` uses
  `BodyStmt.Guard.checked` to build the test, its lets and the body frame
  under the scrutinee temporary. `QueueScan.ordered` proves that a
  wildcard or a binding can stop without the suffix. This also covers
  Bool, for which `BoolArms.ordered` gives a specialized rule.
* [Flat matching](../../formal/Pipeline/Pipeline/Surface/Tr/Families/Flat.lean)
  uses the checked field type for constructor lookup, as shared by
  ICR#4. `matchPayloads` aligns constructor and payload layouts.
  `FieldWrites.install` constructs the projections and extends the frame.
  `FlatScan.chain` derives coverage or propagates a completed refusal
  through earlier successes. Only a non-fuel refusal permits ordered
  retry after a flat attempt.

`patternFacts` still needs the local pattern and body effects above,
constructor lookup agreement and a replay of expanded alternatives
exporting the bindings used by the shared body.
Selected payloads need agreement of the field indices and visible names
with the checker. `scanVisits` is discussed below. Action matches are
outside this value rule.

Checkpoint 11 replaces `lessOrSubset` with `subsetLeft`. For an
uncoerced `<=`, `lessRun` derives Bool and classifies the checked pair.
Given the common layout and the induction premises, `Descent.lessTerm`
selects integer, bit-vector or subset translation. Both operands get
a `Ready` budget of `n-3`, so `trAt` gets `n-2`.

For a subset test the translator binds the right set to `subsetS`.
`subsetBinary` proves that the generated element `subsetX` is distinct,
checks both variable reads and constructs the quantified membership test.
`SubsetLeft` describes translation of the left set under that binding
at the next temporary depth. A non-set layout rules out its premise,
so the numeric branches need no lifting.

Checkpoint 10 removes the separate `bitDigits` obligation. Both the
literal and unary-minus cases use `PathBudget.digits`. Checkpoint 14
recovers the exact prefix test from a successful scan of the literal.

The field case splits into two obligations. `fieldOwner` needs row stability
for an unlisted owner on a hit, or agreement between the effective resolution
and the terminal write on a miss. `derivedField`
still needs the selected method, receiver and inline body. Given the
recording laws, `Descent.storedTerm` derives the base translation by
induction and projects the checked slot.

Checkpoint 9 derives the tuple-base and negation results from the type
write, a shared history law and the scan checks.

### Expression proofs used by the family composition

[BodyExprCases](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyExprCases.lean)
enters `Cases.translate` with `ExprReached` and uses `BodyUse` inside
the induction. This retains the actual sibling join on the right of a
left-first pair. Both continuations supply `Finish.layout`, so direct
translation only needs to split on the effective coercion lookup.

The composition uses the same `TypeHistory`, scan and collection frame
premises as the local proof. It derives the tuple and negation reads and
calls the checked rules for all binary operators, sequences, sets, maps
and value matches. `Cases.translate` generalizes the environment and context
as it descends. `Cases.nested` supplies the rules only under reached pattern
scopes, named let prefixes in standalone and then blocks, guarded map
entries, sequence accumulators, computed spreads and the left operand of
a subset test.
`Rules.branches` supplies `MatchHistory`. Checkpoint 15 removes
`Rules.subset`.
[WholeBodyFamiliesTest](../../formal/Pipeline/scripts/WholeBodyFamiliesTest.lean)
excludes `eq`, `ne`, `le`, sequence, set, map and match cases from `Rules.remaining`.
It also proves `SubsetLeft` for any non-set read and checks that a
leading Boolean wildcard can ignore an arbitrary suffix.
The map result concerns translation success only, as discussed under
#493 below. Both proofs use `FieldRecording` and derive the projection.
The composition still assumes path observations, and generic paths with
a member remain pending there.

### What remains for value paths

`ResolutionAt.read` proves the effect of a terminal `noteRes` on the
path span, which can differ from the expression span. Ordinary writes
replace the entry. Instance and synthetic writes keep an existing
entry, so the proof uses absence of a conflict to recover its identity.
`VisitPath.bodyRecording` supplies the caller unit and active key.
`pathRecorded` still requires conflict freedom for instance writes
and agreement of the slot with the final effective read.
`constReplay` still needs the write to survive `constTyAt`, as well
as the value unit, bound owner and substitution-indexed cache for
translating the constant.

`VisitPath.noModelConst` rules out a direct atom resolution in a selected
callable. The separate `atomTerm` lemma constructs a literal at its base
plus index given an atoms declaration. A model constant can still use
that branch. This does not resolve `constReplay`.

`ctorTerm` covers ordinary and generic paths. Both pay the extra step
for `trPath` in the local `PathBudget` premise. `variantAfter` shows the
constructor list can be read at the actual body exit. `ctorPayload`
still needs a stable row for unlisted owners under substitution. Checkpoint 54
derives the global entry facts. Generic members get the bound directly from
`findIdx?`. `RetainsType.constructors` uses the bound to exclude a
missing constructor list. It recovers the declared variant or the
built-in option constructors. `DeclaredCtors.payload`
derives every payload layout and `nullaryAt` injects the selected
Boolean placeholder even when other constructors take fields. These
are conditional translation results. The frozen reachability judgment,
selection and limits are unchanged by the expression proofs.

### Other recording obligations

[BodyExprWrites](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyExprWrites.lean)
proves `innerSlot` directly from `exprInnerAt`. A successful ordinary
recording installs the intrinsic type in `tyAt`. A keyed instance or
synthetic recording uses `monoTy`. On a disagreement it keeps the old
type and flags `monoClash`. The new `siteNoClash` proof excludes a
conflict at the selected key in the final state.

`VisitPath.innerRecording` supplies the caller unit and active key.
Outside the covered statement slots, `typeHistory` must still show
conflict freedom for keyed writes and agreement with the final effective
lookup, including under range substitution. `ExitSlot.typeAt` accounts
for literal narrowing between the inner write and the end of the check.
Neither persistence nor lookup stability follows just from `innerSlot`.

* `TypeHistory.layouts` derives `LayoutRecording` because narrowing
  preserves the layout. `finishRead` also uses `siteLayout`. On a direct
  visit, `BodyUse.directRead` and `collectionRead` recover the layout for
  map, sequence and set translation. Indexing uses the base layout.
* `TypeHistory.unhinted` recovers the exact type for an operand checked
  without an expectation when narrowing is impossible. This proves
  `BaseRecording` for tuple components. A singleton tuple has the same
  layout as its element, but `checkTy` needs the actual field list.
* `Descent.notTerm` uses the same argument for bit vectors. The selected
  scanner tests the effective operand type. Exact recovery would make
  that test true and stop the scan at `BitNot`. The proof therefore
  eliminates bit-vector negation without assuming a Boolean operand.

[ScanTrace.budgetAt](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyExprScan.lean)
derives `PathBudget` from scan evidence at the visited occurrences. It
recovers the site check, positive fuel, the extra path step, bit digits,
the bit-vector negation guard and the list terminator for tuples, maps,
sets and sequences. For an empty sequence the checked layout must be a
sequence. For empty braces the layout must be a set or map. The proof
uses the same recorded type as the scanner and translator.

`scanVisits` still needs the correspondence between the selected walk
and each visit, plus agreement of the flat probes and ordered retries
with `ArmScan` after the scrutinee. `VisitScan.expected` allows the
fixed-width literal shortcut in `AtTypeScan`. The shortcut checks a
site without entering the value walker, so any path that also needs
the value must justify positive remaining fuel separately.

Each `SlotPath` carries a checker prefix from the parent visit. A
fixed-width integer or negated integer can use `BVLiteral.argument`
without a recursive value visit. `exprPreserves` transports the lexical
frame for the next slot in either case.

### Equality fuel and #440 round 13

At `5dc93b0f` the scanner used
`Check.isBv` on the source type while `bvAt` used the translated
layout. A single-field `State { x: u8 }` has a bit-vector layout.
For `(self, true).0 == self` and `!=` the translator spends an extra
unit on the left operand. With eight units at the comparison the
tuple receives three, so the two-element tuple cannot finish.
The old scan gave it four and accepted the expression.

The expression control checks both operators with a recorded receiver.
For a u8 field translation exhausts fuel at eight and succeeds at nine.
For a Bool field it exhausts fuel at seven and succeeds at eight.

Round 13 (`6a7c77c6`) makes the scan consult the operand layouts.
The [graph controls](../../formal/Pipeline/scripts/WholeBodyLimitsTest.lean#L1439)
place the comparison after 986 Boolean literals in a sequence bound
by the first unannotated predicate let. For both operators the u8
case must hit `bodyFuel` at the last tuple element. With 985 literals
the scan and translation must succeed. An Int field also fits at
986. Running these graph controls against the scanner at `899e6965`
reproduced the two eight-unit failures. All six cases passed with
the scanner at `6a7c77c6`. The general proof that the scan supplies
the budget at every visited position remains open.

### Recursive translation budgets

The local induction asks for both parts of `Ready` together. A parent
can call `tr` or use one additional unit of fuel for `trAt`. For a
nonempty set of bit vectors the second path calls `trListAt` directly.
`Descent.setTerm` proves success at both list budgets using the same
checker schedule. It needs no general fuel monotonicity assumption.

[BodyExprWrites](../../formal/Pipeline/Pipeline/Surface/Tr/Whole/Records/BodyExprWrites.lean)
isolates the remaining `flatArithmeticRecording` argument.
`VisitPath.skippedArithmetic` recovers the checker accumulator for the
skipped subtree. `Trace.otherSite` proves that both recording wrappers
preserve the ordinary and instance type and coercion entries at any
different unit or span. `ArithSpine.otherSite` composes this result in
checker order. `flatAt` then derives absence of an effective coercion
and bit width from three sufficient conditions on the history.
Checkpoint 74 now uses a direct proof for the active slot instead.

* All four entries are empty on entry to the skipped subtree.
* Each actual operand writes at a different key and its intrinsic body
  preserves those entries.
* The rest of the run preserves those entries through the final lookup.

`SpanInjective` separates source occurrences. Relating every write in
the run to its source occurrence remains open, including writes made
while checking other declarations and instances.

Other shared obligations include `scanVisits`,
`booleanMeet`, `effectiveMeet`, `typeHistory` and `pathRecorded`.
The remaining constructor cases name their own obligations.
The merged visit paths include predicate tails, ordinary action returns,
guards and pattern guards at reached statement suffixes. Nested bodies
and calls with active signatures still need coverage. The local example
exports no soundness theorem. The three whole models remain regression
targets for the general proof.

`experimental-whole-batch` builds the expression modules and runs
[WholeBodyExprTest](../../formal/Pipeline/scripts/WholeBodyExprTest.lean).
It checks 272 named results for dependencies outside `propext`,
`Classical.choice` and `Quot.sound`. The unfinished
[expression sketch](../../formal/Pipeline/scripts/WholeBodyExprSketch.lean)
is separate from the gated modules.
[WholeBodyExprFramesTest](../../formal/Pipeline/scripts/WholeBodyExprFramesTest.lean)
checks ten frame and context results separately. It verifies that a bare
atom resolves in a model constant and is rejected after a let in a function
or action. A tuple let, a match arm and
a negative action probe exercise a Bool shadow of an outer Int. The
outer Int must return, the inner Bool recording must survive and neither
the second tuple name nor the internal tuple slot may escape.

A nonempty literal before another binder requires at least two units
for the binder loop. The control recovers the second recording and
all first-domain visits. An empty literal with just one unit requires
no suffix evidence, even with more binders in the source.

The first-binder proof controls exclude a tuple pattern and a name
with no pattern recording. A single name with a recorded type and a
successful layout retains the domain and suffix obligations.
A two-binder control follows the second domain through the final
pattern write and binding, with the exact outgoing checker state.

The sequence fold controls preserve the order and duplicates in
`[2, 1, 2]`, enumerate a closed set as `[1, 2]` and produce `[]` for an
empty inclusive range. The observed fuel boundaries are six, eight
and six units respectively.

The sequence comprehension controls evaluate a singleton with no
filter and with a true filter, and an empty result with a false filter.
All three need four units of fuel. With an expected `u8` element, a
literal needs three units without a filter and four with one. Each
control checks failure one unit below the boundary. The checker rejects
an integer filter. Proof controls exclude empty binder lists and
mismatched map keys from the remaining cases.

The block controls check the result of one and two nested Boolean blocks
at three and five units of fuel. An empty sequence inside a block uses
the expected element type from the enclosing expression and succeeds at
four units. All three controls require fuel exhaustion one unit below
the successful budget. A fourth test shadows `x` with its own negation.
The right-hand side must see the old value and the tail must see the
new one. It evaluates to true at eight units and exhausts fuel at seven.
The same test with two `Bool` annotations has the same boundary. A
`u8` annotation narrows an integer literal and the resulting block needs
five units. A `Bool` annotation on that integer fails in the checker.
The proof controls exclude a replayed `Bool`, an integer-layout `Nat`
and an exact `Seq<Nat>` binding from `Pending`. A crossed `Bool` recording
cannot justify a `Nat` destination. A narrowed literal uses six units
of fuel. A singleton sequence at `Seq<Nat>` and a second let that binds
an integer variable at `Nat` each need nine. For the latter, both
signs translate with a recorded conversion. Evaluation returns one
for the positive input and an error for the negative input.

A `Set<Int>` recording now suffices for a `Set<Nat>` destination in
the proof control. A tuple of an option, a set and a map needs three
levels of conversion depth. At two, the scan returns `natDepth` and
`natParts` runs out of fuel. At three the generated tests cover all
three payloads. Negative inputs fail separately at each position,
and a negative integer map key is preserved.

The typed-chain controls exercise inferred and expected empty operands,
reject pairs of untyped empty operands and check skipped bit-vector
prefixes at the translation fuel boundary. The membership controls check
both literal probes, empty braces, a typed bit-vector set, both range
endpoints and rejection of a mistyped element. A separate proof excludes
all 21 binary operators from `Pending`.
The match controls evaluate both outcomes of a Boolean match whose
first arm is an empty sequence typed by a later wildcard. A separate
control puts interface metadata only on the later arm and checks that
the match keeps the first arm's metadata. The fuel boundaries are eight
for the sequence match, four for an early wildcard, five for a bound
name and eight for nested alternatives. Each control checks exhaustion
one unit below the boundary. Missing coverage and incompatible bodies
exercise checker rejection.

The payload controls use the singleton spelling `leaf::A` in a
`Some` pattern with an outer local of the same name. At Bool the
field shadows the local. At `leaf::V = A | B` the flat probe accepts
`None` and declines the nested constructor in `Some`. Ordered matching
then tests `A` and the body reads the outer local. The controls evaluate
all three inputs for each type at fuel five and nine respectively and
require exhaustion one step below each boundary.

The digit controls cover signed and separated magnitudes, unary minus
and suffixes with no leading digit. They use checked ASTs, including
spellings the source lexer need not produce.
The field controls exercise single, first, middle and last slots at the
fuel boundary. A stored Bool takes priority over a derived Int of the
same name. Removing the slot makes the checker record the function on
the field identifier alone. Removing both declarations fails checking.
The intrinsic controls check Int to Nat narrowing, singleton tuple reads
and a conflicting u8 write after Bool in ordinary, instance and synthetic
modes. The graph controls in `WholeBodyLimitsTest` compare Boolean and
u8 negation in a checked helper called by the initializer. Only the u8
case should hit `BitNot` at the operator and fail translation.
The path controls check shadowing of an outer binding and a function,
rejection of the bare function, separate expression and path spans,
repeat writes, conflicting writes and another owner's fallback in
ordinary, instance and synthetic modes. They also check the model
atom offset and reject the same atom in a function. For
`Choice<Int>`, the generic and ordinary forms select `Empty` after
`Value(Int)`. The script rejects a missing payload and checks the
two-step translation boundary for both forms and for `None`.

The same script runs integer comparisons and checks both operand orders
for a u8 literal paired with an unsuffixed integer. It checks the recorded
operand and result types, the translated type and rejection of mismatched
signedness or width. For each arithmetic operator the script also checks
four-operand Int and i16 chains. Both intermediate spans lack type and
coercion recordings. Translation succeeds with fuel 10 and exhausts
fuel at 9. Instance and synthetic checks verify all four empty entries
at a skipped add and the u8 width of the translated chain. Projection
controls exercise middle and final tuple slots, a sequence offset,
a u8 map key and a set of u8 values as a map key. The checker rejects a past-the-end
component and Boolean indices into both numeric domains.

For both equality operators the controls check u8 literals on either
side, an unsuffixed integer against an Int sum, and two sequences.
With a singleton on the left and an empty sequence on the right,
translation takes six units of fuel. Reversing them takes seven.
Both fail one unit below the boundary. In the option control the
standalone check of an `Option Nat` path against `Option Int` records
a coercion. The same path as the right sibling retains its intrinsic
type with no coercion write. Both comparisons translate to Bool.
The checker rejects Bool against Int and i8 against u8.

The `<=` controls check the evaluated Boolean at the fuel boundary
and exhaustion one unit below it. Integers and mixed u8 comparisons
in both orders use four units. Singleton sets and an empty set on
either side use seven. A subset test inside the left set of another
uses thirteen. The checker rejects Bool operands and mixed u8 and i8.

The collection controls check exact translation fuel and one unit less.
A sequence with a Nat expectation records a narrowed element and
translates to a sequence of Int. A separate index control uses a
Nat key and a Nat result with an Int layout for each.
Other controls cover typed empty collections, independent u8 keys and i16 values,
a nested sequence whose second element supplies the first element's type,
and both translation paths for a set of u8 values. Missing context and
incompatible siblings exercise checker rejection. For `[[], true]` the
checker instead records Bool for the inner sequence. Translation fails
at that site. The existing [limit controls](../../formal/Pipeline/scripts/WholeBodyLimitsTest.lean)
exercise `EmptyLiteralType` on empty sequences and sets at Int.

## Map translation and [#493](https://github.com/vrai-lang/vrai/issues/493)

`Descent.entries` and `Descent.mapTerm` prove **translation success**.
Given the checked rows, the induction and frame premises, sufficient
fuel and the required layout and lookup facts, the translator returns
a term of the indicated map type. These results make no claim about
agreement with Spock on the value or evaluation errors of map literals.

After #500 the value may be translated under a temporary containing
the map prefix and key. `Frame.temporary` preserves the visible bindings
and `VisitPath.guarded` retains the checked row and the original fuel.
The [control](../../formal/Pipeline/scripts/WholeBodyExprTest.lean)
checks that both TypedTLA and SpockIR reject `{1 -> 10, 1 -> 20}`
at evaluation and return both entries when the second key is `2`.
`DuplicateKeyFailure` remains a separate, unproved evaluation property
for arbitrary computed keys. The translation proof does not assume it.

## Receiver lookup sweep

The graph form of `Wrapper { self }` records a local at the field name.
The receiver lives in `Cx.self`, while a later `let self` writes to
`Cx.locals`. The three translator lookups below now use `Cx.receiverFor`
after a lexical miss. `WholeBodyLimitsTest` pairs the shorthand with
`Wrapper { self: self }` and shadows the receiver with a Bool local.
The receiver has an Int layout, so using it for the Bool field fails
the target type check.

The shorthand fix keeps the existing choice of lexical binding or
recorded constructor wherever either already supplied the field.
**Callers that absorb translation failures can change output** even
when the whole model translated successfully before the fix.
At `5886b78e`, [`fairOf`](../../formal/Pipeline/Pipeline/Surface/Tr/Model.lean#L363)
replaced a failed fairness translation with an empty list. In the
regression, only `State::keep` uses `Wrapper { self }`. The initializer
and successor are unchanged. With the fix at `431e330e`, the model
retains the requested weak fairness action, which returns its receiver.

Sites in [Tr](../../formal/Pipeline/Pipeline/Surface/Tr) at this checkpoint
include direct lookups and lookups after extending the local list.

| Site | How it uses the name |
| --- | --- |
| `Expr.lean:98` | `stateRecv` recognizes a one-segment receiver path. It currently has no production caller. |
| `Expr.lean:502` | `trPath` resolves a recorded local and falls back to the receiver for `self`. |
| `Expr.lean:778` | `trFields` preserves the recorded constructor branch. A recorded local matching the field can use the receiver with the same conversions as a lexical binding. |
| `Whole/Records/AssumptionReads.lean:61` | `expressionSites` starts without a receiver and follows only receiver-free helpers. |
| `Preservation/BodyBuilder.lean:118,157` | `scalar` checks named Int and Bool locals. Its receiver-field case is separate. |
| `Preservation/Guards.lean:73` | `intTarget` chooses the current or enclosing lexical target for the scalar proof. |
| `Whole/Records/BodyEntry.lean:23,24`, `Whole/Records/BodyExpr.lean` (`lexicalRead`) | Scope covers lexical shadowing and the receiver fallback. Agreement with the recorded local resolution remains open. |
| `Families/Records.lean:19,23`, `Preservation/MixedFields.lean:28`, `Preservation/RecordSource.lean:50`, `Whole/Records/ConstantFrame.lean:25` | Premises for local, constructor and constant derivations. |
| `Calls/Composition.lean:35`, `Domains/Universal.lean:31,33,47`, `Preservation/GuardedBindings.lean:16`, `Preservation/Guards.lean:31,49,96,136,354,356,389`, `Preservation/LocalScope.lean:20,33`, `Preservation/ParamReturn.lean:48,53` | Lexical binding and scope extension proofs. |
| `FragmentBranchRender.lean:24,40,44`, `FragmentDualTailTr.lean:21,33`, `FragmentFlagTr.lean:13,18`, `FragmentScopeTr.lean:20`, `FragmentSeqTr.lean:17,22,30`, `FragmentTypedRender.lean:17,33,47` | Proofs about parameters and bound variables in fragment grammars. |
| `CarTalk/Arithmetic.lean:45`, `CarTalk/Body.lean:17,18`, `LiveClock/Reads.lean:53,66`, `RangeState/Steps.lean:119`, `RangeState/Terms.lean:74`, `SumsEven/Terms.lean:67`, `Whole/Lock/Helper.lean:31`, `Whole/Lock/Terms.lean:41,73` | Model-specific hypotheses about known locals. |

The other context uses collect live variables (`Cx.lean:124`,
`Calls/Composition.lean:16`), install bindings (`Cx.lean:175`,
`Pattern.lean:241`) or require an empty lexical list
(`Preservation/ActionForest.lean:126`).

## Open lookup laws

* Effective type, resolution and coercion observations must survive later
  writes independently for each table. Literal narrowing may replace Int
  with Nat. Flattened chains may omit intermediate writes.
* A constant endpoint must retain the declaring unit and resolved key
  across imports. Alias and constant type cache hits must agree with
  uncached resolution under the active substitution.
* Range type equality must preserve the identities of both endpoints
  and the effective upper adjustment. A display spelling is insufficient.
* Helper and method calls need the resolved declaration, instantiated
  signature and active call identity. The controls below exercise the
  active-key repair.

## Active call identity

The [original controls at 3258fbb5](https://github.com/vrai-lang/vrai/actions/runs/49961180249)
showed an acyclic call from `State::init` to free `init()` entering the
recursive branch. For a Nat result this reported `NatRecursion`. For
a malformed u8 literal the scan missed `BitDigits`.

The #440 repair through `d47b900f` uses `Cx.active` to preserve the
resolved declaration across changes of recording owner and display label.
The shared [controls](../../formal/Pipeline/scripts/WholeBodyLimitsTest.lean#L616)
now cover the original four graphs, genuine recursion and a same-named
predicate helper. The expression call case remains open for the proof
that active keys identify the checked callee and instantiated signature.

## Recursive method fuel

The `recursivePredicate` controls in
[WholeBodyLimitsTest](../../formal/Pipeline/scripts/WholeBodyLimitsTest.lean)
select `State::test(self)` as an invariant. Its body starts with
`E₀ = self.test()` and adds `Eₙ₊₁ = false && Eₙ` with fresh spans.
The #440 scanner at `9c41e3bc` charges the second traversal needed
to build `letRec`. E1 and E164 translate. E165 and E200 now hit
`BodyFuel` and exhaust translation fuel. The shared controls also cover
a mutual call. The `methodDispatch` obligation still needs the proof
relating the two traversals and their active signatures.

## Constructor enumeration

Comparing [`ExprKind`](../../formal/Surface/Surface/Syntax.lean#L58)
with the outer alternatives of [`exprBodyAt`](../../formal/Surface/Surface/Check/Expr.lean#L776)
gives the same 37 constructors. Repeated `any` and `quant` alternatives
count once each. The table is a source audit, not a proof.

| Dispatch | Constructors |
| --- | --- |
| Literal values | `bool`, `int`, `bitVec` |
| Reads and projections | `path`, `genericPath`, `selfValue`, `field`, `component`, `index` |
| Operations and calls | `unary`, `binary`, `range`, `call`, `method` |
| Static literals rejected in ordinary bodies | `floatLit`, `charLit`, `strLit` |
| Excluded by the value scan | `guardedMatch` |
| Rejected by the ordinary value checker | `hole`, `try_`, `within`, `any`, `random`, `closure`, `lambda` |
| Products, collections and binders | `tuple`, `set`, `setOf`, `map`, `mapOf`, `seq`, `seqOf`, `quant` |
| Record, branch and block interfaces | `struct`, `if_`, `match_`, `block` |

* Preserve the intrinsic result, ordinary or specialized write, literal
  narrowing and expected conversion separately. Reads split into lexical
  local, receiver, constant, model atom and nullary constructor. Field
  lookup splits into stored projection and derived call. Indexing splits
  into sequence and map.
* Both unary operators are `not` and `neg`. The 21 binary operators are
  `implies`, `or`, `and`, `eq`, `ne`, `lt`, `le`, `gt`, `ge`, `in_`,
  `union`, `intersect`, `xor`, `shl`, `shr`, `add`, `sub`, `concat`, `mul`,
  `div`, `rem`. Follow [`binaryAt`](../../formal/Surface/Surface/Check/Expr.lean#L1615)
  through flattened chains, typed chains, membership and paired inference.
  Intermediate spans in a chain need not have a recorded type.
* [`callExprAt`](../../formal/Surface/Surface/Check/Expr.lean#L1330)
  splits named and specialized helpers and constructors, inferred `Some`,
  `maps`, `enabled` and `steps_to`. The last two need step induction.
  [`methodExprAt`](../../formal/Surface/Surface/Check/Expr.lean#L1501)
  covers declared methods, pure implementations, fixed-width casts and
  modifiers, `to_int`, `to_nat`, `len`, `is_empty`, `subsets`, `flatten`,
  `min`, `max`, `keys`, `contains_key`, `remove`, `update`, `push`, `head`,
  `tail`, `slice` and `elements`. The [signature tables](whole-body-rules.md#finite-intrinsic-signatures)
  give the overloads, static exclusions and named limits.
