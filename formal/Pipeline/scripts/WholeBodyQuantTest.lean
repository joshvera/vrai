import Lean.CoreM
import Lean.Util.CollectAxioms
import Pipeline.Surface.Tr.Whole.Records.BodyQuantParent
import Pipeline.Surface.Tr.Whole.Records.BodyQuantArithmetic
import Pipeline.Surface.Tr.Whole.Records.BodyQuantLiterals
import Pipeline.Surface.Tr.Whole.Records.BodyQuantEntries
import Pipeline.Surface.Tr.Whole.Records.BodyQuantLookup
import Pipeline.Surface.Tr.Whole.Records.BodyQuantMethods
import Pipeline.Surface.Tr.Whole.Records.BodyQuantCalls
import Pipeline.Surface.Tr.Whole.Records.BodyQuantCases
import Pipeline.Surface.Tr.Whole.Records.BodyRecordingFrame
import Pipeline.Surface.Tr.Whole.Records.BodyQuantWant
import Pipeline.Surface.Tr.Whole.Records.BodyQuantScan
import Pipeline.Surface.Tr.Whole.Records.BodyRecordingSupport
import Pipeline.Surface.Tr.Whole.Records.BodyRecordingSchedule
import Pipeline.Surface.Tr.Whole.Records.BodyRecordingVisit
import Pipeline.Surface.Tr.Whole.Records.BodyRecordingPass
import Pipeline.Surface.Tr.Whole.Records.BodyRecordingLoop
import Pipeline.Surface.Tr.Whole.Records.BodyRecordingScope
import Pipeline.Surface.Tr.Whole.Records.BodyRecordingNodes
import Pipeline.Surface.Tr.Whole.Records.BodyRecordingIf
import Pipeline.Surface.Tr.Whole.Records.BodyRecordingConstants
import Pipeline.Surface.Tr.Whole.Records.BodyRecordingBlocks
import Pipeline.Surface.Tr.Whole.Records.BodyRecordingStatements
import Pipeline.Surface.Tr.Whole.Records.BodyRecordingChoices
import Pipeline.Surface.Tr.Whole.Records.BodyRecordingDomains
import Pipeline.Surface.Tr.Whole.Records.BodyRecordingComprehensions
import Pipeline.Surface.Tr.Whole.Records.BodyRecordingSteps
import Pipeline.Surface.Tr.Whole.Records.BodyRecordingActions
import Pipeline.Surface.Tr.Whole.Records.BodyRecordingIntrinsic
import Pipeline.Surface.Tr.Whole.Records.BodyRecordingPredicate
import Pipeline.Surface.Tr.Whole.Records.BodyIntrinsicSlot
import Pipeline.Surface.Tr.Whole.Records.BodyQuantValues
import Pipeline.Surface.Tr.Whole.Records.BodyQuantBinders
import Pipeline.Surface.Tr.Whole.Records.BodyQuantQuote
import Pipeline.Surface.Tr.Whole.Records.BodyQuantActions
import Pipeline.Surface.Tr.Whole.Records.BodyQuantSets
import Pipeline.Surface.Tr.Whole.Records.BodyQuantKeys
import Pipeline.Surface.Tr.Whole.Records.BodyQuantProbe

/-! F0019, #440. Audit the quantifier and set lemmas, including the
receiver and shadowing regressions, independently of the remaining family obligations. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyQuant
open _root_.Surface TypedTLA

/-- An ordinary any binder reuses the target of an outer integer local.
Both suffix environments now expose Bool at that name. -/
theorem anyShadowsInt {Γ Δ : TyEnv} {c : Cx} (x : _root_.Surface.Ident)
    (path pos : Span) (k : Nat) (outer : Γ (c.name x.text) = some .int)
    (ext : BodyEntry.Extends Γ Δ) :
    bindPat (Φ := .empty) k c (.mk (.path ⟨[x],path⟩) pos) .bool .bool =
      .ok (c.name x.text, [], c.bind x.text) ∧
    BodyEntry.Extends (Γ.extend (c.name x.text) .bool) (Δ.extend (c.name x.text) .bool) ∧
    (Δ.extend (c.name x.text) .bool) (c.name x.text) = some .bool ∧
    ¬ BodyEntry.Extends Γ (Δ.extend (c.name x.text) .bool) := by
  refine ⟨rfl, extendBinder (Φ := .empty) ext (c.name x.text) .bool [], ?_, ?_⟩
  · simp [TyEnv.extend]
  · intro old
    have wrong := old _ _ outer
    simp [TyEnv.extend] at wrong

private def boolBinder (x : _root_.Surface.Ident) (pos : Span) : SBinder :=
  .mk (.mk (.path ⟨[x],pos⟩) pos) (.type (.mk (.path ⟨[⟨"Bool",pos⟩],pos⟩ []) pos)) pos

/-- Even for identical alternatives, the second occurrence starts in
the post-state of the first. Membership alone cannot recover that state. -/
theorem repeatedArm {b m : Check.St} {state : Check.Ty} {e : SExpr} {d : Nat}
    (first : (Check.stepBranchAt d e state).run b = .ok ((),m)) :
    ArmPrefix d state b [e,e] m [e] ∧ ∀ u, ArmPrefix d state b [e,e] u [e] → u = m := by
  refine ⟨ArmPrefix.advance ⟨[],rfl,rfl⟩ first,?_⟩
  rintro u ⟨earlier,eq,run⟩
  have shape : [e] = earlier := List.append_cancel_right (as := [e]) eq
  subst earlier
  obtain ⟨q,head,rest⟩ := branchesCons run
  cases rest
  rw [first] at head
  cases head
  rfl

/-- At the depth of a matching guard the checker has no expectation.
The committed collection layout follows without a recording premise. -/
theorem matchingCollectionLayout {st b mid z : Check.St} {rs : BodyLimits.RequestRoots st}
    {d n : Nat} {e : SExpr} {raw v : Check.V} {Φ : FnTyEnv} {Γ : TyEnv} {c : Cx} {τ : Ty}
    (here : BodyExpr.ExprReached rs d b e none raw mid v z n Φ Γ c τ)
    (depth : d+2 = checkDepth-2) : c.tyAt e.sp = .ok τ := by
  obtain ⟨_,_,_,run⟩ := here.continuation
  apply reachedLayout here (visitSurvives here.selected here.scan here.path run ?_)
  unfold PendingWrite
  omega

/-- A return can start its value check in a different state after
the negative action probe. Its recording still survives the caller. -/
theorem returnedCollectionWrite {st b a z : Check.St} {rs : BodyLimits.RequestRoots st}
    {d n : Nat} {e : SExpr} {v : Check.V} {Γ : TyEnv} {c : Cx}
    (selected : BodyLimits.roots st = .ok rs)
    (site : BodyStmt.StmtReached rs true (d+1) b [] e (n+1) Γ c)
    (ordinary : BodyExpr.Ordinary e)
    (probe : (Check.actionCallAt d e).run b = .ok (none,a))
    (run : (Check.exprAt d e (some rs.state)).run a = .ok (v,z)) :
    BodyStmt.TypeWrite.Survives c z e.sp := by
  apply visitSurvives selected site.scan (.returned site ordinary probe) run
  have depth : d+1 = checkDepth-1 := by
    obtain ⟨_,_,checked⟩ := site.checked
    obtain ⟨w⟩ := BodyHistory.checkedHistory checked
    exact (site.path.actionOccurrence w selected rfl).1
  unfold PendingWrite
  omega

/-- A recursive child still needs its own history, even a single
level below the shallowest action position. -/
theorem pendingCollectionWrites :
    PendingWrite (checkDepth-3) ∧ ¬ PendingWrite (checkDepth-2) := by
  unfold PendingWrite
  decide

/-- A context-free map of scalar literals starts with no destination
at the map span. Neither the entries nor the outer check add one. -/
theorem mapWithoutDestination {c : Cx} {d : Nat} {sp : Span} {before mid z : Check.St}
    {raw v : Check.V} {pairs : List (SExpr × SExpr)}
    (trace : BodyExpr.Trace (d+1) before (.mk (.map pairs) sp) none raw mid v z)
    (atoms : ∀ p ∈ pairs, Atomic p.1 ∧ Atomic p.2)
    (fresh : ({ c with st := before } : Cx).wantAtRec c.unit sp = none) :
    ({ c with st := z } : Cx).wantAtRec c.unit sp = none := by
  obtain ⟨_,_,_,_,loop⟩ := mapPairsRun trace.body
  obtain ⟨ordinary,instanceEq⟩ := pairTables atoms loop
  apply noCoercion trace (by intro _ h; contradiction)
  simpa only [Cx.wantAtRec,ordinary,instanceEq,_root_.Surface.Expr.sp] using fresh

/-- Every Boolean element can use its actual allowance, including the
prechecked pivot. No type survival or recursive translation is needed. -/
theorem booleanSetChildren {d l n : Nat} {st b z : Check.St} {Φ : FnTyEnv} {Γ : TyEnv}
    {c scanCx : Cx} {xs : List SExpr} {w : Option Check.Ty} {raw : Check.V}
    (items : ∀ x ∈ xs, (∃ q, x.k = .bool q) ∧ c.wantAtRec c.unit x.sp = none) :
    SetChildren st d l n Φ Γ c b z xs w raw True scanCx := by
  intro vs t σ p s r _ _ _ _ _ _ i x pre rest h a v u hit _ _ _ _ _
  obtain ⟨⟨q,kind⟩,plain⟩ := items x (List.mem_of_getElem? hit)
  cases x
  cases kind
  exact ⟨by intro _ lit; contradiction,fun _ recur => False.elim (recur .boolean plain)⟩

/-- With the checker post-state as the recording source, both entry
branches use absence from before the leaf. The integer write still
has to agree with the type read. -/
theorem atomicEntry {d l k : Nat} {Φ : FnTyEnv} {Γ : TyEnv} {c : Cx} {kt vt : Ty}
    {b z : Check.St} {v : Check.V} {w : Option Check.Ty} {x : SExpr}
    (acc : Tm Φ Γ (.map kt vt)) (key : Tm Φ Γ kt)
    (op : LiteralOperand d l k c b x w v z vt)
    (leaf : Atomic x) (finalState : c.st = z)
    (fresh : ({ c with st := b } : Cx).wantAtRec c.unit x.sp = none)
    (keep : Check.untypedLiteral x = true → BodyStmt.TypeWrite.Survives c z x.sp) :
    EntryValue k c acc key x := by
  obtain ⟨ordinary,instanceEq⟩ := atomicTables leaf op.checked
  have plain : c.wantAtRec c.unit x.sp = none := by
    simpa only [Cx.wantAtRec,finalState,ordinary,instanceEq] using fresh
  apply op.entry
  unfold EntryInput
  split <;> exact ⟨fun _ => keep,fun _ recur => False.elim (recur leaf plain)⟩

open BodyHistory.Slots in
/-- Even when the checker sees the same integer twice, a map key
and value sharing a span cannot consume just one occurrence. -/
theorem sharedEntrySpan {pre rest : List (SExpr × SExpr)} {inner outer : Span}
    (mode : Mode) (n : Nat) (i j : Int) :
    ¬ Room inner (BodyLimits.Occurrence.visit (n+1) (.expr (.mk (.map
      (pre ++ (.mk (.int i) inner,.mk (.int j) inner)::rest)) outer))) 1 := by
  intro room
  obtain ⟨_,_,_,other,_⟩ := entryRoom (k := focus mode inner) true rfl room
  change Good (focus mode inner) (_root_.Surface.Expr.mk (.int j) inner) at other
  rcases other with hole | disjoint
  · contradiction
  obtain ⟨d,a,b,hit,eq⟩ := disjoint ⟨rfl,rfl⟩
  have paid := costRoot (d+1) (.mk (.int j) inner) a b hit
  change a.count (pin inner) + 1 ≤ b.count (pin inner) at paid
  change b.count (pin inner) = a.count (pin inner) at eq
  omega

/-- A returned map with a nontrivial prefix needs no lookup law for
its last key or value. Recover both post-states from the body run. -/
theorem lastReturnedEntry {st b a z out : Check.St} {rs : BodyLimits.RequestRoots st}
    {d n : Nat} {c : Cx} {Γ : TyEnv} {raw v : Check.V}
    {x y : SExpr} {pre : List (SExpr × SExpr)} {sp : Span}
    (selected : BodyLimits.roots st = .ok rs)
    (site : BodyStmt.StmtReached rs true (d+4) b []
      (.mk (.map (pre ++ [(x,y)])) sp) n Γ c)
    (probe : (Check.actionCallAt (d+3) (.mk (.map (pre ++ [(x,y)])) sp)).run b = .ok (none,a))
    (visit : BodyExpr.Trace (d+1) a (.mk (.map (pre ++ [(x,y)])) sp)
      (some rs.state) raw z v out) :
    ∃ h s k m t, (pairLoop d pre (firstPair (some rs.state))).run a = .ok (h,s) ∧
      (Check.exprAt d x h.1).run s = .ok (k,m) ∧
      (Check.exprAt d y h.2.1).run m = .ok (t,z) ∧
      BodyStmt.TypeWrite.Survives c m x.sp ∧ BodyStmt.TypeWrite.Survives c z y.sp := by
  obtain ⟨_,_,_,_,loop⟩ := mapPairsRun visit.body
  obtain ⟨h,s,k,m,t,u,prior,left,right,last⟩ := pairVisit pre [] loop
  have both := returnedEntryWrite selected site.path site.checked probe visit prior left right last
  cases last
  exact ⟨h,s,k,m,t,prior,left,right,both⟩

/-- A reached map of plain scalar entries needs no recording
hypothesis or recursive translation at any expression depth. -/
theorem atomicReachedMap {st b mid z : Check.St} {rs : BodyLimits.RequestRoots st}
    {d l n : Nat} {pairs : List (SExpr × SExpr)} {sp : Span} {raw v : Check.V} {w : Option Check.Ty}
    {Φ : FnTyEnv} {Γ : TyEnv} {c : Cx} {τ : Ty}
    (here : BodyExpr.ExprReached rs (d+1) b (.mk (.map pairs) sp) w
      raw mid v z (n+1) Φ Γ c τ)
    (plain : c.wantAtRec c.unit sp = none)
    (scan : BodyLimits.Scanned (l+1) c (n+1) (.value (.mk (.map pairs) sp)))
    (items : ∀ p ∈ pairs, Atomic p.1 ∧ c.wantAtRec c.unit p.1.sp = none ∧
      Atomic p.2 ∧ c.wantAtRec c.unit p.2.sp = none) :
    BodyExpr.Ready (n+1) Φ Γ c (.mk (.map pairs) sp) τ := by
  apply mapLiteralAtVisit here plain scan
  intro _
  intro a t σ ξ r _ _ _ _ i x y pre rest h s k m val u eq _ _ _ _ _
  obtain ⟨kx,px,ky,py⟩ := items (x,y) (by simp [eq])
  constructor
  · exact ⟨fun p => False.elim p,fun _ recur => False.elim (recur kx px)⟩
  · intro acc key _ _
    unfold EntryInput
    split <;> exact ⟨fun p => False.elim p,fun _ recur => False.elim (recur ky py)⟩

/-- An inferred map can occur at any expression depth. Extract the
actual entry checks and both surviving writes at an arbitrary
position without an expected map type or statement boundary. -/
theorem inferredMapEntries {st b mid z : Check.St} {rs : BodyLimits.RequestRoots st}
    {d n : Nat} {pre rest : List (SExpr × SExpr)} {x y : SExpr} {sp : Span}
    {raw v : Check.V} {Φ : FnTyEnv} {Γ : TyEnv} {c : Cx} {τ : Ty}
    (here : BodyExpr.ExprReached rs (d+1) b (.mk (.map (pre ++ (x,y)::rest)) sp)
      none raw mid v z n Φ Γ c τ) :
    ∃ h s k m t u, (pairLoop d pre (firstPair none)).run b = .ok (h,s) ∧
      (Check.exprAt d x h.1).run s = .ok (k,m) ∧
      (Check.exprAt d y h.2.1).run m = .ok (t,u) ∧
      BodyStmt.TypeWrite.Survives c m x.sp ∧ BodyStmt.TypeWrite.Survives c u y.sp := by
  obtain ⟨_,_,_,_,loop⟩ := mapPairsRun here.body
  obtain ⟨_,_,_,_,_,_,prior,left,right,_⟩ := pairVisit pre rest loop
  exact ⟨_,_,_,_,_,_,prior,left,right,entryWritesAtVisit here prior left right⟩

open BodyHistory.Slots in
/-- The pivot may be checked first but cannot borrow a different
element's occurrence. Equal integers still require disjoint spans. -/
theorem sharedElementSpan {rest : List SExpr} {inner outer : Span}
    (mode : Mode) (n : Nat) (i : Int) :
    ¬ Room inner (BodyLimits.Occurrence.visit (n+1) (.expr (.mk (.set
      (.mk (.int i) inner :: .mk (.int i) inner :: rest)) outer))) 1 := by
  intro room
  have other := (elementRoom (k := focus mode inner) (i := 1)
    (x := .mk (.int i) inner) rfl rfl room).2.2 0 (by simp) (by decide)
  change Good (focus mode inner) (_root_.Surface.Expr.mk (.int i) inner) at other
  rcases other with hole | disjoint
  · contradiction
  obtain ⟨d,a,b,hit,eq⟩ := disjoint ⟨rfl,rfl⟩
  have paid := costRoot (d+1) (.mk (.int i) inner) a b hit
  change a.count (pin inner) + 1 ≤ b.count (pin inner) at paid
  change b.count (pin inner) = a.count (pin inner) at eq
  omega

/-- The actual element check and its inside-value certificate
refer to the same post-state, whichever visit supplied the value. -/
theorem indexedSetWrite {d i : Nat} {xs : List SExpr} {x : SExpr} {sp : Span}
    {b mid z : Check.St} {w : Option Check.Ty} {raw v : Check.V}
    (visit : BodyExpr.Trace (d+2) b (.mk (.set xs) sp) w raw mid v z)
    (hit : xs[i]? = some x) :
    ∃ a t q post, (Check.exprAt d x t).run a = .ok (q,post) ∧
      BodyLayout.InsideValue b z (.mk (.set xs) sp) x post := by
  have items : xs ≠ [] := by rintro rfl; contradiction
  obtain ⟨_,_,run,_⟩ := nonemptySetRun items visit.body
  obtain ⟨_,_,_,init,loop,_⟩ := setLoopRun run
  obtain ⟨_,_,_,_,_,_,order,_,prior,check,last⟩ := elementVisit hit init loop
  have inside := setElementInside visit hit init loop order prior check last
  cases check with
  | reused pivot _ _ read =>
    simp only [elementPost,pivot,Option.map_some,↓reduceIte] at inside
    exact ⟨_,_,_,_,read,inside⟩
  | fresh diff read =>
    have neq : ∀ p : Pivot, (∀ j a, p = some (j,a) → j ≠ i) → p.map Prod.fst ≠ some i := by
      rintro p ne h
      obtain ⟨⟨j,y⟩,found,rfl⟩ := Option.map_eq_some_iff.mp h
      exact ne j y found rfl
    rw [elementPost,ite_eq_right (neq _ diff)] at inside
    exact ⟨_,_,_,_,read,inside⟩

/-- Every reached set of plain scalar literals discharges its
element obligations, including any pivot selected out of order. -/
theorem atomicSetElements {st b mid z : Check.St} {rs : BodyLimits.RequestRoots st}
    {d l n : Nat} {xs : List SExpr} {sp : Span} {raw v : Check.V} {w : Option Check.Ty}
    {Φ : FnTyEnv} {Γ : TyEnv} {c : Cx} {τ : Ty}
    (here : BodyExpr.ExprReached rs (d+2) b (.mk (.set xs) sp) w raw mid v z (n+1) Φ Γ c τ)
    (items : ∀ x ∈ xs, Atomic x ∧ c.wantAtRec c.unit x.sp = none) :
    SetChildren st d l n Φ Γ c b mid xs w raw := by
  apply setChildrenAtVisit here
  intro vs t σ p s r _ _ _ _ _ _ i x pre rest h a val u hit _ _ _ _ _
  obtain ⟨leaf,fresh⟩ := items x (List.mem_of_getElem? hit)
  exact ⟨fun p => False.elim p,fun _ recur => False.elim (recur leaf fresh)⟩

/-- Plain integer and Boolean elements require no child translation
or survival hypothesis at any expression depth. The checker is free
to infer a pivot or use an expected element type. -/
theorem atomicReachedSet {st b mid z : Check.St} {rs : BodyLimits.RequestRoots st}
    {d l n : Nat} {xs : List SExpr} {sp : Span} {raw v : Check.V} {w : Option Check.Ty}
    {Φ : FnTyEnv} {Γ : TyEnv} {c : Cx} {τ : Ty}
    (here : BodyExpr.ExprReached rs (d+2) b (.mk (.set xs) sp) w raw mid v z (n+1) Φ Γ c τ)
    (plain : c.wantAtRec c.unit sp = none)
    (scan : BodyLimits.Scanned (l+1) c (n+1) (.value (.mk (.set xs) sp)))
    (items : ∀ x ∈ xs, Atomic x ∧ c.wantAtRec c.unit x.sp = none) :
    BodyExpr.Ready (n+1) Φ Γ c (.mk (.set xs) sp) τ := by
  apply setAtTrace rfl here.toTrace here.recording here.finalState here.layout plain
    (layoutAtUse here.useBody) scan
  intro j eq _
  cases Nat.succ.inj eq
  exact atomicSetElements here items

/-- Empty braces accept the probe hint at the checker body. The
integer result cannot take the fixed-width shortcut. -/
theorem emptyIntProbe (b : Check.St) (pos : Span) (d : Nat) :
    (Check.exprBodyAt (d+1) (.mk (.set []) pos) (some .int)).run b =
      .ok ({ ty := .int },b) ∧ Check.isBv .int = false := by
  rw [Check.exprBodyAt.eq_def]
  exact ⟨rfl,rfl⟩

/-- Braces checked against a map type use the set syntax and preserve
the intrinsic exit, even for nested key and value types. -/
theorem emptyMapExit {d : Nat} {sp : Span} {before mid z : Check.St}
    {raw v : Check.V} {k t : Check.Ty}
    (visit : BodyExpr.Trace (d+1) before (.mk (.set []) sp) (some (.map k t)) raw mid v z) :
    (Check.exprInnerAt (d+2) (.mk (.set []) sp) (some (.map k t))).run before = .ok (raw,z) :=
  unchangedExit visit (setNoCoerce visit.body)

/-- An expected map, even with nested types, leaves all previously
absent operand destinations absent through the whole visit. -/
theorem expectedMapWithoutDestination {c : Cx} {d : Nat} {sp pos : Span}
    {before mid z : Check.St} {raw v : Check.V} {pairs : List (SExpr × SExpr)}
    {k t : Check.Ty}
    (visit : BodyExpr.Trace (d+1) before (.mk (.map pairs) sp) (some (.map k t)) raw mid v z)
    (atoms : ∀ p ∈ pairs, Atomic p.1 ∧ Atomic p.2)
    (fresh : ({ c with st := before } : Cx).wantAtRec c.unit pos = none) :
    ({ c with st := z } : Cx).wantAtRec c.unit pos = none := by
  obtain ⟨ordinary,mono⟩ := atomicMapTables visit atoms
  simpa only [Cx.wantAtRec,ordinary,mono] using fresh

/-- A missing instance key alone does not establish absence. An
ordinary destination from before a set visit remains visible. -/
theorem setKeepsFallback {c : Cx} {d : Nat} {sp pos : Span}
    {before mid z : Check.St} {raw v : Check.V} {xs : List SExpr}
    {w : Option Check.Ty} {t : Check.Ty}
    (visit : BodyExpr.Trace (d+1) before (.mk (.set xs) sp) w raw mid v z)
    (atoms : ∀ x ∈ xs, Atomic x)
    (miss : before.monoWant.get? (c.key,c.unit,pos.lo,pos.hi) = none)
    (fallback : before.wantAt.get? (c.unit,pos.lo,pos.hi) = some t) :
    ({ c with st := z } : Cx).wantAtRec c.unit pos = some t := by
  obtain ⟨ordinary,mono⟩ := atomicSetTables visit atoms
  change (z.monoWant.get? _).orElse (fun _ => z.wantAt.get? _) = some t
  rw [ordinary,mono,miss,fallback]
  rfl

/-- A Boolean set used as a map value needs only its own saved
type and ordinary reads. The argument is paid for by the parent
scan, even when the actual key selects a guarded update. -/
theorem booleanSetEntry {d l n : Nat} {Φ : FnTyEnv} {Γ : TyEnv} {c : Cx} {kt vt : Ty}
    {b z : Check.St} {v : Check.V} {w : Option Check.Ty} {xs : List SExpr} {sp : Span}
    (acc : Tm Φ Γ (.map kt vt)) (key : Tm Φ Γ kt)
    (op : LiteralOperand (d+3) (l+1) (n+2) c b (.mk (.set xs) sp) w v z vt)
    (plain : c.wantAtRec c.unit sp = none) (keep : BodyStmt.TypeWrite.Survives c z sp)
    (items : ∀ x ∈ xs, (∃ q, x.k = .bool q) ∧ c.wantAtRec c.unit x.sp = none) :
    EntryValue (n+2) c acc key (.mk (.set xs) sp) := by
  apply op.entry
  unfold EntryInput
  split
  · refine ⟨by intro _ lit; contradiction,fun _ _ _ => ?_⟩
    exact op.setChild rfl plain keep fun _ _ _ _ _ _ => booleanSetChildren items
  · refine ⟨by intro _ lit; contradiction,fun _ _ _ => ?_⟩
    exact op.setChild rfl plain keep fun _ _ _ _ _ _ => booleanSetChildren (c := c.deeper) items

/-- A nested map of Boolean pairs needs no recursive translation
hypothesis even if both levels select the guarded branch. The inner
entries still use the original scanner's budgets. -/
theorem booleanMapEntry {d l n : Nat} {Φ : FnTyEnv} {Γ : TyEnv} {c : Cx} {kt vt : Ty}
    {b z : Check.St} {v : Check.V} {w : Option Check.Ty} {pairs : List (SExpr × SExpr)} {sp : Span}
    (acc : Tm Φ Γ (.map kt vt)) (key : Tm Φ Γ kt)
    (op : LiteralOperand (d+3) (l+1) (n+2) c b (.mk (.map pairs) sp) w v z vt)
    (plain : c.wantAtRec c.unit sp = none) (keep : BodyStmt.TypeWrite.Survives c z sp)
    (items : ∀ p ∈ pairs, (∃ q, p.1.k = .bool q) ∧ c.wantAtRec c.unit p.1.sp = none ∧
      (∃ r, p.2.k = .bool r) ∧ c.wantAtRec c.unit p.2.sp = none) :
    EntryValue (n+2) c acc key (.mk (.map pairs) sp) := by
  have inner {Δ : TyEnv} {target : Cx} (same : BodyStmt.caller target = BodyStmt.caller c) :
      ChildValue (n+1) Φ Δ target vt (.mk (.map pairs) sp) := by
    apply op.mapChild (literalSourceOfCaller same) plain keep
    intro raw after trace a t σ ξ r _ _ _ _ i x y pre rest h s k m val u eq _ _ _ _ _
    obtain ⟨⟨q,kx⟩,px,⟨j,ky⟩,py⟩ := items (x,y) (by simp [eq])
    have read (pos : Span) : target.wantAtRec target.unit pos = c.wantAtRec c.unit pos := by
      change (BodyStmt.caller target).wantAtRec (BodyStmt.caller target).unit pos =
        (BodyStmt.caller c).wantAtRec (BodyStmt.caller c).unit pos
      rw [same]
    have lhs := (read x.sp).trans px
    have rhs := (read y.sp).trans py
    cases x
    cases y
    cases kx
    cases ky
    constructor
    · exact ⟨by intro _ lit; contradiction, fun _ recur => False.elim (recur .boolean lhs)⟩
    · intro prior key _ _
      unfold EntryInput
      split <;> exact ⟨by intro _ lit; contradiction, fun _ recur => False.elim (recur .boolean rhs)⟩
  apply op.entry
  unfold EntryInput
  split <;> exact ⟨by intro _ lit; contradiction,fun _ _ _ => inner rfl⟩

/-- Select a set element inside the value of an arbitrary map entry.
Its post-state comes from the actual element check, even for a reused
pivot. No operand survival hypothesis is needed. -/
theorem setEntryElementWrite {st b mid z : Check.St} {rs : BodyLimits.RequestRoots st}
    {d n i : Nat} {pre rest : List (SExpr × SExpr)} {key x : SExpr} {xs : List SExpr}
    {sp inner : Span} {raw v : Check.V} {w : Option Check.Ty}
    {Φ : FnTyEnv} {Γ : TyEnv} {c : Cx} {τ : Ty}
    (here : BodyExpr.BodyUse rs (d+5) b
      (.mk (.map (pre ++ (key,.mk (.set xs) inner)::rest)) sp) w raw mid v z n Φ Γ c τ)
    (hit : xs[i]? = some x) :
    ∃ a target q post, (Check.exprAt d x target).run a = .ok (q,post) ∧
      BodyStmt.TypeWrite.Survives c post x.sp := by
  have here := mapReached here
  obtain ⟨_,_,_,_,loop⟩ := mapPairsRun here.body
  obtain ⟨_,_,_,_,_,_,prior,left,right,last⟩ := pairVisit pre rest loop
  obtain ⟨j,r,u,same,visit⟩ := BodyExpr.traceExpr right
  have eq : j = d+2 := by omega
  subst j
  obtain ⟨_,_,_,_,read,inside⟩ := indexedSetWrite visit hit
  exact ⟨_,_,_,_,read,mapInsideAtVisit here
    (mapEntryInside false here.toTrace prior left right last inside)⟩

/-- A map checked at any set index preserves each key write, even
when type inference visits the map before the set loop. -/
theorem mapInSetWrite {st b mid z : Check.St} {rs : BodyLimits.RequestRoots st}
    {d n i : Nat} {pre rest : List (SExpr × SExpr)} {key value : SExpr} {xs : List SExpr}
    {sp inner : Span} {raw v : Check.V} {w : Option Check.Ty}
    {Φ : FnTyEnv} {Γ : TyEnv} {c : Cx} {τ : Ty}
    (here : BodyExpr.BodyUse rs (d+5) b (.mk (.set xs) sp) w raw mid v z n Φ Γ c τ)
    (hit : xs[i]? = some (.mk (.map (pre ++ (key,value)::rest)) inner)) :
    ∃ a target q post, (Check.exprAt d key target).run a = .ok (q,post) ∧
      BodyStmt.TypeWrite.Survives c post key.sp := by
  have here := setReached here
  let entry : SExpr := .mk (.map (pre ++ (key,value)::rest)) inner
  have innerWrite {a t m u} (run : (Check.exprAt (d+3) entry t).run a = .ok (m,u)) :
      ∃ s want q post, (Check.exprAt d key want).run s = .ok (q,post) ∧
        BodyLayout.InsideValue a u entry key post := by
    obtain ⟨j,_,_,same,visit⟩ := BodyExpr.traceExpr run
    have eq : j = d+1 := by omega
    subst j
    obtain ⟨_,_,_,_,loop⟩ := mapPairsRun visit.body
    obtain ⟨_,_,_,_,_,_,prior,left,right,last⟩ := pairVisit pre rest loop
    exact ⟨_,_,_,_,left,mapEntryInside true visit prior left right last (.here left)⟩
  have items : xs ≠ [] := by rintro rfl; contradiction
  obtain ⟨_,_,run,_⟩ := nonemptySetRun items here.body
  obtain ⟨_,_,_,init,loop,_⟩ := setLoopRun run
  obtain ⟨_,_,_,_,_,_,order,_,prior,check,last⟩ := elementVisit hit init loop
  cases check with
  | reused pivot skip find read =>
    obtain ⟨_,_,_,_,call,site⟩ := innerWrite read
    exact ⟨_,_,_,_,call,setInsideAtVisit here
      (setDescendantInside here.toTrace hit init loop order prior
        (.reused pivot skip find ⟨read,site⟩) last)⟩
  | fresh diff read =>
    obtain ⟨_,_,_,_,call,site⟩ := innerWrite read
    exact ⟨_,_,_,_,call,setInsideAtVisit here
      (setDescendantInside here.toTrace hit init loop order prior
        (.fresh diff ⟨read,site⟩) last)⟩

/-- One map visit supplies every nested write, even inside set-valued
entries. No child snapshot is supplied by the caller. -/
theorem nestedMapWrites {st b mid z : Check.St} {rs : BodyLimits.RequestRoots st}
    {d n : Nat} {pairs : List (SExpr × SExpr)} {sp : Span}
    {raw v : Check.V} {w : Option Check.Ty} {Φ : FnTyEnv} {Γ : TyEnv} {c : Cx} {τ : Ty}
    (here : BodyExpr.ExprReached rs (d+1) b (.mk (.map pairs) sp) w raw mid v z n Φ Γ c τ)
    (tree : LiteralTree (fun _ => True) (.mk (.map pairs) sp)) :
    LiteralTree (fun site => ∃ post, BodyStmt.TypeWrite.Survives c post site) (.mk (.map pairs) sp) := by
  obtain ⟨_,_,_,run⟩ := here.continuation
  exact tree.observe run fun child _ => ⟨_,mapInsideAtVisit here child⟩

/-- This singleton map starts with an empty accumulator, so its only
entry takes the direct branch. The reached map supplies the set's
saved type and the element writes needed for integer scans. -/
theorem nestedReachedMap {st b mid z : Check.St} {rs : BodyLimits.RequestRoots st}
    {d n : Nat} {xs : List SExpr} {q : Bool} {sp key inner : Span}
    {raw v : Check.V} {w : Option Check.Ty}
    {Φ : FnTyEnv} {Γ : TyEnv} {c : Cx} {τ : Ty}
    (here : BodyExpr.BodyUse rs d b
      (.mk (.map [(.mk (.bool q) key,.mk (.set xs) inner)]) sp) w raw mid v z n Φ Γ c τ)
    (scan : BodyExpr.VisitScan c n
      (.mk (.map [(.mk (.bool q) key,.mk (.set xs) inner)]) sp))
    (outer : c.wantAtRec c.unit sp = none)
    (left : c.wantAtRec c.unit key = none)
    (right : c.wantAtRec c.unit inner = none)
    (items : ∀ x ∈ xs, (∃ i, x.k = .int i) ∧ c.wantAtRec c.unit x.sp = none) :
    BodyExpr.Ready n Φ Γ c (.mk (.map [(.mk (.bool q) key,.mk (.set xs) inner)]) sp) τ := by
  refine LiteralTree.collectionAtUse (.map outer ?_ ?_) (by intro leaf; cases leaf) here scan
  · intro p mem
    obtain rfl := List.mem_singleton.mp mem
    exact .atom .boolean left
  · intro p mem
    obtain rfl := List.mem_singleton.mp mem
    refine .set right ?_
    intro x hx
    obtain ⟨⟨i,kind⟩,plain⟩ := items x hx
    cases x
    cases kind
    exact .atom .integer plain

/-- An expected check of a set must visit its value, even when
an element is a nested collection. No separate fuel bound is needed. -/
theorem expectedSetTree {st b mid z : Check.St} {rs : BodyLimits.RequestRoots st}
    {d j n : Nat} {xs : List SExpr} {sp : Span} {raw v : Check.V} {w : Option Check.Ty}
    {Φ : FnTyEnv} {Γ : TyEnv} {c : Cx} {τ : Ty}
    (here : BodyExpr.BodyUse rs d b (.mk (.set xs) sp) w raw mid v z n Φ Γ c τ)
    (scan : BodyLimits.AtTypeScan j c (n+1) (.mk (.set xs) sp))
    (plain : c.wantAtRec c.unit sp = none)
    (items : ∀ x ∈ xs, LiteralTree (fun pos => c.wantAtRec c.unit pos = none) x) :
    BodyExpr.Ready n Φ Γ c (.mk (.set xs) sp) τ :=
  LiteralTree.collectionAtUse (.set plain items) (by intro leaf; cases leaf) here
    (.expected scan (by intro literal; cases literal))

/-- The two sum-domain translations share one checked set. The second
uses the recursive function environment and the deeper temporary scope. -/
theorem sumSetTranslations {st b mid z : Check.St} {rs : BodyLimits.RequestRoots st}
    {d j n : Nat} {xs : List SExpr} {sp : Span} {raw v : Check.V} {t : Check.Ty}
    {Φ : FnTyEnv} {Γ : TyEnv} {c : Cx} {σ τ : Ty}
    (here : BodyExpr.BodyUse rs (d+1) b (.mk (.set xs) sp) none raw mid v z n Φ Γ c τ)
    (kind : v.ty = .set t) (layout : Front.lay c.st Front.layDepth t = some σ)
    (scan : BodyLimits.Scanned j c n (.value (.mk (.set xs) sp)))
    (tree : LiteralTree (fun pos => c.wantAtRec c.unit pos = none) (.mk (.set xs) sp)) :
    (∃ a, tr n Φ Γ c (.mk (.set xs) sp) = .ok ⟨.set σ,a⟩) ∧
    (∃ a, tr n (Φ.extend (c.temp "sum") (.pair .int (.set σ)) .int) Γ c.deeper
      (.mk (.set xs) sp) = .ok ⟨.set σ,a⟩) := by
  have visit := setReached here
  obtain ⟨_,_,_,checked⟩ := visit.continuation
  have saved : WritesInside c b z (.mk (.set xs) sp) := fun site => setInsideAtVisit visit site
  have both (Ω : FnTyEnv) (target : Cx) (same : BodyStmt.caller target = BodyStmt.caller c) :
      DomainIH j (d+4) n Ω Γ c target b z (.in_ (.mk (.set xs) sp)) t :=
    DomainIH.literalSet tree (literalSourceOfCaller same) here.recording saved
  exact ⟨both Φ c rfl σ layout _ _ rfl checked kind scan,
    both _ c.deeper rfl σ layout _ _ rfl checked kind scan⟩

/-- At any depth a plain singleton integer set needs a recursive
translation exactly when its child has a recorded destination. -/
theorem singletonChildObligation {c : Cx} {outer inner : Span} {i : Int}
    (plain : c.wantAtRec c.unit outer = none) :
    NeedsTranslation c (.mk (.set [.mk (.int i) inner]) outer) ↔
      c.wantAtRec c.unit inner ≠ none := by
  constructor
  · intro missing read
    apply missing
    refine .set plain ?_
    intro x mem
    obtain rfl := List.mem_singleton.mp mem
    exact .atom .integer read
  · intro recorded tree
    cases tree with
    | atom leaf _ => cases leaf
    | set _ items =>
      have item := items _ (List.mem_singleton_self _)
      cases item with
      | atom _ read => exact recorded read

/-- A receiver is a genuine child even if the collection needs no
coercion and no earlier write can be lost. -/
theorem receiverChildObligation {c : Cx} {outer inner : Span} :
    NeedsTranslation c (.mk (.set [.mk .selfValue inner]) outer) := by
  intro tree
  cases tree with
  | atom leaf _ => cases leaf
  | set _ items =>
    have item := items _ (List.mem_singleton_self _)
    cases item with
    | atom leaf _ => cases leaf

/-- Empty braces can defer the decision through an enclosing set.
A later nested Boolean supplies a pivot. Without it the search ends
without choosing any element. Both paths retain the original state. -/
theorem deferredPivot (b : Check.St) (outer inner leaf : Span) :
    let empty : SExpr := .mk (.set [.mk (.set []) inner]) outer
    let ready : SExpr := .mk (.set [.mk (.set [.mk (.bool true) leaf]) inner]) outer
    (findPivot [empty,ready]).run b = .ok (some 1,b) ∧
      (findPivot [empty]).run b = .ok (none,b) := by
  exact ⟨rfl,rfl⟩

/-- A fixed-width probe with a singleton integer domain uses its
intrinsic recording. An unrelated ordinary destination at the set
element remains visible on a miss in the caller's instance table. -/
theorem suffixProbeFallback {b mid z : Check.St} {d : Nat} {w : Option Check.Ty}
    {sp probe domain item : Span} {raw v : Check.V} {i : Int} {c : Cx} {t : Check.Ty}
    (visit : BodyExpr.Trace (d+2) b
      (.mk (.binary .in_ (.mk (.bitVec "1u8") probe)
        (.mk (.set [.mk (.int i) item]) domain)) sp) w raw mid v z)
    (miss : b.monoWant.get? (c.key,c.unit,item.lo,item.hi) = none)
    (prior : b.wantAt.get? (c.unit,item.lo,item.hi) = some t) :
    ({ c with st := z } : Cx).wantAtRec c.unit item = some t := by
  have tree : LiteralTree (fun _ => True) (.mk (.set [.mk (.int i) item]) domain) := by
    refine .set trivial ?_
    intro x mem
    obtain rfl := List.mem_singleton.mp mem
    exact .atom .integer trivial
  obtain ⟨ordinary,mono⟩ := membershipTables visit (.inr ⟨_,_,rfl⟩) tree
  change (z.monoWant.get? _).orElse (fun _ => z.wantAt.get? _) = some t
  rw [ordinary,mono,miss,prior]
  rfl

/-- A reached membership can use the intrinsic write of a fixed-width
probe even though the literal-set path skips its expected check. -/
theorem guardProbeWrite {st b a mid z : Check.St} {rs : BodyLimits.RequestRoots st}
    {d n : Nat} {sp : Span} {l r : SExpr} {raw v x y : Check.V}
    {Φ : FnTyEnv} {Γ : TyEnv} {c : Cx}
    (here : BodyExpr.ExprReached rs (d+2) b (.mk (.binary .in_ l r) sp)
      (some .bool) raw mid v z n Φ Γ c .bool)
    (first : (Check.exprInnerAt d l (some .int)).run b = .ok (x,a))
    (bits : Check.isBv x.ty = true)
    (last : (Check.exprAt d r (some (.set x.ty))).run a = .ok (y,mid)) :
    BodyStmt.TypeWrite.Survives c a l.sp := by
  have ty : BodyHistory.Index.Good (BodyHistory.Index.extent a) x.ty := by
    generalize x.ty = t at bits ⊢
    cases t <;> try contradiction
    exact BodyHistory.Index.Nominal.scalar (by trivial)
  have pair : BodyLayout.Operand.Pair l r (.mk (.binary .in_ l r) sp) := .binary
  obtain ⟨site,proper⟩ := pair.left (.intrinsic first) (BodyLayout.Operand.interval last
    (BodyHistory.Index.Good.some (BodyHistory.Index.Nominal.set ty)))
  obtain ⟨_,_,_,run⟩ := here.continuation
  exact membershipInsideAtVisit here
    (BodyLayout.Operand.wrap ⟨_,.inl run⟩ here.body site proper)

/-- At arbitrary nesting depth the committed range endpoint writes and
the ordinary integer branch follow without a recording premise. -/
theorem rangeGuardRecordings {st b mid z : Check.St} {rs : BodyLimits.RequestRoots st}
    {d n : Nat} {sp pos : Span} {l lo hi : SExpr} {inc : Bool} {raw v : Check.V}
    {Φ : FnTyEnv} {Γ : TyEnv} {c : Cx}
    (here : BodyExpr.ExprReached rs (d+2) b
      (.mk (.binary .in_ l (.mk (.range lo hi inc) pos)) sp)
      (some .bool) raw mid v z n Φ Γ c .bool) :
    ∃ range : RangeVisit d b mid l lo hi inc pos,
      BodyStmt.TypeWrite.Survives c range.u lo.sp ∧
      BodyStmt.TypeWrite.Survives c range.z hi.sp ∧
      (bvAt c l.sp <|> bvAt c pos) = none := by
  have body := here.body
  rw [Check.exprBodyAt.eq_def] at body
  simp only [_root_.Surface.Expr.k] at body
  obtain ⟨range⟩ := rangeVisit (probeRun body).2
  obtain ⟨lhs,rhs⟩ := range.writes here.toTrace
    (membershipInsideAtVisit here)
  obtain ⟨lower,upper⟩ := range.endpoints rhs
  exact ⟨range,lower (.here range.lower),upper (.here range.upper),
    range.noBits here.recording (rhs (.here range.right)) lhs⟩

/-- Given plain literal lookups, the parent supplies write survival.
Each integer argument has at least two units of translation fuel. -/
theorem plainRangeGuard {st b mid z : Check.St} {rs : BodyLimits.RequestRoots st}
    {d j n : Nat} {sp pos : Span} {l lo hi : SExpr} {inc : Bool} {raw v : Check.V}
    {Φ : FnTyEnv} {Γ : TyEnv} {c : Cx}
    (here : BodyExpr.ExprReached rs (d+2) b
      (.mk (.binary .in_ l (.mk (.range lo hi inc) pos)) sp)
      (some .bool) raw mid v z (n+4) Φ Γ c .bool)
    (plain : c.wantAtRec c.unit sp = none)
    (lhs : PlainEndpoint c l) (lower : PlainEndpoint c lo) (upper : PlainEndpoint c hi)
    (scan : BodyLimits.Scanned (j+1) c (n+4)
      (.value (.mk (.binary .in_ l (.mk (.range lo hi inc) pos)) sp))) :
    BodyExpr.Ready (n+4) Φ Γ c (.mk (.binary .in_ l (.mk (.range lo hi inc) pos)) sp) .bool := by
  apply scannedMembership here plain scan
  intro i eq _
  cases Nat.succ.inj eq
  apply probeChildrenAtVisit here
  intro range
  exact ⟨fun h => False.elim h,fun h => False.elim h,
    fun _ _ => lhs.term (k := n),fun _ _ => lower.term (k := n),fun _ _ => upper.term (k := n)⟩

/-- A scanned domain with nested literal sets or maps gets its element
layout and value translation from the actual checker order. -/
theorem guardDomainValue {st b mid z m start u : Check.St} {rs : BodyLimits.RequestRoots st}
    {d j n k : Nat} {sp : Span} {l r : SExpr} {raw v x y : Check.V}
    {w target : Option Check.Ty} {t : Check.Ty} {Φ : FnTyEnv} {Γ : TyEnv} {c : Cx}
    (here : BodyExpr.ExprReached rs (d+2) b (.mk (.binary .in_ l r) sp)
      w raw mid v z n Φ Γ c .bool)
    (order : ProbeOrder d b l r mid x m t start target y u)
    (tree : LiteralTree (fun pos => c.wantAtRec c.unit pos = none) r)
    (scan : BodyLimits.Scanned j c k (.value r)) :
    ∃ σ, Front.lay c.st Front.layDepth x.ty = some σ ∧
      BodyExpr.Ready k Φ Γ c r (.set σ) := by
  obtain ⟨_,keep⟩ := order.writes here.toTrace
    (membershipInsideAtVisit here)
  obtain ⟨σ,left,right⟩ := order.layouts here.recording (keep (.here order.right)) (.inl scan)
  exact ⟨σ,left,tree.ready order.right (order.rightRecord here.recording) right keep scan⟩

/-- A membership with a plain set tree needs only the residual
translation of the probe in either scanner branch. -/
theorem setGuardReady {st b mid z : Check.St} {rs : BodyLimits.RequestRoots st}
    {d j n : Nat} {sp pos : Span} {l : SExpr} {xs : List SExpr} {raw v : Check.V}
    {Φ : FnTyEnv} {Γ : TyEnv} {c : Cx}
    (here : BodyExpr.ExprReached rs (d+2) b (.mk (.binary .in_ l (.mk (.set xs) pos)) sp)
      (some .bool) raw mid v z (n+2) Φ Γ c .bool)
    (plain : c.wantAtRec c.unit sp = none)
    (tree : LiteralTree (fun s => c.wantAtRec c.unit s = none) (.mk (.set xs) pos))
    (scan : BodyLimits.Scanned (j+1) c (n+2)
      (.value (.mk (.binary .in_ l (.mk (.set xs) pos)) sp)))
    (probe : ∀ x m t start expected y u σ,
      ProbeOrder d b l (.mk (.set xs) pos) mid x m t start expected y u →
      Front.lay c.st Front.layDepth x.ty = some σ → NeedsTranslation c l →
      BodyLimits.AtTypeScan j c n l →
      ¬ BodyExpr.BVLiteral σ l → ∃ a, trAt n Φ Γ c σ l = .ok a) :
    BodyExpr.Ready (n+2) Φ Γ c (.mk (.binary .in_ l (.mk (.set xs) pos)) sp) .bool := by
  have complete : ¬ NeedsTranslation c (.mk (.set xs) pos) :=
    fun h => h tree
  apply scannedMembership here plain scan
  intro i eq _
  cases Nat.succ.inj eq
  apply probeChildrenAtVisit here
  intro x m t start expected y u order
  refine ⟨fun h => False.elim h,?_⟩
  split
  · exact ⟨fun h => False.elim h,probe _ _ _ _ _ _ _ _ order,
      fun _ need => False.elim (complete need)⟩
  · intro σ layout _
    obtain ⟨keep,_⟩ := order.writes here.toTrace (membershipInsideAtVisit here)
    obtain ⟨_,read,equal⟩ := (order.probe here.recording).1 keep
    have numeric : BodyExpr.NumericRead c l.sp σ := by
      simp only [BodyExpr.NumericRead,read,Bind.bind,Option.bind,equal,layout]
    exact ⟨fun need lhs => probeArgument lhs (fun _ => numeric)
      (probe _ _ _ _ _ _ _ σ order layout need lhs),fun need => False.elim (complete need)⟩

/-- A plain tree on each side needs neither operand translation
as a hypothesis, even when the probe itself is a collection. -/
theorem literalSetGuardReady {st b mid z : Check.St} {rs : BodyLimits.RequestRoots st}
    {d j n : Nat} {sp pos : Span} {l : SExpr} {xs : List SExpr} {raw v : Check.V}
    {Φ : FnTyEnv} {Γ : TyEnv} {c : Cx}
    {w : Option Check.Ty} {τ : Ty}
    (here : BodyExpr.BodyUse rs (d+2) b (.mk (.binary .in_ l (.mk (.set xs) pos)) sp)
      w raw mid v z (n+2) Φ Γ c τ)
    (plain : c.wantAtRec c.unit sp = none)
    (left : LiteralTree (fun s => c.wantAtRec c.unit s = none) l)
    (tree : LiteralTree (fun s => c.wantAtRec c.unit s = none) (.mk (.set xs) pos))
    (scan : BodyLimits.Scanned (j+1) c (n+2)
      (.value (.mk (.binary .in_ l (.mk (.set xs) pos)) sp))) :
    BodyExpr.Ready (n+2) Φ Γ c (.mk (.binary .in_ l (.mk (.set xs) pos)) sp) τ := by
  apply membershipAtUse here plain scan
  intro i eq _
  cases Nat.succ.inj eq
  exact plainMemberChildren left tree

/-- The upper endpoint can be computed. The probe and lower endpoint
use their own visits, independently of the upper endpoint's syntax. -/
theorem computedUpperGuard {st b mid z : Check.St} {rs : BodyLimits.RequestRoots st}
    {d j n : Nat} {sp pos : Span} {l lo hi : SExpr} {inc : Bool} {raw v : Check.V}
    {Φ : FnTyEnv} {Γ : TyEnv} {c : Cx}
    (here : BodyExpr.ExprReached rs (d+2) b
      (.mk (.binary .in_ l (.mk (.range lo hi inc) pos)) sp)
      (some .bool) raw mid v z (n+2) Φ Γ c .bool)
    (plain : c.wantAtRec c.unit sp = none)
    (lhs : LiteralTree (fun s => c.wantAtRec c.unit s = none) l)
    (lower : LiteralTree (fun s => c.wantAtRec c.unit s = none) lo)
    (scan : BodyLimits.Scanned (j+1) c (n+2)
      (.value (.mk (.binary .in_ l (.mk (.range lo hi inc) pos)) sp)))
    (upper : ∀ _ : RangeVisit d b mid l lo hi inc pos, NeedsTranslation c hi →
      BodyLimits.AtTypeScan j c n hi → ∃ t, trAt n Φ Γ c .int hi = .ok t) :
    BodyExpr.Ready (n+2) Φ Γ c (.mk (.binary .in_ l (.mk (.range lo hi inc) pos)) sp) .bool := by
  apply scannedMembership here plain scan
  intro i eq _
  cases Nat.succ.inj eq
  apply probeChildrenAtVisit here
  intro range
  exact ⟨fun h => False.elim h,fun h => False.elim h,
    fun h => False.elim (h lhs),
    fun h => False.elim (h lower),upper range⟩

/-- From the real value loop, carry a missing destination across a
collection binding, its pattern writes, and a fixed-width membership
return. The lookup can be at any span, including a reused span. -/
theorem literalLetAbsence {b z : Check.St} {d : Nat} {v : Check.V}
    {p : _root_.Surface.Pattern} {value : SExpr} {s sp left right item pos : Span}
    {c : Cx} {i : Int} (plain : b.structLets = false)
    (tree : LiteralTree (fun _ => True) value)
    (run : (BodyStmt.values d (some .bool) [.let_ p none value s]
      (.mk (.binary .in_ (.mk (.bitVec "1u8") left)
        (.mk (.set [.mk (.int i) item]) right)) sp)).run b = .ok (v,z))
    (clear : ({ c with st := b } : Cx).wantAtRec c.unit pos = none) :
    ({ c with st := z } : Cx).wantAtRec c.unit pos = none := by
  have domain : LiteralTree (fun _ => True) (.mk (.set [.mk (.int i) item]) right) := by
    refine .set trivial ?_
    intro x mem
    obtain rfl := List.mem_singleton.mp mem
    exact .atom .integer trivial
  obtain ⟨ordinary,mono⟩ := literalSuffixTables (BodyStmt.valueSuffixes plain run)
    (by
      intro stmt mem
      obtain rfl := List.mem_singleton.mp mem
      exact LiteralCheck.tree tree)
    (.member (.inr ⟨_,_,rfl⟩) domain)
  simpa only [Cx.wantAtRec,ordinary,mono] using clear

/-- Two occurrences of the same guard can precede an arbitrary step.
Preserve the lookup only as far as the input to that step. -/
theorem repeatedGuardLookup {b z : Check.St} {d : Nat} {ret : Check.Ty}
    {l r tail : SExpr} {sp s pos : Span} {c : Cx}
    (plain : b.structLets = false)
    (probe : LiteralTree (fun _ => True) l) (domain : LiteralTree (fun _ => True) r)
    (run : (BodyStmt.steps d ret
      [.require (.mk (.binary .in_ l r) sp) s,.require (.mk (.binary .in_ l r) sp) s]
      tail).run b = .ok ((),z)) :
    ∃ a, (actionHeads d
        [.require (.mk (.binary .in_ l r) sp) s,.require (.mk (.binary .in_ l r) sp) s]).run b =
          .ok ((),a) ∧
      (Check.stepAt d tail ret).run a = .ok ((),z) ∧
      ({ c with st := a } : Cx).wantAtRec c.unit pos =
        ({ c with st := b } : Cx).wantAtRec c.unit pos := by
  obtain ⟨a,loop,last,ordinary,mono⟩ := literalActionPrefix (BodyStmt.actionSuffixes plain run)
    (by
      intro stmt mem
      simp only [List.mem_cons,List.not_mem_nil,or_false,or_self] at mem
      subst stmt
      exact .guard (.member (.inl probe) domain))
  exact ⟨a,loop,last,by simp only [Cx.wantAtRec,ordinary,mono]⟩

/-- A literal membership guard and a literal return need no extra
facts about the checker state after the guard. -/
theorem guardLiteralReturn {b z : Check.St} {d : Nat} {ret : Check.Ty}
    {l r tail : SExpr} {sp s : Span} (plain : b.structLets = false)
    (probe : LiteralTree (fun _ => True) l) (domain : LiteralTree (fun _ => True) r)
    (value : LiteralTree (fun _ => True) tail)
    (run : (BodyStmt.steps d ret [.require (.mk (.binary .in_ l r) sp) s] tail).run b =
      .ok ((),z)) :
    z.wantAt = b.wantAt ∧ z.monoWant = b.monoWant := by
  apply literalActionTables (BodyStmt.actionSuffixes plain run)
  · intro stmt mem
    obtain rfl := List.mem_singleton.mp mem
    exact .guard (.member (.inl probe) domain)
  · exact fun _ _ => .value (.tree value)

/-- A fresh value followed by a draw at the same name changes the
scope twice. Both checks and the subsequent guard preserve the tables. -/
theorem drawAfterBinding {b z : Check.St} {d : Nat} {ret : Check.Ty}
    {x one : _root_.Surface.Ident} {p s a f g h i j : Span} {rhs arg test tail : SExpr}
    (plain : b.structLets = false) (name : one.text = "one_of")
    (value : LiteralCheck rhs) (domain : LiteralTree (fun _ => True) arg)
    (guard : LiteralCheck test) (last : LiteralCheck tail)
    (run : (BodyStmt.steps d ret [
      .let_ (.mk (.path ⟨[x],p⟩) p) none rhs s,
      .let_ (.mk (.path ⟨[x],a⟩) a) none
        (.mk (.call (.mk (.path ⟨[one],f⟩) g) [.mk none arg]) h) i,
      .require test j] tail).run b = .ok ((),z)) :
    z.wantAt = b.wantAt ∧ z.monoWant = b.monoWant := by
  apply literalActionTables (BodyStmt.actionSuffixes plain run) _ (fun _ _ => .value last)
  intro stmt mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact .binding value
  · exact .draw name domain
  · exact .guard guard

/-- The Boolean guard checks a membership result. The integer pattern
in the next guard takes its width from the checked scrutinee. -/
theorem matchingGuardTables {b z : Check.St} {d : Nat} {ret : Check.Ty}
    {l r tail : SExpr} {p s a f g h i : Span} {text : String} {n : Int} {c : Cx}
    (plain : b.structLets = false) (left : LiteralTree (fun _ => True) l)
    (right : LiteralTree (fun _ => True) r) (last : LiteralCheck tail)
    (run : (BodyStmt.steps d ret [
      .requireLet (.mk (.bool true) p) (.mk (.binary .in_ l r) s) a,
      .requireLet (.mk (.int n) f) (.mk (.bitVec text) g) h] tail).run b = .ok ((),z)) :
    ({ c with st := z } : Cx).wantAtRec c.unit i =
      ({ c with st := b } : Cx).wantAtRec c.unit i := by
  obtain ⟨ordinary,mono⟩ := literalActionTables (BodyStmt.actionSuffixes plain run)
    (by
      intro stmt mem
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl | rfl
      · exact .matching .boolean (.member (.inl left) right)
      · exact .matching .integer .bitVec) (fun _ _ => .value last)
  simp only [Cx.wantAtRec,ordinary,mono]

/-- A selected action with a fixed-width guard can use an initial
miss through the end of its committed visit, even on a repeated key. -/
theorem committedGuardAbsence {g : Graph} {model : String} {st b : Check.St}
    {rs : BodyLimits.RequestRoots st} {r : BodyLimits.Root} {c : Cx}
    {p guard probe item domain site : Span} {tail : SExpr} {i : Int}
    (checked : Check.checkModel g model true = .ok st)
    (selected : BodyLimits.roots st = .ok rs)
    (entry : BodyEntry.Entry rs true r b c)
    (body : r.fn.body = .mk [.require
      (.mk (.binary .in_ (.mk (.bitVec "1u8") probe)
        (.mk (.set [.mk (.int i) item]) domain)) guard) site] tail p)
    (last : LiteralCheck tail)
    (early : ({ c with st := b } : Cx).wantAtRec c.unit item = none) :
    ∃ w : BodyHistory.History g model st, ∃ j q v,
      BodyHistory.At w j q ∧ w.visits[j]? = some v ∧ q.key = r.key ∧
      BodyEntry.CommittedEntry st r.key q.start (.graph g model) ∧
      ({ c with st := v.after } : Cx).wantAtRec c.unit item = none := by
  obtain ⟨w,j,q,v,atQ,pos,key,_,first,_,ordinary,mono⟩ :=
    literalEntryTables checked selected entry body (by
      refine ⟨?_,fun _ _ => LiteralReturn.value last⟩
      intro stmt mem
      obtain rfl := List.mem_singleton.mp mem
      refine LiteralStep.guard (.member (.inr ⟨_,_,rfl⟩) (.set trivial ?_))
      intro x hx
      obtain rfl := List.mem_singleton.mp hx
      exact .atom .integer trivial)
  refine ⟨w,j,q,v,atQ,pos,key,first,?_⟩
  simpa only [Cx.wantAtRec,ordinary,mono] using early

/-- A prior ordinary fallback also survives an entire predicate visit.
No absence or emptiness assumption is made about the rest of the tables. -/
theorem predicateVisitFallback {g : Graph} {model : String} {st b : Check.St}
    {rs : BodyLimits.RequestRoots st} {r : BodyLimits.Root} {c : Cx}
    {p pos : Span} {tail : SExpr} {xs : List SStmt} {t : Check.Ty}
    (checked : Check.checkModel g model true = .ok st)
    (selected : BodyLimits.roots st = .ok rs)
    (entry : BodyEntry.Entry rs false r b c)
    (body : r.fn.body = .mk xs tail p)
    (lets : ∀ stmt ∈ xs, LiteralLet stmt) (last : LiteralCheck tail)
    (miss : b.monoWant.get? (c.key,c.unit,pos.lo,pos.hi) = none)
    (prior : b.wantAt.get? (c.unit,pos.lo,pos.hi) = some t) :
    ∃ w : BodyHistory.History g model st, ∃ j q v,
      BodyHistory.At w j q ∧ w.visits[j]? = some v ∧ q.key = r.key ∧
      BodyEntry.CommittedEntry st r.key q.start (.graph g model) ∧
      ({ c with st := v.after } : Cx).wantAtRec c.unit pos = some t := by
  obtain ⟨w,j,q,v,atQ,hit,key,_,first,_,ordinary,mono⟩ :=
    literalEntryTables checked selected entry body (by exact ⟨lets,last⟩)
  refine ⟨w,j,q,v,atQ,hit,key,first,?_⟩
  change (v.after.monoWant.get? _).orElse (fun _ => v.after.wantAt.get? _) = some t
  rw [ordinary,mono,miss,prior]
  rfl

/-- Opening an instance installs its substitution. Neither table
needs a law about named owners for this job. -/
theorem instanceVisitLookup {g : Graph} {model : String} {st b z s : Check.St}
    {w : BodyHistory.History g model st} {j : Nat} {q : BodyHistory.Block}
    {mb : Check.Pending} {xs : List SStmt} {tail : SExpr} {sp pos : Span} {c : Cx}
    (visit : BodyHistory.At w j q)
    (hit : w.visits[j]? = some ⟨.instanceOf mb,b,z⟩)
    (mode : q.sig.action = true) (body : q.item.body = .mk xs tail sp)
    (entered : Check.enter.run q.start = .ok ((),s))
    (heads : ∀ stmt ∈ xs, LiteralStep stmt) (last : LiteralCheck tail) :
    ({ c with st := z } : Cx).wantAtRec c.unit pos =
      ({ c with st := b } : Cx).wantAtRec c.unit pos := by
  have block := visit.position
  rw [hit] at block
  obtain ⟨one,two⟩ := visitStartTables (v := ⟨.instanceOf mb,b,z⟩) block (by trivial)
  obtain ⟨ordinary,mono⟩ := literalVisitTables visit hit (.inl mode) body entered
    (by rw [ite_eq_left mode]; exact ⟨heads,fun _ _ => .value last⟩)
  have first : z.wantAt = b.wantAt := ordinary.trans one
  have second : z.monoWant = b.monoWant := mono.trans two
  simp only [Cx.wantAtRec,first,second]

/-- A free function needs no owner law at entry either. -/
theorem freeVisitStart {u : Nat} {f : _root_.Surface.FnItem} {b z : Check.St}
    {q : BodyHistory.Block}
    (hit : BodyHistory.blockAt ⟨.ordinary u (none,none,f),b,z⟩ = some q) :
    q.start.wantAt = b.wantAt ∧ q.start.monoWant = b.monoWant :=
  visitStartTables hit (by trivial)

/-- At a skipped named method the signature lookup failed before
owner resolution. A missing lookup survives without an owner law. -/
theorem skippedMethodLookup {g : Graph} {model : String} {st b z : Check.St}
    {w : BodyHistory.History g model st} {i unit : Nat}
    {name : _root_.Surface.Ident} {f : _root_.Surface.FnItem}
    {c : Cx} {pos : Span}
    (here : w.visits[i]? = some ⟨.ordinary unit (some name,none,f),b,z⟩)
    (skip : BodyHistory.blockAt ⟨.ordinary unit (some name,none,f),b,z⟩ = none)
    (missing : ({ c with st := b } : Cx).wantAtRec c.unit pos = none) :
    ({ c with st := z } : Cx).wantAtRec c.unit pos = none := by
  obtain ⟨left,right⟩ := scheduledVisitTables here (by
    intro q hit
    rw [skip] at hit
    contradiction)
  have ordinary : z.wantAt = b.wantAt := left
  have mono : z.monoWant = b.monoWant := right
  simpa only [Cx.wantAtRec,ordinary,mono] using missing

/-- If no coercion is present after model lowering, a supported late
queue preserves the plain literal tree used by membership induction. -/
theorem lateTreeReady {g : Graph} {m : String} {st : Check.St}
    {w : BodyHistory.History g m st} (p : BodyHistory.Phases w)
    {c : Cx} {e : SExpr}
    (jobs : ∀ v ∈ p.late, LiteralJob v) (finalState : c.st = st)
    (tree : LiteralTree (fun s => ({ c with st := p.lowered } : Cx).wantAtRec c.unit s = none) e) :
    ¬ NeedsTranslation c e := by
  obtain ⟨ordinary,mono⟩ := lateQueueTables p jobs
  intro need
  apply need
  simpa only [Cx.wantAtRec,finalState,ordinary,mono] using tree

/-- A destination present after lowering is still visible in the final
state, even with no writes from either pending queue. -/
theorem loweringDestination {g : Graph} {m : String} {st : Check.St}
    {w : BodyHistory.History g m st} (p : BodyHistory.Phases w)
    {c : Cx} {pos : Span} {t : Check.Ty}
    (early : ∀ v ∈ p.early, LiteralJob v) (late : ∀ v ∈ p.late, LiteralJob v)
    (miss : ({ c with st := p.beforeEarly } : Cx).wantAtRec c.unit pos = none)
    (hit : ({ c with st := p.lowered } : Cx).wantAtRec c.unit pos = some t) :
    ({ c with st := p.defined } : Cx).wantAtRec c.unit pos = none ∧
      ({ c with st := st } : Cx).wantAtRec c.unit pos = some t := by
  obtain ⟨first,second⟩ := earlyQueueTables p early
  obtain ⟨ordinary,mono⟩ := lateQueueTables p late
  exact ⟨by simpa only [Cx.wantAtRec,first,second] using miss,
    by simpa only [Cx.wantAtRec,ordinary,mono] using hit⟩

/-- For any instance key and span, the lookup just before lowering
agrees with the lookup after declarations. No late job is constrained. -/
theorem directAndEarlyLookup {g : Graph} {m : String} {st : Check.St}
    {w : BodyHistory.History g m st} (p : BodyHistory.Phases w)
    (jobs : ∀ v ∈ p.direct ++ p.early, LiteralJob v) (c : Cx) (pos : Span) :
    ({ c with st := p.defined } : Cx).wantAtRec c.unit pos =
      ({ c with st := p.declared } : Cx).wantAtRec c.unit pos := by
  obtain ⟨direct,early⟩ := List.forall_mem_append.mp jobs
  obtain ⟨first,second⟩ := directVisitTables p direct
  obtain ⟨ordinary,mono⟩ := earlyQueueTables p early
  simp only [Cx.wantAtRec,ordinary,mono,first,second]

open BodyHistory.RecordingFrame in
/-- The ordinary type lookup uses exactly the same recursive tuple
traversal as the destination observer, without any literal certificates. -/
theorem ordinaryTupleLookup {b z : Check.St} {d u : Nat} {sp outer inner : Span}
    {w : Option Check.Ty} {v : Check.V}
    (apart : Apart sp (.mk (.tuple [.mk .selfValue inner]) outer))
    (run : (Check.exprAt d (.mk (.tuple [.mk .selfValue inner]) outer) w).run b = .ok (v,z)) :
    ordinarySlot u sp z = ordinarySlot u sp b := by
  have shape : Direct (fun _ => False) (.mk (.tuple [.mk .selfValue inner]) outer) := by
    apply Direct.tuple
    intro x h
    cases List.mem_singleton.mp h
    exact .receiver
  have walk : Keeps (ordinaryPolicy u sp (fun _ _ => False))
      (Check.exprAt d (.mk (.tuple [.mk .selfValue inner]) outer) w) := by
    refine shape.keeps (sp := sp) (fun bad => False.elim bad) ?_ (.inr fun _ => apart)
    intro a m e raw w ne
    left
    intro eq
    obtain ⟨_,lo,hi⟩ := (Prod.mk.inj eq).imp_right Prod.mk.inj
    exact ne (congr (congrArg Span.mk lo) hi)
  exact ordinaryFrame (walk run) (by intros; contradiction)

section GuardFrame
open BodyHistory.RecordingFrame
private def guardNeedle : SExpr := .mk (.int 3) ⟨2,3⟩
private def guardItems : List SExpr := [.mk (.int 3) ⟨8,9⟩]
private def guardSet : SExpr := .mk (.set guardItems) ⟨7,10⟩
private def guardTest : SStmt := .require (.mk (.binary .in_ guardNeedle guardSet) ⟨2,10⟩) ⟨0,11⟩

/-- Neither operand of this guard needs a translation hypothesis.
The Int receiver can meet Nat after the guard, with either lookup mode. -/
theorem narrowingGuardChildren {b z mid : Check.St} {c : Cx} {j n : Nat}
    {Φ : FnTyEnv} {Γ : TyEnv} (fresh : b.wantAt = ∅ ∧ b.monoWant = ∅)
    (run : (BodyStmt.steps (checkDepth-1) .nat [guardTest] (.mk .selfValue ⟨12,16⟩)).run b =
      .ok ((),z)) :
    ProbeChildren (checkDepth-6) j n Φ Γ {c with st := z} b mid guardNeedle guardSet
      False (NeedsTranslation {c with st := z}) := by
  have outside {s} (apart : Apart s (.mk .selfValue ⟨12,16⟩)) :
      GuardSite {c with st := z} b z (.mk .selfValue ⟨12,16⟩) s :=
    ⟨apart,b,fresh.1,fresh.2,fun _ _ => ⟨.empty,.empty⟩⟩
  refine guardChildren (d := checkDepth-6) (xs := guardItems) (setPos := ⟨7,10⟩)
    (sp := ⟨2,10⟩) (pos := ⟨0,11⟩) (ret := .nat) ?_ ?_ (.receiver (pos := ⟨12,16⟩)) run
  · exact .atom .integer (outside ⟨0,[],[BodyHistory.Slots.pin ⟨12,16⟩],rfl,by decide⟩)
  · refine .set (outside ⟨0,[],[BodyHistory.Slots.pin ⟨12,16⟩],rfl,by decide⟩) ?_
    intro x mem
    cases List.mem_singleton.mp mem
    exact .atom .integer (outside ⟨0,[],[BodyHistory.Slots.pin ⟨12,16⟩],rfl,by decide⟩)

/-- The source premise really fails for a return reusing the probe. -/
theorem overlappingGuardRejected {p : Span} : ¬ Apart p (.mk .selfValue p) := by
  intro apart
  have h : BodyHistory.Slots.Good (localFocus p) (_root_.Surface.Expr.mk .selfValue p) :=
    .inr fun _ => apart
  exact BodyHistory.Slots.Good.span h (by intro eq; cases eq) ⟨rfl,rfl⟩ rfl

end GuardFrame

open BodyHistory.RecordingFrame BodyHistory.Slots in
/-- Formula-shaped return syntax alone cannot force coverage of an
omitted method's body. Only registered formulas need body support. -/
theorem omittedMethodSupport {s : Check.St} {k : Focus} {imp : _root_.Surface.ImplItem}
    {f : _root_.Surface.FnItem} (args : Good k imp.tyArgs) (params : Good k f.params)
    (ret : Good k f.ret) (form : BodyHistory.Pass.formulaClass f ≠ none)
    (overlap : ¬ Good k f.body) (registry : Good k s.callables) :
    SignatureSupport k {imp with items := [f]} ∧ RegisteredBodySupport k s ∧
      ¬ Good k {imp with items := [f]} := by
  refine ⟨⟨args,?_⟩,registeredBodies registry,?_⟩
  · intro g mem
    cases List.mem_singleton.mp mem
    exact ⟨params,ret⟩
  · intro all
    have whole : Good k f := all.2 f List.mem_cons_self
    exact overlap (whole.2.2 form)

section GeneratedFrame
open BodyHistory.RecordingFrame BodyHistory.Slots

/-- A queued method has no obligation to separate its own body
from an ordinary span, even if that body fails the direct test. -/
theorem queuedBodySupport (r : Address) (owner : r.owner = none)
    (mb : Check.Pending) (key : String) :
    Good (⟨r,localMode (.instanceOf mb) key⟩ : Focus) mb.item.body :=
  ordinaryBody owner (by intro gen; contradiction)

/-- Check the same span all the way through the actual receiver
lookup, stamp and conversion. There is no source disjointness input. -/
theorem generatedSameSpan {b z : Check.St} {d : Nat} {sp : Span} {v : Check.V}
    (active : (b.inMono || b.synthetic) = true)
    (run : (Check.exprAt (d+3) (.mk .selfValue sp) (some .nat)).run b = .ok (v,z)) :
    ordinarySlot b.cur sp z = ordinarySlot b.cur sp b ∧
    z.wantAt.get? (b.cur,sp.lo,sp.hi) = b.wantAt.get? (b.cur,sp.lo,sp.hi) := by
  obtain ⟨i,_,_,depth,visit⟩ := BodyExpr.traceExpr run
  cases Nat.succ.inj (Nat.succ.inj depth)
  have body := visit.body
  have present := (BodyExpr.selfRun body).1
  rw [Check.exprBodyAt.eq_def] at body
  simp only [_root_.Surface.Expr.k,StateT.run_bind,StateT.run_get,pure_bind,present] at body
  cases body
  constructor
  · apply ordinaryFrame (check := fun _ _ => False) _ (by intros; contradiction)
    exact complete visit .empty fun _ _ => .inr active
  · obtain ⟨_,inner,meet,_⟩ := visit.continuation
    obtain ⟨mode,_,kept⟩ := specializedStamp visit.body inner active
    rw [(specializedExpected meet mode).2,kept]

theorem directSameSpanRejected {b : Check.St} {sp : Span} {v : Check.V}
    (regular : (b.inMono || b.synthetic) = false) :
    ¬ (ordinaryPolicy b.cur sp (fun _ _ => False)).value b b (.mk .selfValue sp) v (some .nat) := by
  rintro (ne | mode)
  · exact ne rfl
  · rw [regular] at mode
    contradiction

end GeneratedFrame

section RegistrationFrame
open BodyHistory BodyHistory.RecordingFrame BodyHistory.Slots

/-- The protected method may have a formula-shaped return and a
body touching the observed slot. Its omission must be reflected in
the actual list read during declaration, even after earlier headers. -/
theorem omittedHeader {g : Graph} {m : String} {st a s t : Check.St}
    {w : BodyHistory.History g m st} {k : Focus} {f : FnItem} {hs : List Header}
    (p : Phases w) (sig : RecordingFrame.Entries k st) (bodies : FormulaHeaders k st)
    (early : registrationInput.run w.source = .ok ((),a))
    (earlier : Pass.Env a s) (read : Check.fnItems.run s = .ok (hs,t))
    (form : Pass.formulaClass f ≠ none) (touch : ¬ Good (k.home s.cur) f.body) :
    f ∉ hs.map (·.2.2) := by
  obtain ⟨_,_,run,_,_,support⟩ := registration p (headers sig bodies)
  rw [early] at run
  cases run
  have items := ((support.after earlier).read read).1
  intro mem
  obtain ⟨h,listed,rfl⟩ := List.mem_map.mp mem
  exact touch ((items h listed).2.2.2.2 form)

/-- A guard's specialized destination needs no charge against any
ordinary function body when entering the declaration loop. -/
theorem keyedRegistration {st : Check.St} {rs : BodyLimits.RequestRoots st}
    {g : Graph} {m : String} {w : BodyHistory.History g m st} (p : Phases w)
    (selected : BodyLimits.roots st = .ok rs) (c : Cx) (sp : Span) :
    AtRegistration (quiet (wantAddress c sp (some c.key))) w.source st :=
  selectedHeaders (k := quiet (wantAddress c sp (some c.key))) p selected rfl (by intro h; contradiction)

end RegistrationFrame

section ScheduledFrame
open BodyHistory BodyHistory.RecordingFrame BodyHistory.Slots

/-- A queued visit can itself change the observed destination.
Only the two intervals outside that visit must preserve the lookup. -/
theorem queuedDestination {st : Check.St} {rs : BodyLimits.RequestRoots st}
    {g : Graph} {m : String} {w : BodyHistory.History g m st} {v : BodyHistory.Visit}
    {q : BodyHistory.Block} {sp : Span} {ready : Check.St → Prop}
    (p : Phases w) (selected : BodyLimits.roots st = .ok rs)
    (mem : v ∈ w.visits) (hit : blockAt v = some q)
    (cost : Cost sp (bodySites q.item) 1)
    (gaps : Gaps (wantPolicy ⟨home v.job,some q.key,sp,none,none⟩) ready p)
    (jobs : Jobs (wantPolicy ⟨home v.job,some q.key,sp,none,none⟩) ready
      ⟨home v.job,some q.key,sp,none,none⟩ w) (exitReady : ready v.after) :
    let slot := wantSlot ⟨home v.job,some q.key,sp,none,none⟩
    slot v.before = slot w.source ∧ slot p.drained = slot v.after := by
  obtain ⟨⟨_,pre⟩,post⟩ := gaps.chosen jobs selected mem hit cost (.inr rfl) (fun _ => rfl)
  exact ⟨wantFrame pre,wantFrame (post exitReady)⟩

end ScheduledFrame

section VisitFrame
open BodyHistory BodyHistory.RecordingFrame BodyHistory.Slots

/-- Open an instance job at its actual block. At entry the receiver
has the job's key. At return its private destination may differ from
the value seen before entry. Dispatch must leave that new value alone. -/
theorem instanceReturn {v : BodyHistory.Visit} {q : BodyHistory.Block} {sp : Span}
    (run : Completed v) (hit : blockAt v = some q) (instanceJob : Slots.generated v.job = true)
    (h : Active (quiet ⟨home v.job,some q.key,sp,none,none⟩) v.before) :
    let r : Address := ⟨home v.job,some q.key,sp,none,none⟩
    q.start.within = some q.key ∧ q.start.inMono = true ∧
    wantSlot r q.start = wantSlot r v.before ∧
    ∃ z, (checkBlock q.sig q.item).run q.start = .ok ((),z) ∧
      (Active ⟨r,localMode v.job q.key⟩ z → wantSlot r v.after = wantSlot r z) := by
  have ok : Passive (wantPolicy ⟨home v.job,some q.key,sp,none,none⟩) := by
    intro f same _ s x t done
    cases done; exact (same s).2
  have resolved : OwnerInput (wantPolicy ⟨home v.job,some q.key,sp,none,none⟩)
      ⟨home v.job,some q.key,sp,none,none⟩ v.job := by
    cases eq : v.job
    · rw [eq] at instanceJob; contradiction
    · trivial
  obtain ⟨start,pre,z,body,resume⟩ := openVisit ok resolved run h hit
  exact ⟨(congrArg Mode.within start.mode).trans (modeKey _ _),
    (congrArg Mode.instance_ start.mode).trans ((modeGen _ _).trans instanceJob),
    wantFrame pre,z,body,fun exit => wantFrame (resume exit).2⟩

end VisitFrame

section PassFrame
open BodyHistory BodyHistory.RecordingFrame BodyHistory.Slots

/-- Instantiate the three-input registry shape for ordinary types
conditional on the generic checker rules. The history can contain
generated same-span blocks, even at the observed unit. -/
theorem ordinaryPass {st : Check.St} {g : Graph} {m : String}
    {w : BodyHistory.History g m st} (p : Phases w) (u : Nat) (sp : Span)
    (rules : Rules (typePolicy u sp) ⟨u,none,sp,none,none⟩) :
    let k := quiet ⟨u,none,sp,none,none⟩
    BodyExpr.Registry.SignatureSupport k st →
    (∀ j f, f ∈ (Pass.items st j).map (·.2.2) → Good (k.home j) f.body) →
    (∀ v ∈ w.visits, ∀ q, blockAt v = some q → Slots.generated v.job = false →
      home v.job = k.key.unit → Slots.Apart k.key.span (bodySites q.item)) →
    ordinarySlot u sp p.drained = ordinarySlot u sp w.source := by
  intro k sig registered direct
  exact rules.typeSlot p sig registered direct

/-- The signature input alone determines the resolved model and
imported givens. An omitted method's body cannot be used here. -/
theorem resolvedWithoutBodies {st : Check.St} {g : Graph} {m : String} {r : Address}
    (w : BodyHistory.History g m st) (sig : RecordingFrame.Entries (quiet r) st) :
    Good (quiet r) st.model ∧ ∀ j, Good (quiet r j) st.units[j]!.used := by
  have initial := (RecordingFrame.start w sig).sources
  rw [recordingStartOfStable (w := w) (resolvedInputStability w)] at initial
  exact ⟨initial.model,initial.used⟩

/-- A nested conditional can record a different type in the ordinary
table. Its actual set is accepted only off the observed address. -/
theorem nestedTypeControl (s : Check.St) (sp : Span)
    (fresh : ordinarySlot s.cur sp s = none) (v : Check.Ty) :
    let out := { s with
      tyAt := s.tyAt.insert (s.cur,sp.lo,sp.hi) v
      typeClash := s.afterType .expression none sp v }
    let stamp : Check.M Unit := set out
    (typePolicy (s.cur+1) sp).checked stamp s ∧ ¬ (typePolicy s.cur sp).checked stamp s := by
  intro out stamp
  constructor
  · intro x t run
    cases run
    have diff : (s.cur,sp.lo,sp.hi) ≠ (s.cur+1,sp.lo,sp.hi) := by simp
    simp only [ordinarySlot,out,Std.HashMap.get?_insert,beq_eq_false_iff_ne.mpr diff,
      Bool.false_eq_true,↓reduceIte]
  · intro allow
    have eq := allow (x := ()) (t := out) rfl
    rw [fresh] at eq
    simp [ordinarySlot,out,Std.HashMap.get?_eq_getElem?] at eq

end PassFrame

section DeclarationFrame
open BodyHistory BodyHistory.RecordingFrame BodyHistory.Slots

/-- The spec pass may install a spec referring to an imported given.
The lookup is unchanged for either owner and the resulting table
has support at the unit of each declared spec. -/
theorem givenAndSpecDestination {r : Address} {s t : Check.St}
    (h : Active (quiet r) s)
    (run : ((do Check.checkGivens; Check.declareSpecs) : Check.M Unit).run s = .ok ((),t)) :
    wantSlot r t = wantSlot r s ∧ Good (quiet r) t.specs := by
  have ok : Passive (wantPolicy r) := by
    intro f same _ b x z done
    cases done; exact (same b).2
  have both : Walks (wantPolicy r) (quiet r) (do Check.checkGivens; Check.declareSpecs) :=
    checkGivens.bind fun _ => declareSpecs ok
  obtain ⟨kept,interval⟩ := both run h
  exact ⟨wantFrame interval,kept.sources.specs⟩

end DeclarationFrame

section ScopeFrame
open BodyHistory BodyHistory.RecordingFrame BodyHistory.Slots

/-- In an ordinary action with no synthetic copy the keyed observation
is inactive. No invariant at the guard's output is an input here. -/
theorem keyedGuardExit {g : Graph} {m : String} {st b z : Check.St}
    {rs : BodyLimits.RequestRoots st} {w : BodyHistory.History g m st}
    {v : BodyHistory.Visit} {q : BodyHistory.Block} {site pos : Span}
    {xs : List SStmt} {tail : SExpr}
    (p : Phases w) (selected : BodyLimits.roots st = .ok rs)
    (mem : v ∈ w.visits) (hit : blockAt v = some q)
    (cost : Cost site (bodySites q.item) 1)
    (plain : (localMode v.job q.key).owner = none)
    (action : q.sig.action = true) (body : q.item.body = .mk xs tail pos)
    (enter : Check.enter.run q.start = .ok ((),b))
    (loop : (BodyStmt.steps (checkDepth-1) q.sig.result xs tail).run b = .ok ((),z)) :
    let r : Address := ⟨home v.job,some q.key,site,none,none⟩
    Rules (wantPolicy r) r → wantSlot r b = wantSlot r w.source ∧ wantSlot r st = wantSlot r z := by
  intro r rules
  obtain ⟨_,pre,post⟩ := rules.action p selected mem hit cost rfl (.inr rfl) (fun _ => rfl)
    action body enter loop
  refine ⟨wantFrame pre,wantFrame (post ?_)⟩
  intro live
  have bad : (localMode v.job q.key).owner = some q.key := live.2
  rw [plain] at bad; contradiction

end ScopeFrame

section ChargedAction
open BodyHistory BodyHistory.RecordingFrame BodyHistory.Slots

/-- A direct action covers both possible owners. Even the active
owner needs no assumption on the sources or mode at scope exit. -/
theorem chargedActionLookups {g : Graph} {m : String} {st b z u : Check.St}
    {rs : BodyLimits.RequestRoots st} {w : BodyHistory.History g m st} {i : Nat}
    {v : Visit} {q : BodyHistory.Block} {pos : Span} {xs : List SStmt} {tail e : SExpr}
    (p : Phases w) (selected : BodyLimits.roots st = .ok rs)
    (atPos : w.visits[i]? = some v) (hit : blockAt v = some q)
    (cost : Cost e.sp (bodySites q.item) 1) (slot : Local q e u)
    (direct : Slots.generated v.job = false)
    (action : q.sig.action = true) (body : q.item.body = .mk xs tail pos)
    (enter : Check.enter.run q.start = .ok ((),b))
    (loop : (BodyStmt.steps (checkDepth-1) q.sig.result xs tail).run b = .ok ((),z))
    (name : Option String) (own : name = none ∨ name = some q.key) :
    let r : Address := ⟨home v.job,name,e.sp,none,none⟩
    Rules (wantPolicy r) r → wantSlot r b = wantSlot r w.source ∧ wantSlot r st = wantSlot r z := by
  intro r rules
  obtain ⟨pre,post⟩ := rules.charged p selected atPos hit cost slot own
    (by intro gen; rw [direct] at gen; contradiction) action body enter loop
  exact ⟨wantFrame pre,wantFrame post⟩

end ChargedAction

/-- Scan a map whose keys and values both involve recursive literal
checks. The translation context may have a receiver and local names. -/
theorem nestedMapScan {g : Graph} {m : String} {c : Cx} {d n : Nat}
    {k v : SExpr} {ks vs s : Span}
    (hc : Check.checkModel g m true = .ok c.st)
    (key : LiteralTree (fun _ => True) k) (value : LiteralTree (fun _ => True) v)
    (scan : BodyLimits.AtTypeScan d (BodyStmt.scanCx c) n
      (.mk (.map [(.mk (.set [k]) ks,.mk (.set [v]) vs)]) s)) :
    BodyLimits.AtTypeScan d c n (.mk (.map [(.mk (.set [k]) ks,.mk (.set [v]) vs)]) s) := by
  apply LiteralTree.expectedScan (p := fun _ => True) hc _ scan
  refine .map trivial ?_ ?_
  · simp only [List.mem_singleton,forall_eq]
    exact .set trivial (by simpa only [List.mem_singleton,forall_eq] using key)
  · simp only [List.mem_singleton,forall_eq]
    exact .set trivial (by simpa only [List.mem_singleton,forall_eq] using value)

section GuardSchedule
open BodyHistory BodyHistory.RecordingFrame BodyHistory.Slots

/-- Discharge the action-tail field of a statement window from its
two other recursive inputs, at the block's actual depth. -/
theorem windowActionTail {k : Focus}
    (bound : ∀ i, i+3 < checkDepth → ∀ j x, Good (quiet k.key j) x →
      Walks (wantPolicy k.key) (quiet k.key j) (Check.exprBodyAt i x (some .int)))
    (expr : ∀ i, i ≤ checkDepth → ∀ x w, Good k x →
      Walks (wantPolicy k.key) k (Check.exprAt i x w)) :
    ∀ x ret, Good k x → Walks (wantPolicy k.key) k (Check.stepAt (checkDepth-1) x ret) := by
  have ok := wantPassive k.key
  have values := wantValues k.key
  have calls := BlockCalls.ofExpressions (k := k) ok values bound expr
  exact calls.actionTail ok
    (fun i _ p t => Walks.guardPattern ok values bound i (by omega) p t none) (by decide)

/-- A checked literal membership guard protects its root through
any remaining statements and return. The suffix can record genuine
coercions at other sites. -/
theorem scheduledGuardPlain {g : Graph} {m : String} {b z : Check.St} {c : Cx}
    {rs : BodyLimits.RequestRoots c.st} {w : BodyHistory.History g m c.st}
    {i : Nat} {job : Visit} {q : BodyHistory.Block} {sp stmt pos : Span} {l r tail : SExpr}
    {xs : List SStmt}
    (p : Phases w) (selected : BodyLimits.roots c.st = .ok rs)
    (atPos : w.visits[i]? = some job) (hit : blockAt job = some q)
    (unit : c.unit = home job.job) (key : c.key = q.key)
    (action : q.sig.action = true)
    (body : q.item.body = .mk (.require (.mk (.binary .in_ l r) sp) stmt :: xs) tail pos)
    (enter : Check.enter.run q.start = .ok ((),b))
    (loop : (BodyStmt.steps (checkDepth-1) q.sig.result
      (.require (.mk (.binary .in_ l r) sp) stmt :: xs) tail).run b = .ok ((),z))
    (lhs : LiteralTree (fun _ => True) l) (rhs : LiteralTree (fun _ => True) r) :
    c.wantAtRec c.unit sp = none := by
  obtain ⟨_,first,_⟩ := BodyStmt.stepsCons loop
  obtain ⟨_,run⟩ := BodyStmt.guardRun (d := checkDepth-2) first
  exact membershipDestination p selected atPos hit action body enter loop run
    (.here run) unit key lhs rhs

/-- A preceding let may write and extend the local scope. Its state
at the guard comes from the successful loop, with no assumption on
either coercion table at that point. -/
theorem guardAfterLet {g : Graph} {m : String} {b z : Check.St} {c : Cx}
    {rs : BodyLimits.RequestRoots c.st} {w : BodyHistory.History g m c.st}
    {i : Nat} {job : Visit} {q : BodyHistory.Block} {sp stmt pos : Span} {l r tail : SExpr}
    {xs : List SStmt} {pat : Pattern} {ann : Option TypeExpr} {value : SExpr} {site : Span}
    (p : Phases w) (selected : BodyLimits.roots c.st = .ok rs)
    (atPos : w.visits[i]? = some job) (hit : blockAt job = some q)
    (unit : c.unit = home job.job) (key : c.key = q.key)
    (action : q.sig.action = true)
    (body : q.item.body = .mk
      (.let_ pat ann value site :: .require (.mk (.binary .in_ l r) sp) stmt :: xs) tail pos)
    (enter : Check.enter.run q.start = .ok ((),b))
    (loop : (BodyStmt.steps (checkDepth-1) q.sig.result
      (.let_ pat ann value site :: .require (.mk (.binary .in_ l r) sp) stmt :: xs) tail).run b = .ok ((),z))
    (lhs : LiteralTree (fun _ => True) l) (rhs : LiteralTree (fun _ => True) r) :
    c.wantAtRec c.unit sp = none := by
  obtain ⟨_,bind,rest⟩ := BodyStmt.stepsCons loop
  obtain ⟨_,first,_⟩ := BodyStmt.stepsCons rest
  obtain ⟨_,run⟩ := BodyStmt.guardRun (d := checkDepth-2) first
  exact membershipDestinationAfter p selected atPos hit action body enter loop
    (.next .here bind) run (.here run) unit key lhs rhs

/-- For both generated and direct jobs the schedule suffices even for
nested operands followed by another statement and an arbitrary return. -/
theorem guardWithFollowingStatement {g : Graph} {model : String} {c : Cx} {b mid out z : Check.St}
    {history : BodyHistory.History g model c.st} {rs : BodyLimits.RequestRoots c.st}
    {job : Visit} {q : BodyHistory.Block} {i j n : Nat} {raw v : Check.V}
    {Φ : FnTyEnv} {Γ : TyEnv} {l tail : SExpr} {xs : List SExpr} {sp setPos stmt pos : Span}
    {next : SStmt} {more : List SStmt}
    (here : BodyExpr.ExprReached rs (checkDepth-4) b (.mk (.binary .in_ l (.mk (.set xs) setPos)) sp)
      (some .bool) raw mid v out (n+2) Φ Γ c .bool)
    (scan : BodyLimits.Scanned (j+1) c (n+2)
      (.value (.mk (.binary .in_ l (.mk (.set xs) setPos)) sp)))
    (p : Phases history) (atPos : history.visits[i]? = some job) (hit : blockAt job = some q)
    (unit : c.unit = home job.job) (key : c.key = q.key)
    (action : q.sig.action = true)
    (body : q.item.body = .mk
      (.require (.mk (.binary .in_ l (.mk (.set xs) setPos)) sp) stmt :: next :: more) tail pos)
    (enter : Check.enter.run q.start = .ok ((),b))
    (loop : (BodyStmt.steps (checkDepth-1) q.sig.result
      (.require (.mk (.binary .in_ l (.mk (.set xs) setPos)) sp) stmt :: next :: more) tail).run b =
        .ok ((),z))
    (lhs : LiteralTree (fun _ => True) l)
    (rhs : LiteralTree (fun _ => True) (.mk (.set xs) setPos)) :
    BodyExpr.Ready (n+2) Φ Γ c (.mk (.binary .in_ l (.mk (.set xs) setPos)) sp) .bool := by
  exact scheduledGuardReady here scan p atPos hit unit key action body enter loop lhs rhs

/-- The guard branch of VisitPath carries a reached suffix. Recover
the entire schedule without an entry, owner, visit index or expression scan. -/
theorem guardFromSuffix {st b mid out : Check.St} {c : Cx} {rs : BodyLimits.RequestRoots st}
    {d n : Nat} {τ : Ty} {Φ : FnTyEnv} {Γ Δ : TyEnv} {raw v : Check.V}
    {l tail : SExpr} {xs : List SExpr} {sp setPos stmt : Span} {rest : List SStmt}
    (here : BodyExpr.ExprReached rs d b (.mk (.binary .in_ l (.mk (.set xs) setPos)) sp)
      (some .bool) raw mid v out n Φ Γ c τ)
    (site : BodyStmt.StmtReached rs true (d+3) b
      (.require (.mk (.binary .in_ l (.mk (.set xs) setPos)) sp) stmt :: rest) tail (n+1) Δ c)
    (lhs : LiteralTree (fun _ => True) l)
    (rhs : LiteralTree (fun _ => True) (.mk (.set xs) setPos)) :
    BodyExpr.Ready n Φ Γ c (.mk (.binary .in_ l (.mk (.set xs) setPos)) sp) τ :=
  reachedGuardReady here site.path lhs rhs

/-- A full expression occurrence suffices at guard depth. The model
state condition separates it from a Boolean action return. -/
theorem guardAtActionDepth {st b mid out : Check.St} {c : Cx} {rs : BodyLimits.RequestRoots st}
    {n : Nat} {τ : Ty} {Φ : FnTyEnv} {Γ : TyEnv} {raw v : Check.V}
    {l : SExpr} {xs : List SExpr} {sp setPos : Span}
    (state : rs.state ≠ .bool)
    (here : BodyExpr.ExprReached rs (checkDepth-4) b (.mk (.binary .in_ l (.mk (.set xs) setPos)) sp)
      (some .bool) raw mid v out n Φ Γ c τ)
    (lhs : LiteralTree (fun _ => True) l)
    (rhs : LiteralTree (fun _ => True) (.mk (.set xs) setPos)) :
    BodyExpr.Ready n Φ Γ c (.mk (.binary .in_ l (.mk (.set xs) setPos)) sp) τ := by
  obtain ⟨_,_,_,_,path⟩ := guardPath state here.path rfl rfl
  exact reachedGuardReady here path lhs rhs

/-- A predicate tail pays for membership directly at the residual
fuel, even after earlier bindings. No statement path is an input. -/
theorem predicateProbeBudget {st b mid out : Check.St} {c : Cx} {rs : BodyLimits.RequestRoots st}
    {n : Nat} {τ : Ty} {Φ : FnTyEnv} {Γ : TyEnv} {raw v : Check.V}
    {l : SExpr} {xs : List SExpr} {sp setPos : Span}
    (here : BodyExpr.ExprReached rs (checkDepth-3) b (.mk (.binary .in_ l (.mk (.set xs) setPos)) sp)
      (some .bool) raw mid v out n Φ Γ c τ)
    (lhs : LiteralTree (fun _ => True) l)
    (rhs : LiteralTree (fun _ => True) (.mk (.set xs) setPos)) : 2 < n :=
  membershipRoom (predicateMembershipScan here rfl lhs rhs)

/-- Query the membership node itself. Even the charged expected
call must leave both possible destinations empty. -/
theorem predicateProbePlain {st b mid out : Check.St} {c : Cx} {rs : BodyLimits.RequestRoots st}
    {n : Nat} {τ : Ty} {Φ : FnTyEnv} {Γ : TyEnv} {raw v : Check.V}
    {l : SExpr} {xs : List SExpr} {sp setPos : Span}
    (here : BodyExpr.ExprReached rs (checkDepth-3) b (.mk (.binary .in_ l (.mk (.set xs) setPos)) sp)
      (some .bool) raw mid v out n Φ Γ c τ)
    (lhs : LiteralTree (fun _ => True) l)
    (rhs : LiteralTree (fun _ => True) (.mk (.set xs) setPos)) : c.wantAtRec c.unit sp = none := by
  obtain ⟨_,_,_,run⟩ := here.continuation
  exact predicateMemberPlain (d := checkDepth-5) here rfl lhs rhs (.here run)

/-- The predicate let may change the lexical environment and coerce
its RHS. Its committed check preserves the selected tail operand. -/
theorem predicateAfterLet {a b z u : Check.St} {mode : Mode} {n : Nat}
    {e tail rhs : SExpr} {pat : Pattern} {ann : Option TypeExpr} {s : Span}
    (step : (BodyStmt.binding (checkDepth-1) (.let_ pat ann rhs s)).run a = .ok ((),b))
    (child : BodyLayout.InsideValue b z tail e u)
    (room : Room e.sp (suffixSites n [.let_ pat ann rhs s] tail) 1)
    (start : Slots.State (focus mode e.sp) a) :
    wantSlot (focus mode e.sp).key b = wantSlot (focus mode e.sp).key a := by
  let k := focus mode e.sp
  have ok := wantPassive k.key
  have values := wantValues k.key
  exact wantFrame (predicatePrefix (k := k) ok values (BodyExpr.Ordinary.intrinsic ok values)
    (.next (stmt := .let_ pat ann rhs s) step .here) (child.cost n) room start).2.2.2

/-- A width-setting probe cannot be completed as an ordinary
Int-expected visit at the same intrinsic result. -/
theorem widthProbeNoTrace {d : Nat} {b u z : Check.St} {r v : Check.V} {e : SExpr}
    (width : Check.isBv r.ty = true) :
    ¬ BodyExpr.Trace d b e (some .int) r u v z := by
  intro trace
  have accepts := trace.accepts _ rfl
  cases ty : r.ty <;> rw [ty] at width accepts <;> contradiction

/-- A nested membership in a comparison need not have a Boolean
hint in the statement path. Recover both the actual operand schedule
and the full exit from the body induction at arbitrary depth. -/
theorem memberProbeAndExit {st b mid out : Check.St} {c : Cx} {rs : BodyLimits.RequestRoots st}
    {d n : Nat} {τ : Ty} {Φ : FnTyEnv} {Γ : TyEnv} {raw v : Check.V}
    {l domain : SExpr} {sp : Span} {w : Option Check.Ty}
    (here : BodyExpr.BodyUse rs (d+2) b (.mk (.binary .in_ l domain) sp) w raw mid v out n Φ Γ c τ) :
    ProbeRun d b l domain mid ∧
      (Check.exprAt (d+4) (.mk (.binary .in_ l domain) sp) w).run b = .ok (v,out) := by
  have visit := membershipReached here
  obtain ⟨_,_,_,run⟩ := visit.continuation
  have body := visit.body
  rw [Check.exprBodyAt.eq_def] at body
  simp only [_root_.Surface.Expr.k] at body
  exact ⟨(probeRun (d := d) (l := l) (r := domain) (sp := sp) (want := w) body).2,run⟩

/-- These constructors are dispatched before the quantifier lane's
pending rules. Keep the standalone controls independent of that index. -/
theorem directCollectionCases (c : Cx) (t : Check.Ty) (l r : SExpr)
    (xs : List SExpr) (pairs : List (SExpr × SExpr)) :
    ¬ BodyExpr.Pending c t (.binary .in_ l r) ∧
    ¬ BodyExpr.Pending c t (.set xs) ∧ ¬ BodyExpr.Pending c t (.map pairs) := by
  exact ⟨id,id,id⟩

/-- A fixed-width probe checked with Int determines the domain
expectation, even without a full check of that left operand. -/
theorem widthProbeDomain {st b mid out : Check.St} {c : Cx} {rs : BodyLimits.RequestRoots st}
    {d n : Nat} {τ : Ty} {Φ : FnTyEnv} {Γ : TyEnv} {raw v : Check.V} {e : SExpr}
    (here : BodyExpr.BodyUse rs d b e (some .int) raw mid v out n Φ Γ c τ)
    (width : Check.isBv raw.ty = true) :
    (∃ sign size, τ = .bv sign size) ∧
    ∃ domain y z, Check.literalSet domain = true ∧
      (Check.exprAt (d+1) domain (some (.set raw.ty))).run out = .ok (y,z) := by
  obtain ⟨_,layout,_,_,_,domain,_,_,y,z,_,_,_,literal,rhs⟩ :=
    widthAtUse here (widthProbeNoTrace width) rfl
  exact ⟨layout,domain,y,z,literal,rhs⟩

/-- This named choice is pending, and the Int hint cannot produce a full
trace at its fixed width. The selected scan and just the domain and
predicate obligations suffice for its translation. -/
theorem widthChoice {st b mid out : Check.St} {c : Cx} {rs : BodyLimits.RequestRoots st}
    {d n : Nat} {τ : Ty} {Φ : FnTyEnv} {Γ : TyEnv} {raw v : Check.V}
    {x : _root_.Surface.Ident} {path pos binder bsp sp : Span} {dom : _root_.Surface.Domain}
    {ss : List SStmt} {tail : SExpr}
    (here : BodyExpr.BodyUse rs (d+2) b (.mk (.quant .choose
      [.mk (.mk (.path ⟨[x],path⟩) pos) dom binder] (.mk ss tail bsp)) sp)
      (some .int) raw mid v out (n+2) Φ Γ c τ)
    (plain : c.wantAtRec c.unit sp = none)
    (width : Check.isBv raw.ty = true)
    (scans : BodyExpr.ScanTrace rs c)
    (children : ∀ j, BodyLimits.Scanned (j+1) c (n+2) (.value (.mk (.quant .choose
      [.mk (.mk (.path ⟨[x],path⟩) pos) dom binder] (.mk ss tail bsp)) sp)) →
      ChooseChildren j d n Φ Γ c b mid x path pos dom binder ss tail bsp τ) :
    let e : SExpr := .mk (.quant .choose
      [.mk (.mk (.path ⟨[x],path⟩) pos) dom binder] (.mk ss tail bsp)) sp
    BodyExpr.Pending c raw.ty e.k ∧
      ¬ BodyExpr.Trace (d+2) b e (some .int) raw mid v out ∧
      BodyExpr.Ready (n+2) Φ Γ c e τ := by
  refine ⟨trivial,widthProbeNoTrace width,?_⟩
  obtain ⟨j,scan⟩ := pendingScan (t := raw.ty) (by trivial) (scans.visits here.path)
  apply widthPending here plain width scan
  intro i k y p q a s depth fuel one
  cases Nat.succ.inj depth
  cases Nat.succ.inj fuel
  cases one
  exact children j scan

/-- Optional elements make the sibling conversion observable. The
checker accepts the pair, but its intrinsic right result cannot be the
result of a full check under the widened expectation. -/
theorem optionSetJoin (s : Check.St) (sp : Span) :
    let l : Check.V := {ty := .set (.option .int)}
    let r : Check.V := {ty := .set (.option .nat)}
    (Check.pairCheckedV l r sp).run s = .ok ((l,l),s) ∧
      InnerCause r.ty (some l.ty) ∧
      ∀ d b e u z, ¬ BodyExpr.Trace d b e (some l.ty) r u r z := by
  refine ⟨?_,?_,?_⟩
  · have accepts : Check.compatible (.set (.option .nat)) (.set (.option .int)) = true := by decide
    have need : Check.needsCoerce (.set (.option .nat)) (.set (.option .int)) = true := by decide
    have done : Check.needsCoerce (.set (.option .int)) (.set (.option .int)) = false := by decide
    simp only [Check.pairCheckedV,Check.expectTy,Check.siblingTy,Check.erase,accepts,
      Check.coerce,Check.coerceTy,need,done,Check.narrowsToNat,Bool.true_or,
      Bool.not_true,Bool.not_false,Bool.false_and,Bool.false_eq_true,↓reduceIte]
    rfl
  · have same : Check.siblingTy (.set (.option .int)) = .set (.option .int) := by
      simp [Check.siblingTy]
    change InnerCause (.set (.option .nat)) (some (.set (.option .int)))
    rw [← same]
    apply InnerCause.join <;> rw [same] <;> decide
  intro d b e u z trace
  have ty := congrArg Check.V.ty trace.resultEq
  change Check.Ty.set (.option .nat) = .set (.option .int) at ty
  cases ty

/-- At this pairing, use the scan and the choice children directly.
Selection and the scan yield the layout without a visit-sites premise,
a parent translation or a full checker trace. -/
theorem choiceAtJoin {st b mid out : Check.St} {c : Cx} {rs : BodyLimits.RequestRoots st}
    {d n : Nat} {τ : Ty} {Φ : FnTyEnv} {Γ : TyEnv}
    {whole : List SBinder} {ss : List SStmt} {tail : SExpr} {bsp sp : Span}
    (here : BodyExpr.BodyUse rs (d+2) b (.mk (.quant .choose whole (.mk ss tail bsp)) sp)
      (some (.set (.option .int))) {ty := .set (.option .nat)} mid {ty := .set (.option .nat)}
      out (n+2) Φ Γ c τ)
    (plain : c.wantAtRec c.unit sp = none)
    (scans : BodyExpr.ScanTrace rs c)
    (children : ∀ j, BodyLimits.Scanned (j+1) c (n+2) (.value (.mk
        (.quant .choose whole (.mk ss tail bsp)) sp)) →
      ∀ x path pos dom binder, whole = [.mk (.mk (.path ⟨[x],path⟩) pos) dom binder] →
        ChooseChildren j d n Φ Γ c b mid x path pos dom binder ss tail bsp τ) :
    BodyExpr.Ready (n+2) Φ Γ c (.mk (.quant .choose whole (.mk ss tail bsp)) sp) τ := by
  obtain ⟨j,scan⟩ := pendingScan (t := .set (.option .nat)) (by trivial) (scans.visits here.path)
  apply pendingAtUse here plain (layoutAtUse here)
  refine ⟨j,scan,?_⟩
  intro i k x path pos dom binder depth fuel form
  cases Nat.succ.inj depth
  cases Nat.succ.inj fuel
  exact children j scan x path pos dom binder form

/-- The checked prefix and two plain sites suffice for a literal guard
and projection. There is no guard translation, projected value or
post-filter frame among these premises. -/
theorem plainBooleanProjection {st b out : Check.St} {rs : BodyLimits.RequestRoots st}
    {cx : Cx} {l d budget : Nat} {Φ : FnTyEnv} {Γ : TyEnv} {whole : List SBinder}
    {w : Option Check.Ty} {test val : Span}
    (state : cx.st = st)
    (domains : ∀ s, Check.enter.run b = .ok ((),s) →
      UnionInputs rs l d s whole budget Φ Γ cx)
    (guardPlain : cx.wantAtRec cx.unit test = none)
    (valuePlain : cx.wantAtRec cx.unit val = none) :
    ProjectionInputs rs l d budget Φ Γ cx b out whole
      (.mk (.bool false) val) (some (.mk (.bool true) test)) w := by
  refine ProjectionVisits.inputs ⟨domains,?_⟩ state
  intro s r m u a y σ entry run guard leave j Δ c bound path frame value
  have same (p : Span) : c.wantAtRec c.unit p = cx.wantAtRec cx.unit p := by
    have eq := congrArg (fun ctx : Cx => ctx.wantAtRec ctx.unit p) path.caller
    exact eq
  constructor
  · intro f v eq checked
    cases eq
    refine ⟨fun _ h => by contradiction,?_⟩
    intro _ need _
    exact (need .boolean ((same test).trans guardPlain)).elim
  · refine ⟨fun _ h => by contradiction,?_⟩
    intro _ need _
    exact (need .boolean ((same val).trans valuePlain)).elim

/-- A named map can project a constant Boolean using the typed key
obligations and a plain value site. No value term is assumed. -/
theorem plainBooleanNameMap {st b out : Check.St} {cx : Cx} {l d k : Nat}
    {Φ : FnTyEnv} {Γ : TyEnv} {x : _root_.Surface.Ident} {pos val : Span}
    {te : _root_.Surface.TypeExpr} {w : Option Check.Ty}
    (keys : ∀ s t z m σ, Check.enter.run b = .ok ((),s) →
      (Check.domainWantAt d (.type te) (mapWants w).1).run s = .ok (t,z) →
      (Check.notePat pos t).run z = .ok ((),m) →
      Front.lay st Front.layDepth t = some σ →
      PatternHistory m cx pos ∧ TypedInputs l k Φ Γ cx cx t σ)
    (plain : cx.wantAtRec cx.unit val = none) :
    NameMapInputs st l d k Φ Γ cx b out x pos (.type te) (.mk (.bool true) val) w := by
  refine ⟨keys,?_⟩
  intro s t z m u a y σ ξ entry run note bind leave keyTy frame separate op
  refine ⟨fun _ h => by contradiction,?_⟩
  intro _ need _
  exact (need .boolean plain).elim

/-- The tuple value uses the same Boolean rule even after every key
field is in scope. No value translation or bound-context read is needed. -/
theorem plainBooleanTupleValue {start finish : Check.St} {cx : Cx} {l d k : Nat}
    {Φ : FnTyEnv} {Γ : TyEnv} {val : Span} {w : Option Check.Ty}
    {v : Check.V} {cs : List Check.Ty} {names : List String} {kt vt : Ty}
    (run : (Check.exprAt d (.mk (.bool false) val) w).run start = .ok (v,finish))
    (layout : Front.lay cx.st Front.layDepth v.ty = some vt)
    (paid : BodyLimits.AtTypeScan l cx k (.mk (.bool false) val))
    (plain : cx.wantAtRec cx.unit val = none) :
    KeyValue k Φ Γ cx cs names start kt vt (.mk (.bool false) val) := by
  refine KeyOperand.term ?_ run layout paid
  intro ts shape fields Δ c path frame separate read
  refine ⟨fun _ h => by contradiction,?_⟩
  intro _ need _
  have same := congrArg (fun q : Cx => q.wantAtRec q.unit val) path.caller
  exact (need .boolean (same.trans plain)).elim

/-- For a map over a checked set expression, the parent result
determines the key layout. The scan supplies the pattern read.
The sole recursive translation below is the set expression. -/
theorem namedMapAtValueDomain {st b mid out : Check.St} {rs : BodyLimits.RequestRoots st}
    {cx : Cx} {l d k : Nat} {Φ : FnTyEnv} {Γ : TyEnv} {τ : Ty}
    {x y : _root_.Surface.Ident} {pos val path kp key binder sp : Span}
    {e : SExpr} {w : Option Check.Ty} {raw v : Check.V}
    (here : BodyExpr.BodyUse rs (d+2) b
      (.mk (.mapOf (.mk (.path ⟨[y],kp⟩) key) (.mk (.bool true) val)
        [.mk (.mk (.path ⟨[x],path⟩) pos) (.in_ e) binder]) sp) w raw mid v out (k+2) Φ Γ cx τ)
    (plain : cx.wantAtRec cx.unit sp = none)
    (leaf : cx.wantAtRec cx.unit val = none)
    (scan : BodyLimits.Scanned (l+1) cx (k+2) (.value (.mk
      (.mapOf (.mk (.path ⟨[y],kp⟩) key) (.mk (.bool true) val)
        [.mk (.mk (.path ⟨[x],path⟩) pos) (.in_ e) binder]) sp)))
    (child : ∀ s t z σ i a, Check.enter.run b = .ok ((),s) → d = i+2 →
      (Check.exprAt i e ((mapWants w).1.map .set)).run s = .ok (a,z) → a.ty = .set t →
      Front.lay st Front.layDepth t = some σ → BodyLimits.Scanned l cx k (.value e) →
      BodyExpr.Ready k Φ Γ cx e (.set σ)) :
    BodyExpr.Ready (k+2) Φ Γ cx (.mk (.mapOf (.mk (.path ⟨[y],kp⟩) key) (.mk (.bool true) val)
      [.mk (.mk (.path ⟨[x],path⟩) pos) (.in_ e) binder]) sp) τ := by
  refine scannedMapName here plain (layoutAtUse here) scan ⟨?_,?_⟩
  · intro s t z m σ entry run note layout i a depth checked set paid
    exact (child s t z σ i a entry depth checked set layout paid).1
  · intro s t z m u a finish σ ξ entry run note bind leave keyTy frame separate op
    refine ⟨fun _ h => by contradiction,?_⟩
    intro _ need _
    exact (need .boolean leaf).elim

/-- The recorded pattern type is existential, but the post-binding
environment must have the checked element layout, even under shadowing.
This applies to both choice and sum. -/
theorem namedValueBinding {s b m u : Check.St} {cx : Cx} {l d k : Nat}
    {Φ : FnTyEnv} {Γ : TyEnv} {x : _root_.Surface.Ident} {pos path binder : Span}
    {e : SExpr} {t : Check.Ty} {σ : Ty} {mode : BodyLimits.Mode} {block : _root_.Surface.Block}
    (initial : BodyStmt.Frame s Γ cx)
    (other : (mode == .sequence) = false)
    (scan : NamedScan mode cx k l [.mk (.mk (.path ⟨[x],path⟩) pos) (.in_ e) binder] block)
    (run : (checkDomain d (.in_ e)).run s = .ok (t,b))
    (note : (Check.notePat pos t).run b = .ok ((),m))
    (write : (Check.bind x.text t).run m = .ok ((),u))
    (layout : Front.lay cx.st Front.layDepth t = some σ)
    (child : BodyLimits.Scanned l cx k (.value e) → BodyExpr.Ready k Φ Γ cx e (.set σ)) :
    (∃ stored, DomainChild k Φ Γ cx pos (.in_ e) stored σ) ∧
      BodyStmt.Frame u (Γ.extend ((cx.quantVar x.text).name x.text) σ)
        ((cx.quantVar x.text).bind x.text) := by
  have inputs : NamedDomain l d k Φ Γ cx s u x pos (.in_ e) t := by
    intro z a dom pat bind
    refine ⟨?_,by intros; contradiction⟩
    intro τ lay i v depth expr set paid
    cases Option.some.inj (layout.symm.trans lay)
    exact (child paid).1
  obtain ⟨τ,stored,term,_,lay,frame⟩ :=
    namedBinding initial other scan run note write inputs (fun _ _ _ => ⟨σ,layout⟩)
  cases Option.some.inj (layout.symm.trans lay)
  exact ⟨⟨stored,term⟩,frame⟩

end GuardSchedule

section DeclarationEntry
open BodyHistory.RecordingFrame BodyHistory.Slots

/-- A declaration lookup in a generated caller uses its ordinary
home while checking the body, then restores the caller's mode. -/
theorem generatedDeclaration {u j : Nat} {sp : Span} {s t : Check.St} {sub}
    {key : String} {α : Type} {f : Check.M α} {x : α}
    (mode : Active ⟨⟨u,none,sp,none,none⟩,j,some key,true,false⟩ s)
    (checked : Walks (typePolicy u sp) (quiet ⟨u,none,sp,none,none⟩ u) f)
    (run : (Check.inDeclaration u sub f).run s = .ok (x,t)) :
    t.within = some key ∧ t.inMono = true ∧ t.cur = j ∧
      ordinarySlot u sp t = ordinarySlot u sp s := by
  obtain ⟨out,interval⟩ := Walks.inDeclaration
    (k := ⟨⟨u,none,sp,none,none⟩,j,some key,true,false⟩) (typePassive u sp) checked run mode
  exact ⟨congrArg Mode.within out.mode,congrArg Mode.instance_ out.mode,
    congrArg Mode.cur out.mode,ordinaryFrame interval (fun call allowed => allowed call)⟩

end DeclarationEntry

section GeneratedStamp
open BodyHistory.RecordingFrame BodyHistory.Slots

/-- A generated Boolean may share both unit and span with an ordinary
type and fallback destination. Neither lookup observes its writes. -/
theorem generatedBool {u : Nat} {sp : Span} {s t : Check.St} {key : String}
    {d : Nat} {x : Bool} {w : Option Check.Ty} {y : Check.V}
    (start : Active ⟨⟨u,none,sp,none,none⟩,u,some key,true,false⟩ s)
    (run : (Check.exprAt (d+3) (.mk (.bool x) sp) w).run s = .ok (y,t)) :
    ordinarySlot u sp t = ordinarySlot u sp s ∧
      wantSlot ⟨u,none,sp,none,none⟩ t = wantSlot ⟨u,none,sp,none,none⟩ s := by
  let r : Address := ⟨u,none,sp,none,none⟩
  let k : Focus := ⟨r,u,some key,true,false⟩
  have src : Good k (_root_.Surface.Expr.mk (.bool x) sp) := by
    right
    intro live
    have collision : some key = none := live.2
    contradiction
  have raw (p : Policy) : Walks p k (Check.exprBodyAt (d+1) (.mk (.bool x) sp) w) := by
    rw [Check.exprBodyAt.eq_def]
    exact Walks.pure _
  have ty := Walks.exprAt (typeValues (r := r) rfl) src (raw _) run start
  have dest := Walks.exprAt (wantValues r) src (raw _) run start
  exact ⟨ordinaryFrame ty.2 (fun call allowed => allowed call),wantFrame dest.2⟩

end GeneratedStamp

section AssignmentWrites
open BodyHistory BodyHistory.RecordingFrame BodyHistory.Slots

/-- Even when the try wrapper has the protected span, the Result loop
only visits its operand. No separation of the wrapper is needed. -/
theorem propagatingOperand {k : Focus} {x : Ident} {path pat inner loc failure}
    {s t : Check.St} (start : Active k s)
    (child : Walks (wantPolicy k.key) k (Check.expr inner none))
    (run : (Check.resultStmt failure
      (.let_ (.mk (.path ⟨[x],path⟩) pat) none (.mk (.try_ inner) k.key.span) loc)).run s =
      .ok ((),t)) :
    wantSlot k.key t = wantSlot k.key s :=
  wantFrame (Walks.propagate (wantPassive k.key) child run start).2

/-- The one_of wrapper is at the protected span. Only the actual
set check can write after the annotation. In particular no expression
or action-probe premise at the wrapper is available here. -/
theorem drawWrapper {k : Focus} {x one : Ident} {path pat fn pos arg sp}
    {d : Nat} {s t : Check.St} {ann : Option TypeExpr} (name : one.text = "one_of")
    (start : Active k s) (source : Good k ann)
    (ty : ∀ a, Good k a → Walks (wantPolicy k.key) k (Check.tyAt d a))
    (value : ∀ w : Option Check.Ty, Walks (wantPolicy k.key) k (Check.exprAt d arg (w.map .set)))
    (run : (Check.stepStmtAt (d+1) (.let_ (.mk (.path ⟨[x],path⟩) pat) ann
      (.mk (.call (.mk (.path ⟨[one],pos⟩) fn) [.mk none arg]) k.key.span) sp)).run s =
      .ok ((),t)) :
    wantSlot k.key t = wantSlot k.key s := by
  obtain ⟨_,w,_,_,_,_,read,expr,_,write⟩ := BodyStmt.choiceRun name run
  have pre := (Walks.annotation source ty read).trans (value w expr)
  exact wantFrame ((pre.trans (Walks.bindName (wantPassive k.key) _ _ _ write)) start).2

/-- Run both observations from the same recursive goals. There is
no separate premise for local types, probes, registration or alias misses. -/
theorem ordinaryFromBodies (st : Check.St)
    (body : ∀ u sp j d, d+2 ≤ checkDepth → ∀ e w,
      let k := quiet ⟨u,none,sp,none,none⟩ j
      Good k e → Walks (BodyExpr.Ordinary.policy u sp) k (Check.exprBodyAt d e w))
    (expr : ∀ u sp j key d, d ≤ checkDepth → ∀ e w,
      let k : Focus := ⟨⟨u,none,sp,none,none⟩,localMode j key⟩
      Good k e → Walks (BodyExpr.Ordinary.policy u sp) k (Check.exprAt d e w)) :
    BodyExpr.OrdinaryFrame BodyExpr.ordinaryType st ∧
      BodyExpr.OrdinaryFrame BodyExpr.ordinaryWant st := by
  apply ordinaryFrames
  intro u sp
  have values := BodyExpr.Ordinary.pairValues (a := ⟨u,none,sp,none,none⟩) rfl
  exact Rules.ofExpressions BodyExpr.Ordinary.passive values (body u sp) (expr u sp)

/-- One intrinsic traversal per ordinary address suffices for both
expression fallbacks. In particular, no separate branch induction is
a premise of this consumer. -/
theorem fallbackFromIntrinsic {st : Check.St} {rs : BodyLimits.RequestRoots st} {c : Cx}
    (selected : BodyLimits.roots st = .ok rs) (state : c.st = st)
    (bodies : ∀ u sp, BodyExpr.Ordinary.Intrinsic (BodyExpr.Ordinary.policy u sp)
      ⟨u,none,sp,none,none⟩) :
    BodyExpr.SkippedWrites rs c ∧ BodyExpr.BooleanFallback rs c := by
  apply BodyExpr.Ordinary.fallbackWrites selected state bodies
  intro u sp
  exact intrinsicBranches BodyExpr.Ordinary.passive
    (BodyExpr.Ordinary.pairValues (a := ⟨u,none,sp,none,none⟩) rfl) (bodies u sp)

/-- The constant value at the protected ordinary address itself must
rule out the signature premise, even if its type is disjoint. -/
theorem assignedSlotExcluded {st : Check.St} {g : Graph} {m key : String}
    {w : BodyHistory.History g m st} (p : Phases w) {row : Check.ConstDef} {x : SExpr}
    (found : st.consts.get? key = some row) (assigned : row.value = some x)
    (real : x.k ≠ .hole) :
    ¬ BodyExpr.Registry.SignatureSupport (quiet ⟨row.valueUnit,none,x.sp,none,none⟩) st := by
  intro sig
  rw [(Pass.intervals p).total.constants] at found
  have good := AssignmentSources.ofRegistry p sig key row x found assigned
  exact good.span real ⟨rfl,rfl⟩ rfl

/-- At an instance key the assignment's ordinary recording is harmless.
No method weight or source separation is required for this route. -/
theorem keyedConstantPass {st s : Check.St} {g : Graph} {m key : String}
    {w : BodyHistory.History g m st} (p : Phases w) (u : Nat) (sp : Span)
    (inj : BodyLimits.SpanInjective st)
    (run : Check.defineConsts.run s = .ok ([],p.declared)) :
    let r : Address := ⟨u,some key,sp,none,none⟩
    (∀ j name pos, Walks (wantPolicy r) (quiet r j) (Check.constTy name pos)) →
    (∀ j x ty, Good (quiet r j) x →
      Walks (wantPolicy r) (quiet r j) (Check.expr x (some ty))) →
    Active (quiet r) s → wantSlot r p.declared = wantSlot r s := by
  intro r types expr start
  have support : AssignmentSources r p.declared :=
    .ofCharge p inj (fun bad => by contradiction)
  exact wantFrame (definedConstants (wantPassive r) types expr support run start).2

end AssignmentWrites

section ChoiceWrites
open BodyHistory.RecordingFrame BodyHistory.Slots

/-- The domain receives no expectation. Only the outcome receives
the state type. The draw itself occupies the protected source span. -/
theorem randomBeforeWrite {k : Focus} {d : Nat} {x : Ident} {set : SExpr}
    {outcome : _root_.Surface.Block} {ret : Check.Ty} {s t : Check.St}
    (start : Active k s)
    (domain : Walks (wantPolicy k.key) k (Check.exprAt d set none))
    (value : Walks (wantPolicy k.key) k (Check.blockAt (d+1) outcome (some ret)))
    (run : (Check.stepAt (d+2) (.mk (.random x set outcome) k.key.span) ret).run s =
      .ok ((),t)) :
    wantSlot k.key t = wantSlot k.key s := by
  have input := Walks.valueDomainAt (want := none) (seq := false) domain
  exact wantFrame (Walks.randomStepAt (wantPassive k.key) input value run start).2

/-- The parent span pays exactly once. Only children of the chosen
syntax are needed, including the arms that enter step blocks directly. -/
theorem anyArmsBeforeWrite {u n d : Nat} {sp : Span} {bs : List SBinder}
    {arms : List SExpr} {ret : Check.Ty} {s t : Check.St}
    (room : Room sp (BodyLimits.Occurrence.visit n (.expr (.mk (.any bs (.arms arms)) sp))) 1)
    (start : Active (quiet ⟨u,none,sp,none,none⟩ u) s)
    (run : (Check.stepAt (d+2) (.mk (.any bs (.arms arms)) sp) ret).run s = .ok ((),t)) :
    let k := quiet ⟨u,none,sp,none,none⟩ u
    (Good k bs → Walks (typePolicy u sp) k (Check.bindersAt (d+1) bs false)) →
    (∀ e, Good k e → Walks (typePolicy u sp) k (Check.stepAt d e ret)) →
    (∀ b, Good k b → Walks (typePolicy u sp) k (Check.stepBlockAt d b ret)) →
    ordinarySlot u sp t = ordinarySlot u sp s := by
  intro k binders step block
  have src := BodyHistory.Slots.children (k := k) room rfl
  have pair : Good k bs ∧ Good k arms := src
  have branches : ∀ e ∈ arms, Walks (typePolicy u sp) k (Check.stepBranchAt (d+1) e ret) :=
    fun e mem => Walks.stepBranchAt (pair.2 e mem) step block
  have out := Walks.anyStepAt (body := .arms arms) (typePassive u sp)
    (binders pair.1) branches run start
  exact ordinaryFrame out.2 (fun call allowed => allowed call)

/-- The generic binder loop discharges the complete binder premise,
even when one domain can read a name installed by a previous one. -/
theorem anyArmsFromDomains {u n d : Nat} {sp : Span} {bs : List SBinder}
    {arms : List SExpr} {ret : Check.Ty} {s t : Check.St}
    (room : Room sp (BodyLimits.Occurrence.visit n (.expr (.mk (.any bs (.arms arms)) sp))) 1)
    (start : Active (quiet ⟨u,none,sp,none,none⟩ u) s)
    (run : (Check.stepAt (d+3) (.mk (.any bs (.arms arms)) sp) ret).run s = .ok ((),t)) :
    let k := quiet ⟨u,none,sp,none,none⟩ u
    let walk := fun {α : Type} (f : Check.M α) => Walks (typePolicy u sp) k f
    (∀ e, Good k e → walk (Check.exprAt d e none)) →
    (∀ a, Good k a → walk (Check.tyAt d a)) →
    (∀ e, Good k e → walk (Check.stepAt (d+1) e ret)) →
    (∀ b, Good k b → walk (Check.stepBlockAt (d+1) b ret)) →
    ordinarySlot u sp t = ordinarySlot u sp s := by
  intro k walk expr ty step block
  exact anyArmsBeforeWrite room start run
    (fun src => Walks.checkedDomains (typePassive u sp) src expr ty) step block

/-- A pattern and a value may share their span in either recording
mode. A note can set the clash flag without touching the value. -/
theorem patternAtValue {u : Nat} {sp : Span} {s t : Check.St} {ty : Check.Ty}
    {mode : Mode} {owner : Option String}
    (start : Active ⟨⟨u,none,sp,none,none⟩,mode⟩ s)
    (run : (Check.notePat sp ty).run s = .ok ((),t)) :
    ordinarySlot u sp t = ordinarySlot u sp s ∧
    wantSlot ⟨u,owner,sp,none,none⟩ t = wantSlot ⟨u,owner,sp,none,none⟩ s := by
  have read := Walks.notePat (typePassive u sp) sp ty run start
  have want := Walks.notePat (wantPassive ⟨u,owner,sp,none,none⟩) sp ty run start
  exact ⟨ordinaryFrame read.2 (fun call allowed => allowed call),wantFrame want.2⟩

/-- A paid conditional can dispatch a final action branch without
requiring the outer span to be separate from itself. -/
theorem ifActionAtRoot {u n d : Nat} {sp : Span} {ret : Check.Ty}
    {c : SExpr} {yes : _root_.Surface.Block} {other : SExpr} {s t : Check.St}
    (room : Room sp (BodyLimits.Occurrence.visit n (.expr (.mk (.if_ c yes (some other)) sp))) 1)
    (start : Active (quiet ⟨u,none,sp,none,none⟩ u) s)
    (run : (Check.stepAt (d+1) (.mk (.if_ c yes (some other)) sp) ret).run s = .ok ((),t)) :
    let k := quiet ⟨u,none,sp,none,none⟩ u
    let walk := fun {α : Type} (f : Check.M α) => Walks (typePolicy u sp) k f
    (∀ e, Good k e → walk (Check.exprAt d e (some .bool))) →
    (∀ b, Good k b → walk (Check.stepBlockAt d b ret)) →
    (∀ e, Good k e → walk (Check.stepBranchAt d e ret)) →
    ordinarySlot u sp t = ordinarySlot u sp s := by
  intro k walk expr block branch
  have src := BodyHistory.Slots.children (k := k) room rfl
  have out := Walks.ifStepAt src expr block branch run start
  exact ordinaryFrame out.2 (fun call allowed => allowed call)

end ChoiceWrites

section ComprehensionWrites
open BodyHistory.RecordingFrame BodyHistory.Slots

/-- The choose predicate receives Bool even when the enclosing expression
is expected to return Nat. Both value stamps are accounted for. -/
theorem chooseInterval {k : Focus} {d : Nat} {sp : Span} {bs : List SBinder}
    {body : _root_.Surface.Block} {s t : Check.St} {v : Check.V}
    (start : Active k s)
    (src : Good k (_root_.Surface.Expr.mk (.quant .choose bs body) sp))
    (expr : ∀ e, Good k e → Walks (wantPolicy k.key) k (Check.exprAt d e none))
    (ty : ∀ a, Good k a → Walks (wantPolicy k.key) k (Check.tyAt d a))
    (predicate : Good k body →
      Walks (wantPolicy k.key) k (Check.blockAt (d+2) body (some .bool)))
    (run : (Check.exprAt (d+5) (.mk (.quant .choose bs body) sp) (some .nat)).run s = .ok (v,t)) :
    wantSlot k.key t = wantSlot k.key s := by
  have parts : Good k bs ∧ Good k body := src.ofMk
  have binders := Walks.checkedDomains (seq := false) (wantPassive k.key) parts.1 expr ty
  have check := Walks.quantBody (q := .choose) (sp := sp) (want := some .nat)
    (wantPassive k.key) binders (predicate parts.2)
  exact wantFrame (Walks.exprAt (wantValues k.key) src check run start).2

/-- The filter and projection may both record. Only the latter
inherits an expected element type from the enclosing set. -/
theorem filteredSetInterval {k : Focus} {d : Nat} {sp : Span} {bs : List SBinder}
    {project guard : SExpr} {w : Option Check.Ty}
    (binders : Walks (wantPolicy k.key) k (Check.bindersAt d bs false))
    (test : Walks (wantPolicy k.key) k (Check.exprAt d guard (some .bool)))
    (value : Walks (wantPolicy k.key) k (Check.exprAt d project (elementWant w))) :
    Walks (wantPolicy k.key) k (Check.exprBodyAt (d+1)
      (.mk (.setOf project bs (some guard)) sp) w) := by
  apply Walks.comprehension false (wantPassive k.key) binders _ value
  intro f eq
  cases eq
  exact test

/-- Only descendants can write during the map body. The singleton
route consumes the domain hint while the tuple key is checked unhinted. -/
theorem mapBeforeWrite {u n d : Nat} {sp : Span} {bs : List SBinder}
    {key value : SExpr} {w : Option Check.Ty} {s t : Check.St} {v : Check.V}
    (room : Room sp (BodyLimits.Occurrence.visit n (.expr (.mk (.mapOf key value bs) sp))) 1)
    (start : Active (quiet ⟨u,none,sp,none,none⟩ u) s)
    (run : (Check.exprBodyAt (d+2) (.mk (.mapOf key value bs) sp) w).run s = .ok (v,t)) :
    let k := quiet ⟨u,none,sp,none,none⟩ u
    let walk := fun {α : Type} (f : Check.M α) => Walks (typePolicy u sp) k f
    (∀ dom hint, Good k dom → walk (Check.domainWantAt d dom hint)) →
    (∀ xs, Good k xs → walk (Check.bindersAt d xs false)) →
    (∀ e hint, Good k e → walk (Check.exprAt d e hint)) →
    ordinarySlot u sp t = ordinarySlot u sp s := by
  intro k walk domain bindings expr
  have src := BodyHistory.Slots.children (k := k) room rfl
  rw [Check.exprBodyAt.eq_def] at run
  have out := Walks.mapOfAt (sp := sp) (want := w) (typePassive u sp) src
    domain bindings expr run start
  exact ordinaryFrame out.2 (fun call allowed => allowed call)

/-- As in chooseInterval, the predicate and the final destination
are both checked. All three child premises now come from Below. -/
theorem chooseFromBelow {k : Focus} {d : Nat} {sp : Span} {bs : List SBinder}
    {body : _root_.Surface.Block} {s t : Check.St} {v : Check.V}
    (start : Active k s)
    (src : Good k (_root_.Surface.Expr.mk (.quant .choose bs body) sp))
    (ih : BodyExpr.Ordinary.Below (wantPolicy k.key) k.key d)
    (run : (Check.exprAt (d+3) (.mk (.quant .choose bs body) sp) (some .nat)).run s = .ok (v,t)) :
    wantSlot k.key t = wantSlot k.key s := by
  have values := wantValues k.key
  exact wantFrame (Walks.exprAt values src
    (Walks.quantified ih (wantPassive _) values src) run start).2

/-- A supported filtered projection needs no separate binder, filter
or element interval. Exercise both sequence flags at full expression depth. -/
theorem filteredFromBelow (seq : Bool) {k : Focus} {d : Nat} {sp : Span} {bs : List SBinder}
    {project guard : SExpr} {w : Option Check.Ty}
    (ih : BodyExpr.Ordinary.Below (wantPolicy k.key) k.key d)
    (src : Good k (_root_.Surface.Expr.mk
      (if seq then .seqOf project bs (some guard) else .setOf project bs (some guard)) sp)) :
    Walks (wantPolicy k.key) k (Check.exprAt (d+3) (.mk
      (if seq then .seqOf project bs (some guard) else .setOf project bs (some guard)) sp) w) :=
  Walks.exprAt (wantValues _) src (Walks.filtered seq ih (wantPassive _) (wantValues _) src)

end ComprehensionWrites

section ConditionalWrites
open BodyHistory.RecordingFrame BodyHistory.Slots BodyLayout.Conditions

/-- A generated chain may stamp the protected span itself. Its checks
write to the instance table, preserving both ordinary lookups. -/
theorem generatedConditional {u : Nat} {sp : Span} {s t : Check.St} {key : String}
    {first vs last v}
    (start : Active ⟨⟨u,none,sp,none,none⟩,u,some key,true,false⟩ s)
    (run : (close #[sp] first vs last).run s = .ok (v,t)) :
    ordinarySlot u sp t = ordinarySlot u sp s ∧
      wantSlot ⟨u,none,sp,none,none⟩ t = wantSlot ⟨u,none,sp,none,none⟩ s := by
  let r : Address := ⟨u,none,sp,none,none⟩
  let k : Focus := ⟨r,u,some key,true,false⟩
  have src : Good k #[sp] := by
    intro _ _ live
    have collision : some key = none := live.2
    contradiction
  have ty := Walks.conditionalClose (typeValues (r := r) rfl) src run start
  have dest := Walks.conditionalClose (wantValues r) src run start
  exact ⟨ordinaryFrame ty.2 (fun call allowed => allowed call),wantFrame dest.2⟩

/-- The same nested span really is written in an ordinary Boolean chain.
Dropping separation from the stamp rule would lose this distinction. -/
theorem ordinaryConditionalCollision {sp : Span} {s t : Check.St} {v : Check.V}
    (record : s.record = true) (mono : s.inMono = false) (syn : s.synthetic = false)
    (run : (close #[sp] none #[some {ty := .bool}, some {ty := .bool}]
      {ty := .bool}).run s = .ok (v,t)) :
    ordinarySlot s.cur sp t = some .bool := by
  unfold close at run
  obtain ⟨ty,m,join,writes⟩ := BodyHistory.bindRun run
  change Except.ok (Check.Ty.bool,s) = _ at join
  cases join
  rw [StateT.run_bind,StateT.run_get,pure_bind] at writes
  simp only [record,↓reduceIte] at writes
  obtain ⟨_,_,stamp,done⟩ := BodyHistory.bindRun writes
  rw [← Array.forIn_toList] at stamp
  simp only [List.forIn_cons,List.forIn_nil,StateT.run_bind,StateT.run_get,
    StateT.run_pure,StateT.run_set,pure_bind,mono,syn,Bool.false_or,Bool.false_eq_true,↓reduceIte] at stamp
  cases stamp
  cases done
  simp [ordinarySlot]

/-- Target the outer conditional's own slot. There is room for that
occurrence once, so only the nested stamps need disjointness. -/
theorem conditionalBeforeStamp {u n d : Nat} {sp : Span} {w : Option Check.Ty}
    {c : SExpr} {yes : _root_.Surface.Block} {other : SExpr} {s t : Check.St} {v : Check.V}
    (room : Room sp (BodyLimits.Occurrence.visit n (.expr (.mk (.if_ c yes (some other)) sp))) 1)
    (start : Active (quiet ⟨u,none,sp,none,none⟩ u) s)
    (expr : ∀ e hint, Good (quiet ⟨u,none,sp,none,none⟩ u) e →
      Walks (typePolicy u sp) (quiet ⟨u,none,sp,none,none⟩ u) (Check.exprAt d e hint))
    (block : ∀ b hint, Good (quiet ⟨u,none,sp,none,none⟩ u) b →
      Walks (typePolicy u sp) (quiet ⟨u,none,sp,none,none⟩ u) (Check.blockAt d b hint))
    (run : (Check.exprBodyAt (d+2) (.mk (.if_ c yes (some other)) sp) w).run s = .ok (v,t)) :
    ordinarySlot u sp t = ordinarySlot u sp s := by
  rw [Check.exprBodyAt.eq_def] at run
  have src := BodyHistory.Slots.children (k := quiet ⟨u,none,sp,none,none⟩ u) room rfl
  have rules := typeValues (r := ⟨u,none,sp,none,none⟩) rfl
  have out := Walks.ifExprAt expr block rules src run start
  exact ordinaryFrame out.2 (fun call allowed => allowed call)

end ConditionalWrites

open BodyHistory.RecordingFrame in
/-- After the intrinsic probe, a fixed width skips the expected call.
An Int check on the other branch needs no protected-site premise. -/
theorem literalProbeInterval {p : Policy} {k : BodyHistory.Slots.Focus}
    (e : SExpr) (v : Check.V) : Walks p k (literalType e v) := by
  intro b x z run
  rcases literalProbe run with ⟨_,_,rfl⟩ | ⟨_,_,_,meet⟩
  · exact .refl _
  · exact Walks.expectedInt meet

/-- The direct branch works even if introducing an entry variable would
overwrite the receiver. This tests the local entry obligation only. -/
theorem firstEntryReceiver {c : Cx} {Γ : TyEnv} {pos : Span}
    (key : Tm .empty Γ .int) (plain : c.wantAtRec c.unit pos = none)
    (self : c.self = some (c.temp "entry")) (slot : Γ (c.temp "entry") = some .int) :
    EntryValue 2 c (Tm.mapEmpty .int .int) key (.mk .selfValue pos) ∧
    ¬ ∃ a, trAt 2 .empty (Γ.extend (c.temp "entry") (.pair (.map .int .int) .int))
      c.deeper .int (.mk .selfValue pos) = .ok a := by
  constructor
  · change ∃ a, trAt 2 .empty Γ c .int (.mk .selfValue pos) = .ok a
    exact ⟨_,BodyExpr.intAt (BodyExpr.receiver plain self slot)⟩
  · rintro ⟨a,bad⟩
    have read := BodyExpr.receiver (k := 0) (Φ := .empty) (cx := c.deeper) (sp := pos)
      (Γ := Γ.extend (c.temp "entry") (.pair (.map .int .int) .int))
      (τ := .pair (.map .int .int) .int) plain self (by simp [TyEnv.extend])
    simp only [trAt.eq_def,read] at bad
    contradiction

/-- A Bool-keyed map of sets of range values needs just the range
children in the original context and under the generated key set. -/
theorem mapRangeSets {a : BodyLimits.ScanCx} {Φ : FnTyEnv} {Γ : TyEnv}
    {d n count : Nat} {pos : Span} {lo hi : String}
    (size : BodyLimits.sizeOfDomain (domainWalk d) a pos (n+9) .typeDom
      (.map .bool (.set (.range lo hi))) = .ok count)
    (outer : ∀ key ∈ [lo,hi], EndpointInput d (n+5) Φ Γ a a key)
    (inner : ∀ key ∈ [lo,hi], EndpointInput d (n+5) Φ
      (Γ.extend (a.temp "keys") (.set .bool)) a a.deeper key) :
    ∃ u, typeDom (n+9) Φ Γ a (.map .bool (.set (.range lo hi))) =
      .ok ⟨.set (.map .bool (.set .int)),u⟩ := by
  apply scannedTypeDomain size rfl rfl rfl
  rw [TypedInputs.eq_def]
  intro κ ν eq
  cases eq
  refine ⟨?_,?_,?_⟩
  · exact True.intro
  · intro τ eq
    cases eq
    exact ⟨outer lo (.head _),outer hi (.tail _ (.head _))⟩
  · intro τ eq
    cases eq
    exact ⟨inner lo (.head _),inner hi (.tail _ (.head _))⟩

/-- Literal endpoints discharge all four children, including both
translations under the map's generated key set. -/
theorem literalRangeSets {a : BodyLimits.ScanCx} {Φ : FnTyEnv} {Γ : TyEnv}
    {d n count : Nat} {pos : Span} {lo hi : String}
    (size : BodyLimits.sizeOfDomain (domainWalk d) a pos (n+9) .typeDom
      (.map .bool (.set (.range lo hi))) = .ok count)
    (literal : ∀ key ∈ [lo,hi], ∀ e u adjust, a.st.boundExprs.get? key = some (e,u,adjust) →
      PlainEndpoint (endpointCx a key u) e) :
    ∃ u, typeDom (n+9) Φ Γ a (.map .bool (.set (.range lo hi))) =
      .ok ⟨.set (.map .bool (.set .int)),u⟩ := by
  apply mapRangeSets size
  all_goals
    intro key side e u adjust hit _ nonliteral
    exact False.elim (nonliteral (literal key side e u adjust hit))

/-- A stored negative literal uses the outer span. Its saved check
supplies the width even with different scanner and caller contexts. -/
theorem storedNegative {a c : Cx} {Φ : FnTyEnv} {Γ : TyEnv}
    {g : Graph} {model key : String} {d n u : Nat} {i : Int} {s pos : Span} {adj : Bool}
    (hc : Check.checkModel g model true = .ok c.st) (state : c.st = a.st)
    (hit : c.st.boundExprs.get? key =
      some (.mk (.unary .neg (.mk (.int i) s)) pos,u,adj))
    (plain : (endpointCx c key u).wantAtRec u pos = none) :
    EndpointInput d n Φ Γ a c key := by
  apply computedInput hc state hit (by intro _ _ h; cases h)
  intro seen paid
  have lit := seen.literal hc state rfl plain paid
  have visit : EndpointVisit d (n-4) a key :=
    ⟨_,_,adj,by rw [← state]; exact hit,paid⟩
  obtain ⟨k,eq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt visit.room)
  rw [eq]
  exact lit.value

/-- The left literal can be deferred until after the product. Both
value scans are recovered without width or slot survival premises. -/
theorem deferredOperandVisits {a : BodyLimits.ScanCx} {g : Graph} {model : String}
    {d n : Nat} {i : Int} {s pos mul : Span} {y z : SExpr}
    (hc : Check.checkModel g model true = .ok a.st)
    (seen : EndpointInteger a (.mk (.binary .add (.mk (.int i) s)
      (.mk (.binary .mul y z) mul)) pos))
    (scan : domainWalk d a n (.mk (.binary .add (.mk (.int i) s)
      (.mk (.binary .mul y z) mul)) pos) = .ok ()) :
    let k := n - BodyLimits.Failure.charge a pos - 3
    domainWalk (d-1) a k (.mk (.int i) s) = .ok () ∧
    domainWalk (d-1) a k (.mk (.binary .mul y z) mul) = .ok () := by
  obtain ⟨left,right⟩ := seen.widths hc .add (by intro h; contradiction) scan
  exact (arithmeticVisits .add left right scan).2.2

/-- A product inside a sum is translated at the budget supplied
by the outer range scan. The upper bound needs only its hit and
five coercion reads. -/
theorem computedRange {a : BodyLimits.ScanCx} {Φ : FnTyEnv} {Γ : TyEnv}
    {g : Graph} {model lo hi : String} {d n u count : Nat} {i j k : Int}
    {x y z sum mul s : Span} {adj : Bool}
    (hc : Check.checkModel g model true = .ok a.st)
    (size : BodyLimits.sizeOfDomain (domainWalk d) a s n .typeDom (.range lo hi) = .ok count)
    (lower : EndpointInput d n Φ Γ a a lo)
    (hit : a.st.boundExprs.get? hi = some (.mk (.binary .add (.mk (.int i) x)
      (.mk (.binary .mul (.mk (.int j) y) (.mk (.int k) z)) mul)) sum,u,adj))
    (plain : ∀ sp ∈ [x,y,z,sum,mul], (endpointCx a hi u).wantAtRec u sp = none) :
    ∃ v, typeDom n Φ Γ a (.range lo hi) = .ok ⟨.set .int,v⟩ := by
  obtain ⟨one,two⟩ := rangeVisits size
  refine scannedRange rfl one two lower (arithmeticInput hc rfl hit ?_)
  exact .pair .add (by intro h; contradiction) (plain sum (by simp))
    (.literal rfl (plain x (by simp)))
    (.pair .mul (by intro h; contradiction) (plain mul (by simp))
      (.literal rfl (plain y (by simp))) (.literal rfl (plain z (by simp))))

/-- The same endpoint key can supply both sides of a range. Select
one writer from the checker before asking for its recording to survive. -/
theorem sharedEndpointRange {a : Cx} {Φ : FnTyEnv} {Γ : TyEnv}
    {g : Graph} {model key : String} {d n : Nat}
    (hc : Check.checkModel g model true = .ok a.st)
    (scan : EndpointVisit d (n-4) a key) :
    ∃ e u adjust, ∃ w : EndpointWrite a key e u adjust,
      Check.untypedLiteral e = true →
      (endpointCx a key u).wantAtRec u e.sp = none →
      BodyStmt.TypeWrite.Survives (endpointCx a key u) w.after e.sp →
      ∃ v, typeDom n Φ Γ a (.range key key) = .ok ⟨.set .int,v⟩ := by
  obtain ⟨e,u,adjust,hit,paid⟩ := scan
  have seen : EndpointVisit d (n-4) a key := ⟨e,u,adjust,hit,paid⟩
  obtain ⟨w⟩ := endpointWrite (c := a) hc hit
  refine ⟨e,u,adjust,w,?_⟩
  intro lit plain keep
  exact scannedRange rfl seen seen (w.input lit plain keep) (w.input lit plain keep)

/-- A literal lower bound and the sum of two literals at the upper
bound discharge a range of any successfully scanned size. -/
theorem sumEndpointInput {a : BodyLimits.ScanCx} {Φ : FnTyEnv} {Γ : TyEnv}
    {lo hi : String} {e x y : SExpr} {u v d n count : Nat} {pos s : Span} {adj flag : Bool}
    (size : BodyLimits.sizeOfDomain (domainWalk d) a s n .typeDom (.range lo hi) = .ok count)
    (low : EndpointWrite a lo e v flag)
    (literal : Check.untypedLiteral e = true)
    (read : (endpointCx a lo v).wantAtRec v e.sp = none)
    (keep : BodyStmt.TypeWrite.Survives (endpointCx a lo v) low.after e.sp)
    (high : EndpointWrite a hi (.mk (.binary .add x y) pos) u adj)
    (plain : (endpointCx a hi u).wantAtRec u pos = none)
    (left : PlainEndpoint (endpointCx a hi u) x)
    (right : PlainEndpoint (endpointCx a hi u) y) :
    ∃ t, typeDom n Φ Γ a (.range lo hi) = .ok ⟨.set .int,t⟩ := by
  obtain ⟨lower,upper⟩ := rangeVisits size
  exact scannedRange rfl lower upper (low.input literal read keep)
    (high.literalArithmetic rfl .add plain left right)

private theorem productBeforeLiteral {i : Int} {arg pos : Span} {y z : SExpr} {s : Check.St} :
    ¬ BodyExpr.LeftFirst s (.mk (.int i) arg) (.mk (.binary .mul y z) pos) := by
  rintro ⟨_,test,_,probe,no,_⟩
  have answer : (Check.needsContext (.mk (.binary .mul y z) pos)).run s = .ok (false,s) := rfl
  rw [answer] at probe
  cases probe
  exact no rfl

/-- A literal plus a product checks the product first. The left
literal's surviving write is required only after that exact run. -/
theorem rightFirstEndpoint {base c : Cx} {Φ : FnTyEnv} {Γ : TyEnv}
    {key : String} {i : Int} {y z : SExpr} {u d n : Nat} {arg pos root : Span} {adj : Bool}
    (w : EndpointWrite c key
      (.mk (.binary .add (.mk (.int i) arg) (.mk (.binary .mul y z) pos)) root) u adj)
    (state : c.st = base.st)
    (plain : (endpointCx c key u).wantAtRec u root = none)
    (product : (endpointCx c key u).wantAtRec u pos = none)
    (lit : PlainEndpoint (endpointCx c key u) (.mk (.int i) arg))
    (first : PlainEndpoint (endpointCx c key u) y)
    (second : PlainEndpoint (endpointCx c key u) z)
    (survival : ∀ p m, (Check.exprAt (w.depth-6) (.mk (.binary .mul y z) pos) none).run
        { w.before with body := Check.freshBody (.const false) } = .ok (p,m) →
      BodyStmt.TypeWrite.Survives (endpointCx c key u) m pos ∧
      ∀ want v b, BodyExpr.RightFirst { w.before with body := Check.freshBody (.const false) }
        (.mk (.int i) arg) (.mk (.binary .mul y z) pos) p want →
        (Check.exprAt (w.depth-6) (.mk (.int i) arg) want).run m = .ok (v,b) →
        BodyStmt.TypeWrite.Survives (endpointCx c key u) b arg) :
    EndpointInput d n Φ Γ base c key := by
  apply w.arithmeticPair state .add (by intro h; contradiction) plain
  intro side b e want v out position run _
  cases position with
  | lhs order | sibling order _ => exact False.elim (productBeforeLiteral order)
  | rhs _ _ =>
    exact ⟨(survival _ _ run).1,fun scan _ =>
      literalArithmeticValue state .mul product first second scan⟩
  | inferred order prior =>
    exact ⟨(survival _ _ prior).2 _ _ _ order run,fun _ other => False.elim (other lit)⟩

/-- The right product is checked first but gets the smaller value
budget. Survival is needed only at its own write and the subsequent
literal write. -/
theorem rightFirstDifference {base c : Cx} {Φ : FnTyEnv} {Γ : TyEnv}
    {key : String} {i : Int} {y z : SExpr} {u d n : Nat} {arg pos root : Span} {adj : Bool}
    (w : EndpointWrite c key
      (.mk (.binary .sub (.mk (.int i) arg) (.mk (.binary .mul y z) pos)) root) u adj)
    (state : c.st = base.st)
    (plain : (endpointCx c key u).wantAtRec u root = none)
    (product : (endpointCx c key u).wantAtRec u pos = none)
    (lit : PlainEndpoint (endpointCx c key u) (.mk (.int i) arg))
    (first : PlainEndpoint (endpointCx c key u) y)
    (second : PlainEndpoint (endpointCx c key u) z)
    (survival : ∀ p m, (Check.exprAt (w.depth-6) (.mk (.binary .mul y z) pos) none).run
        { w.before with body := Check.freshBody (.const false) } = .ok (p,m) →
      BodyStmt.TypeWrite.Survives (endpointCx c key u) m pos ∧
      ∀ want v b, BodyExpr.RightFirst { w.before with body := Check.freshBody (.const false) }
        (.mk (.int i) arg) (.mk (.binary .mul y z) pos) p want →
        (Check.exprAt (w.depth-6) (.mk (.int i) arg) want).run m = .ok (v,b) →
        BodyStmt.TypeWrite.Survives (endpointCx c key u) b arg) :
    EndpointInput d n Φ Γ base c key := by
  apply w.subtractionPair state (by intro h; contradiction) plain
  constructor
  · intro _ _ _ _ order
    exact False.elim (productBeforeLiteral order)
  · intro p l q r want order rhs lhs _ _
    obtain ⟨prod,next⟩ := survival _ _ rhs
    exact ⟨⟨next _ _ _ order lhs,fun _ other => False.elim (other lit)⟩,
      ⟨prod,fun paid _ => literalArithmeticValue state .mul product first second paid⟩⟩

/-- A product on the left of a difference uses the larger value
budget. Neither operand needs an assumed translation. -/
theorem productDifferenceEndpoint {base c : Cx} {Φ : FnTyEnv} {Γ : TyEnv}
    {key : String} {x y z : SExpr} {u d n : Nat} {pos root : Span} {adj : Bool}
    (w : EndpointWrite c key
      (.mk (.binary .sub (.mk (.binary .mul x y) pos) z) root) u adj)
    (state : c.st = base.st)
    (plain : (endpointCx c key u).wantAtRec u root = none)
    (product : (endpointCx c key u).wantAtRec u pos = none)
    (width : bvAt (endpointCx c key u) pos = none)
    (first : PlainEndpoint (endpointCx c key u) x)
    (second : PlainEndpoint (endpointCx c key u) y)
    (third : PlainEndpoint (endpointCx c key u) z) :
    EndpointInput d n Φ Γ base c key := by
  apply w.subtraction state plain width third.2.2
  · exact fun scan _ => literalArithmeticValue state .mul product first second scan
  · exact fun _ other => False.elim (other third)

/-- Three ordinary literals need survival at the two pair checks and
the final sibling check, with no expression check at the prefix. -/
theorem threeDifferences {base c : Cx} {Φ : FnTyEnv} {Γ : TyEnv}
    {key : String} {x y z : SExpr} {u d n : Nat} {part root : Span} {adj : Bool}
    (w : EndpointWrite c key (.mk (.binary .sub
      (.mk (.binary .sub x y) part) z) root) u adj)
    (state : c.st = base.st) (single : BodyExpr.sameLeft .sub x ≠ true)
    (plain : (endpointCx c key u).wantAtRec u root = none)
    (skip : (endpointCx c key u).wantAtRec u part = none ∧ bvAt (endpointCx c key u) part = none)
    (one : PlainEndpoint (endpointCx c key u) x)
    (two : PlainEndpoint (endpointCx c key u) y)
    (three : PlainEndpoint (endpointCx c key u) z)
    (writes : ∀ {side s e want v a}, BodyExpr.PairPosition (w.depth-6)
      { w.before with body := Check.freshBody (.const false) } x y side s e want →
      (Check.exprAt (w.depth-6) e want).run s = .ok (v,a) →
      BodyStmt.TypeWrite.Survives (endpointCx c key u) a e.sp)
    (last : ∀ p m q t, DifferenceRun (w.depth-5)
      { w.before with body := Check.freshBody (.const false) } (.mk (.binary .sub x y) part) p m →
      (Check.exprAt (w.depth-5) z (some (Check.siblingTy p.ty))).run m = .ok (q,t) →
      BodyStmt.TypeWrite.Survives (endpointCx c key u) t z.sp) :
    EndpointInput d n Φ Γ base c key := by
  apply w.subtractionChain state rfl
  intro i raw m depth _ _
  rw [depth] at writes last
  rw [DifferenceInputs.eq_1,ite_eq_left (by rfl)]
  refine ⟨plain,skip.2,?_⟩
  intro p a l r h q t prefixRun _ _ _ third _
  refine ⟨?_,last p a q t prefixRun third,fun _ other => False.elim (other three)⟩
  rw [DifferenceInputs.eq_1,ite_eq_right single]
  refine ⟨skip.1,?_,?_⟩
  · intro _ _ _ _ order lhs rhs _ _
    exact ⟨⟨writes (.lhs order) lhs,fun _ other => False.elim (other one)⟩,
      ⟨writes (.sibling order lhs) rhs,fun _ other => False.elim (other two)⟩⟩
  · intro _ _ _ _ _ order rhs lhs _ _
    exact ⟨⟨writes (.inferred order rhs) lhs,fun _ other => False.elim (other one)⟩,
      ⟨writes (.rhs order rhs) rhs,fun _ other => False.elim (other two)⟩⟩

/-- The checker visits three leaves in order and skips the prefix sum.
The width and coercion of that prefix are reads, never invented writes. -/
theorem threeTermEndpoint {base c : Cx} {Φ : FnTyEnv} {Γ : TyEnv}
    {key : String} {i : Int} {y z : SExpr} {u d n : Nat} {arg part root : Span} {adj : Bool}
    (w : EndpointWrite c key (.mk (.binary .add
      (.mk (.binary .add (.mk (.int i) arg) y) part) z) root) u adj)
    (state : c.st = base.st)
    (plain : (endpointCx c key u).wantAtRec u root = none)
    (skip : (endpointCx c key u).wantAtRec u part = none ∧ bvAt (endpointCx c key u) part = none)
    (one : PlainEndpoint (endpointCx c key u) (.mk (.int i) arg))
    (two : PlainEndpoint (endpointCx c key u) y)
    (three : PlainEndpoint (endpointCx c key u) z)
    (writes : ∀ v a p b q t,
      (Check.exprAt (w.depth-4) (.mk (.int i) arg) none).run
        { w.before with body := Check.freshBody (.const false) } = .ok (v,a) →
      (Check.exprAt (w.depth-4) y (some .int)).run a = .ok (p,b) →
      (Check.exprAt (w.depth-4) z (some .int)).run b = .ok (q,t) →
      BodyStmt.TypeWrite.Survives (endpointCx c key u) a arg ∧
      BodyStmt.TypeWrite.Survives (endpointCx c key u) b y.sp ∧
      BodyStmt.TypeWrite.Survives (endpointCx c key u) t z.sp) :
    EndpointInput d n Φ Γ base c key := by
  apply w.arithmeticChain state .add rfl
  intro h raw last depth _ _
  rw [depth] at writes
  have ne : h+4 ≠ h := by omega
  rw [ChainInputs.eq_def,ite_eq_right ne]
  refine ⟨plain,?_⟩
  intro j v b q prefixTree third _ _
  cases prefixTree with
  | leaf atomic => exact False.elim (atomic rfl)
  | branch left second _ _ =>
    cases left with
    | leaf _ first _ =>
      obtain ⟨keepX,keepY,keepZ⟩ := writes _ _ _ _ _ _ first second third
      refine ⟨fun _ => skip.2,?_,keepZ,fun _ no => False.elim (no three)⟩
      rw [ChainInputs.eq_def,ite_eq_right ne]
      refine ⟨skip.1,?_⟩
      intro j _ _ _ earlier run _ _
      cases earlier with
      | leaf _ check _ =>
        rw [first] at check
        cases check
        rw [second] at run
        cases run
        rw [ChainInputs.eq_def,ite_eq_left rfl]
        exact ⟨fun bad => False.elim (bad rfl),⟨keepX,fun _ no => False.elim (no one)⟩,
          keepY,fun _ no => False.elim (no two)⟩

namespace ScanExample

private def x : _root_.Surface.Ident := ⟨"x",10,11⟩
private def y : _root_.Surface.Ident := ⟨"y",12,13⟩
private def first := boolBinder x x.span
private def second := boolBinder y y.span
private def truth : SExpr := .mk (.bool true) ⟨20,21⟩
private def test : SExpr := .mk (.unary .not truth) ⟨19,21⟩
private def key : SExpr := .mk (.path ⟨[x],14,15⟩) ⟨14,15⟩
private def keys : SExpr := .mk
  (.tuple [key,.mk (.path ⟨[y],16,17⟩) ⟨16,17⟩]) ⟨13,18⟩
private def ctx : Cx :=
  let state : Check.St := {
    units := #[], model := default
    patTy := Std.HashMap.ofList [((0,10,11),.bool),((0,12,13),.bool)]
    resAt := Std.HashMap.ofList [((0,14,15),.local_ "x"),((0,16,17),.local_ "y")] }
  { st := state, unit := 0, fn := "f", key := "f", stack := ["f"] }

private def success (run : BodyLimits.Result) : Decidable (run = .ok ()) :=
  match run with
  | .ok () => .isTrue rfl
  | .error _ => .isFalse nofun

private def fits (n : Nat) (kind : _root_.Surface.ExprKind) : Bool :=
  @decide (BodyLimits.Scanned 6 ctx n (.value (.mk kind ⟨9,22⟩)))
    (by unfold BodyLimits.Scanned; exact success _)

#eval show IO Unit from do
  let bs := [first,second]
  -- At six the projection fits but the filter still needs one more unit.
  unless fits 6 (.setOf truth bs none) && !fits 6 (.setOf truth bs (some test)) &&
      fits 7 (.setOf truth bs (some test)) do
    throw <| IO.userError "unexpected set filter allowance"
  -- Only the set goes through trUnion for a single name.
  unless !fits 3 (.mapOf key truth [first]) && fits 4 (.mapOf key truth [first]) &&
      !fits 4 (.setOf truth [first] none) && fits 5 (.setOf truth [first] none) do
    throw <| IO.userError "unexpected name-key domain allowance"
  let empty : SExpr := .mk (.tuple []) ⟨13,18⟩
  if fits 10 (.mapOf key truth [second]) || fits 10 (.mapOf key truth bs) ||
      fits 10 (.mapOf empty truth []) then
    throw <| IO.userError "unexpected map key shape"
  -- The key fits at nine. The value loses one unit to the empty projection suffix.
  let deep : SExpr := .mk (.unary .not test) ⟨18,21⟩
  unless fits 9 (.mapOf keys test bs) && !fits 9 (.mapOf keys deep bs) &&
      fits 10 (.mapOf keys deep bs) do
    throw <| IO.userError "unexpected tuple-map value allowance"
  IO.println "Verified set filter and map key fuel boundaries"

/- The second binder loses one unit. The lower and upper records
supply different owners and units, even under the same parent. -/
#eval show IO Unit from do
  let lo : SExpr := .mk (.int 2) ⟨30,31⟩
  let hi : SExpr := .mk (.int 6) ⟨34,35⟩
  let ty := Check.Ty.range "lo" "hi"
  let binder : SBinder := .mk (.mk (.path ⟨[y],y.span⟩) y.span)
    (.type (.mk (.range lo hi false) ⟨30,35⟩)) ⟨12,35⟩
  let start := { ctx.st with
    patTy := ctx.st.patTy.insert (0,12,13) ty
    boundNames := Std.HashMap.ofList [("lo",{ ctx.st.boundInfo "lo" with owner := "L" }),
      ("hi",{ ctx.st.boundInfo "hi" with owner := "H" })]
    boundExprs := ctx.st.boundExprs.insert "lo" (lo,1,false) }
  let st := { start with boundExprs := start.boundExprs.insert "hi" (hi,0,true) }
  let run := fun (s : Check.St) n =>
    let c : BodyLimits.ScanCx := { ctx with st := s, source := Thunk.mk fun _ => some s }
    BodyLimits.domains (domainWalk 6) c n .set [first,binder]
  let .error ⟨.limit .bodyFuel,1,"L",⟨30,31⟩,_⟩ := run st 7
    | throw <| IO.userError "range fuel did not reach the recorded lower site"
  let .error ⟨.missingRecord,0,"f",⟨12,35⟩,_⟩ := run start 8
    | throw <| IO.userError "a missing upper record did not stop at the binder"
  let clash := { st with monoClash := st.monoClash.insert ("H",0,34,35) }
  let .error ⟨.limit .siteConflict,0,"H",⟨34,35⟩,_⟩ := run clash 8
    | throw <| IO.userError "the upper visit missed its own record owner"
  let .ok true := run st 8
    | throw <| IO.userError "the endpoints should share the residual fuel"
  let translate := fun n => typeDom n .empty (fun _ => none) { ctx with st } ty
  let .error _ := translate 4 | throw <| IO.userError "range translated without endpoint fuel"
  let .ok result := translate 5 | throw <| IO.userError "range failed with endpoint fuel"
  let .rangeSet (.intLit 2) (.intLit 5) := result.tm.e
    | throw <| IO.userError "exclusive upper bound was not decremented once"
  IO.println "Verified typed range endpoint visits"

  -- The first range has three units. The second occurrence of
  -- each key is two dispatches deeper, inside a set.
  let a : BodyLimits.ScanCx := { ctx with st, source := Thunk.mk fun _ => some st }
  for t in [Check.Ty.tuple [ty,.set ty],.map ty (.set ty)] do
    let targets := (BodyLayout.Sizing.ofType a 9 .typeDom t).targets
    unless targets == [("lo",3),("hi",3),("lo",1),("hi",1)] do
      throw <| IO.userError "a nested range lost its occurrence budget"
    let size := fun n => BodyLimits.sizeOfDomain (domainWalk 6) a y.span n .typeDom t
    let .error ⟨.limit .bodyFuel,1,"L",⟨30,31⟩,_⟩ := size 8
      | throw <| IO.userError "the first visit masked the deeper lower bound"
    let .ok _ := size 9 | throw <| IO.userError "nested endpoints did not fit at nine"
    let .ok _ := typeDom 9 .empty (fun _ => none) a t
      | throw <| IO.userError "nested domain translation failed at the scanned allowance"
  -- Even a zero product must visit the remaining components.
  let empty := Check.Ty.range "hi" "lo"
  let product := Check.Ty.tuple [empty,.set ty]
  let size := fun n => BodyLimits.sizeOfDomain (domainWalk 6) a y.span n .typeDom product
  let .error ⟨.limit .bodyFuel,1,"L",⟨30,31⟩,_⟩ := size 8
    | throw <| IO.userError "an empty factor skipped the second range"
  let .ok 0 := size 9 | throw <| IO.userError "empty product has a nonzero size"
  IO.println "Verified nested range endpoint visits"

private def plainBound (c : Cx) (e : SExpr) : Bool :=
  @decide (PlainEndpoint c e) (by unfold PlainEndpoint; infer_instance)

#eval show IO Unit from do
  let digit : SExpr := .mk (.int 3) ⟨41,42⟩
  let neg : SExpr := .mk (.unary .neg digit) ⟨40,42⟩
  let st := { ctx.st with
    boundNames := ctx.st.boundNames.insert "lo" { ctx.st.boundInfo "lo" with owner := "L" }
    boundExprs := ctx.st.boundExprs.insert "lo" (neg,1,false)
    monoTy := ctx.st.monoTy.insert ("L",1,41,42) (.bv false 8) }
  let saved := fun (s : Check.St) => endpointCx { ctx with st := s } "lo" 1
  let run := fun (s : Check.St) n => trBound n .empty (fun _ => none) { ctx with st := s } "lo"
  unless plainBound (saved st) neg && !plainBound (saved st) digit do
    throw <| IO.userError "direct negation should read only its outer span"
  let .error _ := run st 2 | throw <| IO.userError "trBound bypassed its expression budget"
  let .ok (v,false) := run st 3 | throw <| IO.userError "negated literal needed a second visit"
  let .intLit (-3) := v.e | throw <| IO.userError "negated literal lost its sign"
  let bits := { st with monoTy := st.monoTy.insert ("L",1,40,42) (.bv false 8) }
  let coerced := { st with monoWant := st.monoWant.insert ("L",1,40,42) .nat }
  for s in [bits,coerced] do
    if plainBound (saved s) neg then
      throw <| IO.userError "a specialized width or coercion bypassed the endpoint obligation"
    let .error _ := run s 3 | throw <| IO.userError "unexpected plain integer translation"
  if plainBound (saved st) (.mk (.unary .neg neg) ⟨39,42⟩) then
    throw <| IO.userError "nested negation still requires a child translation"
  IO.println "Verified plain integer endpoint translations"

#eval show IO Unit from do
  let input := { ctx.st with
    units := #[default,default], record := true, cur := 1, inMono := true, within := some "First" }
  let sp : Span := ⟨50,51⟩
  let .ok (k,one) := (Check.boundConstAt 8 (.mk (.int 6) sp) true).run input
    | throw <| IO.userError "exclusive bound check failed"
  let later := { one with cur := 0, within := some "Later" }
  let .ok (j,two) := (Check.boundConstAt 8 (.mk (.int 5) ⟨60,61⟩) false).run later
    | throw <| IO.userError "equivalent inclusive bound check failed"
  let some (.mk (.int 5) saved,1,false) := two.boundExprs.get? j
    | throw <| IO.userError "shared bound lost its folded payload or unit"
  unless k == j && saved == sp && two.boundOwner j == "First" do
    throw <| IO.userError "later reference displaced the original bound"
  let first := endpointCx { ctx with st := two } j 1
  let some .int := first.tyAtRec 1 saved | throw <| IO.userError "lost the checked integer type"
  unless plainBound first (.mk (.int 5) saved) do
    throw <| IO.userError "folded endpoint lost its ordinary read"
  let run := fun (s : Check.St) key =>
    trBound 3 .empty (fun _ => none) { ctx with st := s, key := "Later" } key
  let other := { two with monoWant := two.monoWant.insert ("Later",0,60,61) .nat }
  let .ok (v,false) := run other j | throw <| IO.userError "read the later specialization"
  let .intLit 5 := v.e | throw <| IO.userError "exclusive bound was decremented twice"
  let clash := { two with monoWant := two.monoWant.insert ("First",1,50,51) .nat }
  let .error _ := run clash j | throw <| IO.userError "ignored the original coercion"
  let bottom : Int := -(2^63)
  let .ok (m,last) := (Check.boundConstAt 8 (.mk (.int bottom) ⟨70,90⟩) true).run two
    | throw <| IO.userError "minimum exclusive bound check failed"
  let .ok (hi,true) := run last m | throw <| IO.userError "minimum bound folded too early"
  let .intLit i := hi.e | throw <| IO.userError "minimum bound was not an integer"
  unless i == bottom do throw <| IO.userError "minimum bound changed before exclusion"
  let (lo',hi') := exclBounds v hi
  let .intLit 1 := lo'.e | throw <| IO.userError "missing empty range lower endpoint"
  let .intLit 0 := hi'.e | throw <| IO.userError "minimum bound underflowed"
  IO.println "Verified folded and shared range endpoint writes"

#eval show IO Unit from do
  let input := { ctx.st with
    units := #[default,default], record := true, cur := 1, inMono := true, within := some "Sum" }
  let x : SExpr := .mk (.int 3) ⟨91,92⟩
  let y : SExpr := .mk (.int 4) ⟨95,96⟩
  let sum : SExpr := .mk (.binary .add x y) ⟨91,96⟩
  let .ok (j,st) := (Check.boundConstAt 24 sum true).run input
    | throw <| IO.userError "computed bound check failed"
  let c := { ctx with st := st }
  let run := fun n => trBound n .empty (fun _ => none) c j
  let .error _ := run 5 | throw <| IO.userError "computed endpoint bypassed its child budget"
  let .ok (v,true) := run 6 | throw <| IO.userError "computed endpoint lost its exclusion flag"
  let .ok (.int 7) := TypedTLA.evalM elabCfg .empty (fun _ => none) v.e
    | throw <| IO.userError "the sum changed before exclusion"
  IO.println "Verified computed integer endpoint fuel"
  let walk := fun (s : Check.St) depth fuel =>
    domainWalk depth (boundScope { ctx with st := s } j 1) fuel sum
  let .error ⟨.limit .bodyFuel,1,"Sum",⟨91,92⟩,_⟩ := walk st 2 3
    | throw <| IO.userError "short scan missed the first ordinary operand"
  let .ok () := walk st 2 4 | throw <| IO.userError "four units did not cover both operands"
  let .error ⟨.limit .bodyFuel,1,"Sum",⟨91,92⟩,_⟩ := walk st 1 4
    | throw <| IO.userError "ordinary operand was not visited at the next depth"
  let coerced := { st with monoWant := st.monoWant.insert ("Sum",1,91,96) .nat }
  let .error ⟨.limit .bodyFuel,1,"Sum",⟨91,92⟩,_⟩ := walk coerced 2 4
    | throw <| IO.userError "parent coercion did not reduce operand fuel"
  let .ok () := walk coerced 2 5 | throw <| IO.userError "parent coercion was charged twice"
  let bits := { st with monoTy := st.monoTy.insert ("Sum",1,91,92) (.bv false 8) }
  let .error ⟨.limit .bodyFuel,1,"Sum",⟨95,96⟩,_⟩ := walk bits 2 3
    | throw <| IO.userError "immediate left literal hid the short right operand"
  let both := { bits with monoTy := bits.monoTy.insert ("Sum",1,95,96) (.bv false 8) }
  let .ok () := walk both 1 3 | throw <| IO.userError "immediate literals required a value visit"
  IO.println "Verified arithmetic operand visits and width shortcuts"

#eval show IO Unit from do
  let input := { ctx.st with
    units := #[default,default], record := true, cur := 1, inMono := true, within := some "Pair" }
  let x : SExpr := .mk (.int 4) ⟨101,102⟩
  let y : SExpr := .mk (.int 5) ⟨105,106⟩
  let z : SExpr := .mk (.int 6) ⟨109,110⟩
  let product : SExpr := .mk (.binary .mul y z) ⟨105,110⟩
  let upper : SExpr := .mk (.binary .add x product) ⟨101,110⟩
  let .ok (j,st) := (Check.boundConstAt 32 upper false).run input
    | throw <| IO.userError "right-first bound check failed"
  let c := { ctx with st := st }
  let walk := fun depth fuel => domainWalk depth (boundScope c j 1) fuel upper
  let .error ⟨.limit .bodyFuel,1,"Pair",⟨105,106⟩,_⟩ := walk 3 6
    | throw <| IO.userError "short scan missed the product's first operand"
  let .ok () := walk 3 7 | throw <| IO.userError "sum reused the product's allowance"
  let .error _ := trBound 8 .empty (fun _ => none) c j
    | throw <| IO.userError "nested term skipped a conversion"
  let .ok (v,false) := trBound 9 .empty (fun _ => none) c j
    | throw <| IO.userError "nested sum exceeded the scanned allowance"
  let .ok (.int 34) := TypedTLA.evalM elabCfg .empty (fun _ => none) v.e
    | throw <| IO.userError "nested sum changed its value"
  let mul : SExpr := .mk (.binary .mul x y) ⟨101,106⟩
  let lower : SExpr := .mk (.binary .add mul z) ⟨101,110⟩
  let .ok (l,other) := (Check.boundConstAt 32 lower false).run input
    | throw <| IO.userError "left-first bound check failed"
  let left := { ctx with st := other }
  let scope := boundScope left l 1
  let .error ⟨.limit .bodyFuel,1,"Pair",⟨101,102⟩,_⟩ := domainWalk 3 scope 6 lower
    | throw <| IO.userError "left product did not use the smaller visit"
  let .ok () := domainWalk 3 scope 7 lower | throw <| IO.userError "left product lost fuel"
  let .ok (w,false) := trBound 9 .empty (fun _ => none) left l
    | throw <| IO.userError "left-first sum failed at the scanned budget"
  let .ok (.int 26) := TypedTLA.evalM elabCfg .empty (fun _ => none) w.e
    | throw <| IO.userError "left-first sum changed its value"
  IO.println "Verified nested arithmetic endpoint visits"

#eval show IO Unit from do
  let input := { ctx.st with
    units := #[default,default], record := true, cur := 1, inMono := true, within := some "Chain" }
  let x : SExpr := .mk (.int 4) ⟨111,112⟩
  let y : SExpr := .mk (.int 5) ⟨115,116⟩
  let z : SExpr := .mk (.int 6) ⟨119,120⟩
  let prefixSum : SExpr := .mk (.binary .add x y) ⟨111,116⟩
  let sum : SExpr := .mk (.binary .add prefixSum z) ⟨111,120⟩
  let .ok (j,st) := (Check.boundConstAt 32 sum false).run input
    | throw <| IO.userError "flattened sum check failed"
  let c := { ctx with st := st }
  let owner := endpointCx c j 1
  let none := owner.tyAtRec 1 prefixSum.sp
    | throw <| IO.userError "flattened prefix was checked as a value"
  for e in [x,y,z,sum] do
    let some .int := owner.tyAtRec 1 e.sp | throw <| IO.userError "lost an actual integer write"
  let scan := fun (s : Check.St) n => domainWalk 3 (boundScope { c with st := s } j 1) n sum
  let .error ⟨.limit .bodyFuel,1,"Chain",⟨111,112⟩,_⟩ := scan st 6
    | throw <| IO.userError "scan bypassed the flattened prefix"
  let .ok () := scan st 7 | throw <| IO.userError "scan demanded a skipped type write"
  let run := fun (s : Check.St) => trBound 9 .empty (fun _ => none) { c with st := s } j
  let .ok (v,false) := run st | throw <| IO.userError "flattened sum exceeded its budget"
  let .ok (.int 15) := TypedTLA.evalM elabCfg .empty (fun _ => none) v.e
    | throw <| IO.userError "flattened sum changed its value"
  let bits := { st with monoTy := st.monoTy.insert ("Chain",1,111,116) (.bv false 8) }
  let .ok () := scan bits 7 | throw <| IO.userError "unexpected conflict at a skipped span"
  let .error _ := run bits | throw <| IO.userError "ignored the width at the skipped prefix"
  let nat := { st with monoWant := st.monoWant.insert ("Chain",1,111,116) .nat }
  let .error ⟨.limit .bodyFuel,1,"Chain",⟨111,112⟩,_⟩ := scan nat 7
    | throw <| IO.userError "skipped prefix did not pay its coercion"
  IO.println "Verified flattened arithmetic endpoint visits"

#eval show IO Unit from do
  let input := { ctx.st with
    units := #[default,default], record := true, cur := 1, inMono := true, within := some "Diff" }
  let x : SExpr := .mk (.int 4) ⟨121,122⟩
  let y : SExpr := .mk (.int 5) ⟨125,126⟩
  let z : SExpr := .mk (.int 6) ⟨129,130⟩
  let lhs : SExpr := .mk (.binary .sub (.mk (.binary .mul x y) ⟨121,126⟩) z) ⟨121,130⟩
  let rhs : SExpr := .mk (.binary .sub x (.mk (.binary .mul y z) ⟨125,130⟩)) ⟨121,130⟩
  let .ok (kl,sl) := (Check.boundConstAt 32 lhs false).run input
    | throw <| IO.userError "left product subtraction check failed"
  let .ok (kr,sr) := (Check.boundConstAt 32 rhs false).run input
    | throw <| IO.userError "right product subtraction check failed"
  let l := { ctx with st := sl }
  let r := { ctx with st := sr }
  let left := fun n => domainWalk 3 (boundScope l kl 1) n lhs
  let right := fun n => domainWalk 3 (boundScope r kr 1) n rhs
  let .error ⟨.limit .bodyFuel,1,"Diff",⟨121,122⟩,_⟩ := left 5
    | throw <| IO.userError "short left product did not stop at its first factor"
  let .ok () := left 6 | throw <| IO.userError "left value paid for an extra conversion"
  let .error ⟨.limit .bodyFuel,1,"Diff",⟨125,126⟩,_⟩ := right 6
    | throw <| IO.userError "right operand bypassed its expected type"
  let .ok () := right 7 | throw <| IO.userError "right product lost fuel"
  let .error _ := trBound 7 .empty (fun _ => none) l kl
    | throw <| IO.userError "short left subtraction translated"
  let .ok (a,false) := trBound 8 .empty (fun _ => none) l kl
    | throw <| IO.userError "left subtraction exceeded its visit"
  let .ok (.int 14) := TypedTLA.evalM elabCfg .empty (fun _ => none) a.e
    | throw <| IO.userError "left subtraction changed its value"
  let .error _ := trBound 8 .empty (fun _ => none) r kr
    | throw <| IO.userError "short right subtraction translated"
  let .ok (b,false) := trBound 9 .empty (fun _ => none) r kr
    | throw <| IO.userError "right subtraction exceeded its visit"
  let .ok (.int (-26)) := TypedTLA.evalM elabCfg .empty (fun _ => none) b.e
    | throw <| IO.userError "right subtraction changed its value"
  let bits := { sl with monoTy := sl.monoTy.insert ("Diff",1,129,130) (.bv false 8) }
  let changed := boundScope { l with st := bits } kl 1
  let .error ⟨.limit .bodyFuel,1,"Diff",⟨121,122⟩,_⟩ := domainWalk 3 changed 6 lhs
    | throw <| IO.userError "right width did not switch the left operand to an expected type"
  let .ok () := domainWalk 3 changed 7 lhs
    | throw <| IO.userError "width probe charged the left operand twice"
  IO.println "Verified asymmetric subtraction endpoint visits"
  let sets : SExpr := .mk (.binary .sub (.mk (.set [x]) ⟨120,123⟩)
    (.mk (.set [z]) ⟨128,131⟩)) ⟨120,131⟩
  let .ok (value,_) := (Check.exprAt 31 sets none).run input
    | throw <| IO.userError "set difference did not check without the integer expectation"
  let .set _ := value.ty | throw <| IO.userError "set difference lost its set type"
  let .error err := (Check.boundConstAt 32 sets false).run input
    | throw <| IO.userError "set difference was accepted as an integer bound"
  let ⟨120,131⟩ := err.span
    | throw <| IO.userError "expected the integer mismatch at the whole set difference"
  IO.println "Verified subtraction endpoint operand types"

#eval show IO Unit from do
  let input := { ctx.st with
    units := #[default,default], record := true, cur := 1, inMono := true, within := some "Minus" }
  let x : SExpr := .mk (.int 9) ⟨131,132⟩
  let y : SExpr := .mk (.int 5) ⟨135,136⟩
  let z : SExpr := .mk (.int 3) ⟨139,140⟩
  let pair : SExpr := .mk (.binary .sub x y) ⟨131,136⟩
  let diff : SExpr := .mk (.binary .sub pair z) ⟨131,140⟩
  let .ok (j,st) := (Check.boundConstAt 32 diff false).run input
    | throw <| IO.userError "subtraction chain check failed"
  let c := { ctx with st := st }
  let owner := endpointCx c j 1
  let none := owner.tyAtRec 1 pair.sp
    | throw <| IO.userError "the initial subtraction unexpectedly has its own write"
  let walk := fun n => domainWalk 3 (boundScope c j 1) n diff
  let .error ⟨.limit .bodyFuel,1,"Minus",⟨135,136⟩,_⟩ := walk 5
    | throw <| IO.userError "short chain did not stop at the first right operand"
  let .ok () := walk 6 | throw <| IO.userError "subtraction chain lost left value fuel"
  let .error _ := trBound 7 .empty (fun _ => none) c j
    | throw <| IO.userError "short subtraction chain translated"
  let .ok (a,false) := trBound 8 .empty (fun _ => none) c j
    | throw <| IO.userError "subtraction chain exceeded its visit"
  let .ok (.int 1) := TypedTLA.evalM elabCfg .empty (fun _ => none) a.e
    | throw <| IO.userError "subtraction chain changed associativity"
  IO.println "Verified flattened subtraction visits"

private def sumDomain (ty : Check.Ty) : Except BodyLimits.Problem Bool :=
  let st := { ctx.st with tyAt := ctx.st.tyAt.insert (0,14,15) ty }
  let c : BodyLimits.ScanCx := { ctx with st, source := Thunk.mk fun _ => some st }
  BodyLimits.domains (fun _ _ _ => .ok ()) c 4 .sum
    [.mk (.mk (.path ⟨[x],x.span⟩) x.span) (.in_ key) x.span]

#eval show IO Unit from do
  let predicate : _root_.Surface.Block := .mk [] test ⟨18,22⟩
  let number : _root_.Surface.Block := .mk [] (.mk (.int 1) ⟨20,21⟩) ⟨18,22⟩
  unless !fits 5 (.quant .choose [first] predicate) && fits 6 (.quant .choose [first] predicate) &&
      !fits 3 (.quant .sum [first] number) && fits 4 (.quant .sum [first] number) do
    throw <| IO.userError "unexpected choose or sum block allowance"
  let .mk _ dom pos := first
  let tuple : SBinder := .mk (.mk (.tuple []) pos) dom pos
  if fits 10 (.quant .choose [] predicate) || fits 10 (.quant .choose [tuple] predicate) ||
      fits 10 (.quant .sum [first,second] number) then
    throw <| IO.userError "expected a single name in choose or sum"
  -- Hold the visit and binder fixed. Only the recorded operand type changes.
  let .ok true := sumDomain (.set .bool)
    | throw <| IO.userError "set sum did not reach its body"
  let .error { kind := .limit .sequenceSum, .. } := sumDomain (.seq .bool)
    | throw <| IO.userError "expected the sequenceSum limit"
  IO.println "Verified choose and sum binder, fuel and sequence controls"

private def draw (secondKey : Bool) : SBinder :=
  let fn : SExpr := .mk (.path ⟨[⟨"maps",30,34⟩],30,34⟩) ⟨30,34⟩
  let d : SExpr := .mk (.set [truth,.mk (.bool secondKey) ⟨35,36⟩]) ⟨34,37⟩
  let r : SExpr := .mk (.set [test]) ⟨37,41⟩
  let call : SExpr := .mk (.call fn [.mk none d,.mk none r]) ⟨30,42⟩
  .mk (.mk (.path ⟨[x],x.span⟩) x.span) (.in_ call) ⟨10,42⟩

private def actionFits (n : Nat) (bs : List SBinder) (body : _root_.Surface.AnyBody) : Bool :=
  @decide (BodyLimits.Scanned 6 ctx n (.action (.mk (.any bs body) ⟨9,22⟩)))
    (by unfold BodyLimits.Scanned; exact success _)

#eval show IO Unit from do
  unless !actionFits 1 [] (.arms []) && actionFits 2 [] (.arms []) &&
      !actionFits 3 [] (.arms [truth]) && actionFits 4 [] (.arms [truth]) do
    throw <| IO.userError "unexpected empty any dispatch allowance"
  unless !actionFits 4 [first] (.arms []) && actionFits 5 [first] (.arms []) &&
      !actionFits 6 [first] (.arms [test,test]) && actionFits 7 [first] (.arms [test,test]) do
    throw <| IO.userError "unexpected allowance after a typed binder"
  -- A duplicate key makes one pick. Distinct keys force a second value-set visit.
  unless !actionFits 10 [draw true] (.arms []) && actionFits 11 [draw true] (.arms []) &&
      !actionFits 11 [draw false] (.arms []) && actionFits 12 [draw false] (.arms []) do
    throw <| IO.userError "unexpected allowance for closed maps picks"
  IO.println "Verified any arm and closed map allowances"
  -- The same two binders in opposite orders. Only the indexed cost
  -- of the closed map draw is tight at twelve units.
  unless actionFits 12 [draw false,second] (.arms []) &&
      !actionFits 12 [second,draw false] (.arms []) &&
      actionFits 13 [second,draw false] (.arms []) do
    throw <| IO.userError "map draw did not spend the preceding binder's unit"
  IO.println "Verified indexed choice draw"

#eval show IO Unit from do
  let start := { ctx.st with units := #[default], record := true }
  let read := fun (st : Check.St) (x : SExpr) => ({ ctx with st } : Cx).tyAtRec ctx.unit x.sp
  let fn : SExpr := .mk (.path ⟨[⟨"maps",21,25⟩],21,25⟩) ⟨21,25⟩
  let ks : SExpr := .mk (.set [.mk (.bool true) ⟨27,31⟩]) ⟨26,32⟩
  let vs : SExpr := .mk (.set [.mk (.int 5) ⟨35,36⟩]) ⟨34,37⟩
  let call := fun label => _root_.Surface.Expr.mk
    (.call fn [.mk label ks,.mk none vs]) ⟨21,38⟩
  let e := call none
  let ty := Check.Ty.set (.map .bool .int)
  let .ok (_,mid) := (Check.exprAt 24 ks none).run start
    | throw (IO.userError "map key domain must check in the initial state")
  let .ok (_,last) := (Check.exprBodyAt 26 e none).run start
    | throw (IO.userError "the intrinsic maps body failed")
  let .ok (v,out) := (Check.exprAt 28 e none).run start
    | throw (IO.userError "the enclosing maps check failed")
  unless v.ty == ty && read mid ks == some (.set .bool) && read mid vs == none &&
      read last ks == some (.set .bool) && read last vs == some (.set .int) &&
      read last e == none && read out e == some ty do
    throw (IO.userError "the map operands and outer call must record in order")
  let .ok (annotated,_) := (Check.exprAt 28 e (some ty)).run start
    | throw (IO.userError "the matching one_of map annotation was rejected")
  unless annotated.ty == ty do
    throw (IO.userError "the matching map annotation changed the checked type")
  let .error _ := (Check.exprAt 28 e (some (.set (.map .int .bool)))).run start
    | throw (IO.userError "the map draw accepted swapped key and value types")
  let named := call (some ⟨"keys",26,30⟩)
  let .some _ := mapsBinder (.mk (.mk (.path ⟨[x],x.span⟩) x.span) (.in_ named) ⟨10,38⟩)
    | throw (IO.userError "the syntax test should still recognize the named draw")
  let .error _ := (Check.exprAt 28 named none).run start
    | throw (IO.userError "the maps checker must reject a named argument")
  IO.println "Verified checked draw operands"

private def braces (type : Check.Ty) (n : Nat) : BodyLimits.Result :=
  let c := { ctx with st.tyAt := ctx.st.tyAt.insert (0,9,22) type }
  BodyLimits.boundVisit { c with source := Thunk.mk fun _ => none } n (.mk (.set []) ⟨9,22⟩)

#eval show IO Unit from do
  let .error { kind := .limit .bodyFuel, .. } := braces (.set .bool) 1
    | throw (IO.userError "empty braces lost the list terminator charge")
  let .ok () := braces (.set .bool) 2 | throw (IO.userError "empty set rejected")
  let .ok () := braces (.map .bool .bool) 2 | throw (IO.userError "empty map rejected")
  let .error { kind := .limit .emptyLiteralType, .. } := braces .int 2
    | throw (IO.userError "empty braces at Int missed emptyLiteralType")
  unless fits 6 (.set [test,truth]) && !fits 6 (.set [truth,test]) &&
      !fits 6 (.set [test,test]) && fits 7 (.set [test,test]) do
    throw (IO.userError "set elements lost their position-dependent fuel")
  let pair := (truth,test)
  let simple := (truth,truth)
  unless fits 6 (.map [(test,truth),simple]) && !fits 6 (.map [simple,(test,truth)]) &&
      fits 6 (.map [pair,simple]) && !fits 6 (.map [simple,pair]) &&
      !fits 6 (.map [pair,pair]) && fits 7 (.map [pair,pair]) do
    throw (IO.userError "map keys or values lost their position-dependent fuel")
  IO.println "Verified empty braces and literal entry allowances"

#eval show IO Unit from do
  let empty : SExpr := .mk (.set []) ⟨23,25⟩
  let full : SExpr := .mk (.set [truth]) ⟨26,32⟩
  let xs := [empty,full,full]
  let .error _ := (Check.exprAt 24 empty none).run ctx.st
    | throw (IO.userError "empty braces unexpectedly inferred a type")
  let .ok (some 1,_) := (findPivot xs).run ctx.st
    | throw (IO.userError "set checker did not select the first typed element")
  let .ok (([_,_,_],.set .bool),_) := (Check.sameTypeAt 25 xs none).run ctx.st
    | throw (IO.userError "prechecked set element did not supply the empty element type")
  IO.println "Verified set inference past empty braces"

private def memberFits (n : Nat) (bits : Bool) (kind : _root_.Surface.ExprKind) : Bool :=
  let a : SExpr := .mk (if bits then .bitVec "1u8" else .int 1) ⟨30,33⟩
  let b : SExpr := .mk kind ⟨34,48⟩
  let t : Check.Ty := if bits then .bv false 8 else .int
  let c := { ctx with st.tyAt := Std.HashMap.ofList [
    ((0,30,33),t),((0,34,48),.set t),((0,36,37),t)] }
  @decide (BodyLimits.Scanned 8 c n (.value (.mk (.binary .in_ a b) ⟨30,48⟩)))
    (by unfold BodyLimits.Scanned; exact success _)

#eval show IO Unit from do
  let one : SExpr := .mk (.int 1) ⟨36,37⟩
  let two : SExpr := .mk (.int 2) ⟨41,42⟩
  let pair := _root_.Surface.ExprKind.set [one,one]
  unless !memberFits 5 true pair && memberFits 6 true pair &&
      !memberFits 6 false pair && memberFits 7 false pair do
    throw (IO.userError "membership lost the direct bit-vector set path")
  unless !memberFits 4 true (.set []) && memberFits 5 true (.set []) do
    throw (IO.userError "empty bit-vector set bypassed ordinary translation")
  unless !memberFits 3 false (.range one two false) && memberFits 4 false (.range one two false) do
    throw (IO.userError "range membership lost the endpoint allowance")
  IO.println "Verified membership scan branches"

#eval show IO Unit from do
  let st := { ctx.st with units := #[default], record := true }
  let lo : SExpr := .mk (.int 1) ⟨36,37⟩
  let hi : SExpr := .mk (.int 3) ⟨41,42⟩
  let probe : SExpr := .mk (.int 2) ⟨30,31⟩
  let bits : SExpr := .mk (.bitVec "2u8") ⟨30,33⟩
  let .ok ({ty := .bv false 8, ..},_) := (Check.exprAt 24 bits none).run st
    | throw (IO.userError "the fixed-width control does not check in isolation")
  for inc in [false,true] do
    let domain : SExpr := .mk (.range lo hi inc) ⟨35,42⟩
    let check := fun x => (Check.binaryAt 24 .in_ x domain none ⟨30,42⟩).run st
    let .ok ({ty := .bool, ..},z) := check probe
      | throw (IO.userError "integer membership in a range did not check")
    let c := { ctx with st := z }
    let some (.set .int) := c.tyAtRec c.unit domain.sp
      | throw (IO.userError "missing range type")
    for x in [lo,hi,probe] do
      let some .int := c.tyAtRec c.unit x.sp
        | throw (IO.userError "missing integer operand type")
    let none := bvAt c probe.sp <|> bvAt c domain.sp
      | throw (IO.userError "integer range selected a fixed width")
    let .error _ := check bits
      | throw (IO.userError "integer range accepted a fixed-width probe")
  IO.println "Verified range probe writes"

#eval show IO Unit from do
  let start := { ctx.st with units := #[default], record := true }
  let byte := Ty.bv .signed .w8
  let Γ : TyEnv := fun _ => none
  let one : SExpr := .mk (.int 1) ⟨31,32⟩
  let neg : SExpr := .mk (.unary .neg one) ⟨30,32⟩
  let fixed : SExpr := .mk (.bitVec "2i8") ⟨37,40⟩
  let keys : SExpr := .mk (.set [fixed]) ⟨36,41⟩
  let index : SExpr := .mk (.bitVec "2i8") ⟨2,5⟩
  let table : SExpr := .mk (.map [(index,.mk (.bool true) ⟨8,12⟩)]) ⟨1,13⟩
  for x in [one,neg] do
    let .error msg := trAt 0 .empty Γ ctx byte x
      | throw (IO.userError "bit-vector argument skipped the expected-type charge")
    unless msg == exhausted do throw (IO.userError msg)
    let _ ← IO.ofExcept (trAt 1 .empty Γ ctx byte x)
    let .error short := trAt 1 .empty Γ ctx .int x
      | throw (IO.userError "ordinary integer argument skipped the value charge")
    unless short == exhausted do throw (IO.userError short)
    let member : SExpr := .mk (.binary .in_ x keys) ⟨30,41⟩
    let lookup : SExpr := .mk (.method table ⟨"contains_key",14,26⟩ [.mk none x]) ⟨1,33⟩
    for e in [member,lookup] do
      let (v,z) ← IO.ofExcept (((Check.exprAt 32 e none).run start).mapError (·.msg))
      let c := { ctx with st := z }
      unless v.ty == .bool && c.tyAtRec c.unit x.sp == some (.bv true 8) do
        throw (IO.userError "probe failed to take its signed key type")
      let result ← IO.ofExcept (tr 12 .empty Γ c e)
      unless result.ty == .bool do throw (IO.userError "wrong translated probe type")
  IO.println "Verified fixed-width membership arguments"

#eval show IO Unit from do
  let start := { ctx.st with units := #[default], record := true }
  let test := fun (probe : _root_.Surface.ExprKind) (items : List SExpr)
      (literal contextual : Bool) (ty : Check.Ty) => do
    let l : SExpr := .mk probe ⟨30,33⟩
    let r : SExpr := .mk (.set items) ⟨37,45⟩
    let e : SExpr := .mk (.binary .in_ l r) ⟨30,45⟩
    let (needs,_) ← IO.ofExcept (((Check.needsContext r).run start).mapError (·.msg))
    unless Check.literalSet r == literal && needs == contextual do
      throw (IO.userError "membership control reached the wrong checker order")
    let (v,z) ← IO.ofExcept (((Check.exprAt 32 e none).run start).mapError (·.msg))
    let c := { ctx with st := z }
    unless v.ty == .bool && c.tyAtRec c.unit l.sp == some ty &&
        c.tyAtRec c.unit r.sp == some (.set ty) do
      throw (IO.userError "membership lost an operand type")
    let result ← IO.ofExcept (tr 12 .empty (fun _ => none) c e)
    unless result.ty == .bool do throw (IO.userError "membership did not translate at Bool")
    let prior := { start with
      within := some c.key, inMono := true
      wantAt := start.wantAt.insert (0,30,33) .nat
      monoWant := start.monoWant.insert (c.key,0,37,45) .bool }
    let (_,post) ← IO.ofExcept (((Check.exprAt 32 e none).run prior).mapError (·.msg))
    let read := ({ c with st := post } : Cx).wantAtRec 0
    unless read l.sp == some .nat && read r.sp == some .bool && read e.sp == none do
      throw (IO.userError "membership changed a prior coercion or the outer destination")
  let integers : List SExpr := [.mk (.int 1) ⟨38,39⟩,.mk (.int 2) ⟨41,42⟩]
  test (.int 1) integers true false .int
  test (.bitVec "1u8") integers true false (.bv false 8)
  test (.bool true) [] false true .bool
  test (.bitVec "1u8") [] false true (.bv false 8)
  test (.bool true) [.mk (.bool false) ⟨38,43⟩] false false .bool
  test (.int 1) [.mk (.bitVec "1u8") ⟨38,41⟩] false false (.bv false 8)
  IO.println "Verified all membership check orders"

#eval show IO Unit from do
  let start := { ctx.st with units := #[default], record := true }
  let first : SExpr := .mk (.bitVec "2i8") ⟨38,41⟩
  let neg : SExpr := .mk (.unary .neg (.mk (.int 1) ⟨44,45⟩)) ⟨43,45⟩
  let fixed : SExpr := .mk (.bitVec "1i8") ⟨43,46⟩
  for (last,n) in [(neg,6),(fixed,7)] do
    let xs := [first,last]
    let domain : SExpr := .mk (.set xs) ⟨37,47⟩
    let e : SExpr := .mk (.binary .in_ (.mk (.int 1) ⟨32,33⟩) domain) ⟨32,47⟩
    let .ok (some 0,_) := (findPivot xs).run start
      | throw (IO.userError "expected the first signed literal to be prechecked")
    let (_,z) ← IO.ofExcept (((Check.exprAt 32 e none).run start).mapError (·.msg))
    let c : Cx := { ctx with st := z }
    let scan : BodyLimits.ScanCx := { c with source := Thunk.mk fun _ => some z }
    for x in xs do
      unless c.tyAtRec c.unit x.sp == some (.bv true 8) do
        throw (IO.userError "missing signed type at a set element")
    let .error { kind := .limit .bodyFuel, .. } := BodyLimits.boundVisit scan (n-1) e
      | throw (IO.userError "the short membership budget should fail the scan")
    let .ok () := BodyLimits.boundVisit scan n e
      | throw (IO.userError "the exact membership budget should pass the scan")
    let .error short := tr (n-1) .empty (fun _ => none) c e
      | throw (IO.userError "the last set element lost its fuel charge")
    unless short == exhausted do throw (IO.userError short)
    let result ← IO.ofExcept (tr n .empty (fun _ => none) c e)
    unless result.ty == .bool do throw (IO.userError "wrong mixed-set probe type")
  IO.println "Verified membership element fuel"

/- A deliberately overlapping receiver distinguishes the two value
contexts. The first entry and the visibly fresh key cannot take the
guarded branch. The duplicate must take it. -/
#eval show IO Unit from do
  let start := { ctx.st with
    units := #[default], record := true
    body := {ctx := .fn, hasSelf := true, selfTy := .int} }
  let alias := ctx.temp "entry"
  let Γ := TyEnv.extend (fun _ => none) alias .int
  let value : SExpr := .mk .selfValue ⟨48,52⟩
  let first : SExpr := .mk (.int 1) ⟨31,32⟩
  let zero : SExpr := .mk (.int 0) ⟨35,36⟩
  for (n,fresh) in [(2,true),(1,false)] do
    let key : SExpr := .mk (.int n) ⟨44,45⟩
    let e : SExpr := .mk (.map [(first,zero),(key,value)]) ⟨30,53⟩
    let (v,z) ← IO.ofExcept (((Check.exprAt 32 e none).run start).mapError (·.msg))
    unless v.ty == .map .int .int do throw (IO.userError "unexpected map layout")
    let c := { ctx with st := z, self := some alias }
    let empty := Tm.mapEmpty (Φ := .empty) (Γ := Γ) .int .int
    let a ← IO.ofExcept (trAt 6 .empty Γ c .int key)
    unless (entryChoice empty a).val do throw (IO.userError "guard on empty prefix")
    let m ← IO.ofExcept (trEntries 8 .empty Γ c .int .int [(first,zero)] empty)
    unless (entryChoice m a).val == fresh do
      throw (IO.userError "value branch ignored the translated prefix")
    let _ ← IO.ofExcept (trAt 6 .empty Γ c .int value)
    let .error "translator: an expression has the wrong type" :=
        trAt 6 .empty (Γ.extend alias (.pair (.map .int .int) .int)) c.deeper .int value
      | throw (IO.userError "entry binding did not distinguish the two receiver contexts")
    if fresh then
      let _ ← IO.ofExcept (tr 9 .empty Γ c e)
      pure ()
    else
      let .error "translator: an expression has the wrong type" := tr 9 .empty Γ c e
        | throw (IO.userError "duplicate key missed the guard")
      pure ()
    let ordinary := { c with self := some "receiver" }
    let _ ← IO.ofExcept (tr 9 .empty (TyEnv.extend (fun _ => none) "receiver" .int) ordinary e)
    pure ()
  IO.println "Verified map entry branch contexts"

#eval show IO Unit from do
  let start := { ctx.st with
    units := #[default], record := true
    body := {ctx := .fn, hasSelf := true, selfTy := .nat} }
  let check := fun (kind : _root_.Surface.ExprKind) (expected : Check.Ty) (layout : Ty) => do
    let e : SExpr := .mk kind ⟨30,65⟩
    let (v,z) ← IO.ofExcept (((Check.exprAt 48 e none).run start).mapError (·.msg))
    unless v.ty == expected do throw (IO.userError "unexpected sibling join")
    let c := { ctx with st := z, self := some "receiver" }
    let Γ := TyEnv.extend (fun _ => none) "receiver" .int
    let result ← IO.ofExcept (tr 18 .empty Γ c e)
    unless result.ty == layout do throw (IO.userError "sibling join changed the layout")
  let self := fun i => _root_.Surface.Expr.mk .selfValue ⟨i,i+4⟩
  let key : SExpr := .mk (.int 3) ⟨47,48⟩
  let value : SExpr := .mk (.int 4) ⟨56,57⟩
  let first := (self 31,self 39)
  check (.map [first,(key,self 56)]) (.map .int .nat) (.map .int .int)
  check (.map [first,(self 47,value)]) (.map .nat .int) (.map .int .int)
  check (.set [self 31,self 47]) (.set .nat) (.set .int)
  check (.set [self 31,key]) (.set .int) (.set .int)
  let left : SExpr := .mk (.tuple [self 32,self 39]) ⟨31,44⟩
  let right : SExpr := .mk (.tuple [key,self 56]) ⟨46,61⟩
  check (.set [left,right]) (.set (.tuple [.int,.int])) (.set (.pair .int .int))
  IO.println "Verified independent sibling layouts"

#eval show IO Unit from do
  let start := { ctx.st with units := #[default], record := true }
  let read := fun (st : Check.St) (x : SExpr) => ({ ctx with st } : Cx).tyAtRec ctx.unit x.sp
  let empty : SExpr := .mk (.set []) ⟨11,13⟩
  let first : SExpr := .mk (.set [.mk (.bool true) ⟨16,20⟩]) ⟨15,21⟩
  let last : SExpr := .mk (.set [.mk (.bool false) ⟨24,29⟩]) ⟨23,30⟩
  let xs := [empty,first,last]
  let .ok (some 1,a) := (findPivot xs).run start
    | throw (IO.userError "the first nonempty element must supply the pivot")
  let .ok (v,s) := (Check.exprAt 24 first none).run a
    | throw (IO.userError "the pivot must check before the loop")
  let p := some (1,v)
  let .ok (h,b) := (setLoop 24 xs p [0] (setSeed none p)).run s
    | throw (IO.userError "empty braces must check under the pivot expectation")
  let .ok (_,z) := (setLoop 24 xs p [1,2] h).run b
    | throw (IO.userError "pivot reuse or final fresh check failed")
  let t := some (Check.Ty.set .bool)
  unless a.record && b.record && read s first == t && read s empty == none &&
      read b empty == t && read b last == none && read z last == t do
    throw (IO.userError "the pivot write, loop prefix and fresh write must be distinguishable")
  let x : SExpr := .mk (.int 7) ⟨31,32⟩
  let y : SExpr := .mk (.bool false) ⟨35,40⟩
  let .ok (expect,b) := (pairLoop 24 [(x,y)] (firstPair none)).run start
    | throw (IO.userError "initial pair failed")
  let k : SExpr := .mk (.int 9) ⟨41,42⟩
  let v : SExpr := .mk (.bool true) ⟨45,49⟩
  let .ok (_,m) := (Check.exprAt 24 k expect.1).run b
    | throw (IO.userError "second key failed")
  let .ok (_,u) := (Check.exprAt 24 v expect.2.1).run m
    | throw (IO.userError "second value failed")
  unless b.record && m.record && read b y == some .bool && read b k == none &&
      read m k == some .int && read m v == none && read u v == some .bool do
    throw (IO.userError "map key and value must see distinct recording states")
  IO.println "Verified literal recording positions"

#eval show IO Unit from do
  let b := { ctx.st with units := #[default], cur := 0, record := true }
  let left : SExpr := .mk (.bool true) ⟨11,15⟩
  let right : SExpr := .mk (.bool true) ⟨24,28⟩
  let a : SExpr := .mk (.int 1) ⟨18,19⟩
  let x : SExpr := .mk (.int 2) ⟨31,32⟩
  let y : SExpr := .mk (.int 3) ⟨34,35⟩
  let first : SExpr := .mk (.set [a]) ⟨17,20⟩
  let last : SExpr := .mk (.set [x,y]) ⟨30,36⟩
  let e : SExpr := .mk (.map [(left,first),(right,last)]) ⟨10,37⟩
  let (_,z) ← IO.ofExcept (((Check.exprAt 32 e none).run b).mapError (·.msg))
  let c := { ctx with st := z }
  let Γ : TyEnv := fun _ => none
  let empty := Tm.mapEmpty (Φ := .empty) (Γ := Γ) .bool (.set .int)
  let m ← IO.ofExcept (trEntries 12 .empty Γ c .bool (.set .int) [(left,first)] empty)
  let key ← IO.ofExcept (trAt 10 .empty Γ c .bool right)
  if (entryChoice m key).val then throw (IO.userError "the repeated key must guard the nested set")
  let result ← IO.ofExcept (tr 13 .empty Γ c e)
  unless result.ty == .map .bool (.set .int) do
    throw (IO.userError "guarded set translation changed the map layout")
  let prior := { b with
    inMono := true, within := some c.key
    wantAt := (b.wantAt.insert (0,18,19) .nat).insert (0,31,32) .int
    monoWant := b.monoWant.insert (c.key,0,31,32) .nat }
  let (_,post) ← IO.ofExcept (((Check.exprAt 32 e none).run prior).mapError (·.msg))
  let read := ({ c with st := post } : Cx).wantAtRec 0
  unless read a.sp == some .nat && read x.sp == some .nat && read y.sp == none &&
      post.wantAt.get? (0,31,32) == some .int && post.monoWant.get? (c.key,0,18,19) == none do
    throw (IO.userError "nested checking changed a prior destination, fallback or missing lookup")
  IO.println "Verified nested literal coercion tables"

#eval show IO Unit from do
  let base := { ctx.st with
    units := #[default], record := true, cur := 0
    body := {ctx := .fn, hasSelf := true, selfTy := .int} }
  let here := guardNeedle.sp
  let there : Span := ⟨12,16⟩
  let read := fun (st : Check.St) => ({ctx with st} : Cx).wantAtRec 0
  for (mono,synthetic) in [(false,false),(true,false),(false,true)] do
    let b := {base with inMono := mono, synthetic, within := some ctx.key}
    let step := fun (ret : Check.Ty) (tail : SExpr) =>
      IO.ofExcept (((BodyStmt.steps (checkDepth-1) ret [guardTest] tail).run b).mapError (·.msg))
    let (_,different) ← step .nat (.mk .selfValue there)
    let (_,same) ← step .nat (.mk .selfValue here)
    let (_,nested) ← step (.tuple [.nat]) (.mk (.tuple [.mk .selfValue there]) ⟨11,17⟩)
    let target := fun (s : Check.St) (sp : Span) =>
      (s.wantAt.get? (0,sp.lo,sp.hi),s.monoWant.get? (ctx.key,0,sp.lo,sp.hi))
    let written : Option Check.Ty × Option Check.Ty :=
      if mono || synthetic then (none,some .nat) else (some .nat,none)
    unless target different there == written && target nested there == written &&
        read different here == none && read nested here == none &&
        read different guardSet.sp == none && read different ⟨8,9⟩ == none &&
        read different ⟨2,10⟩ == none && target same here == written && read same here == some .nat do
      throw (IO.userError "the guard must see exactly a same-address narrowing")
    let other := ({ctx with st := same, key := "other"} : Cx).wantAtRec 0 here
    unless other == (if mono || synthetic then none else some .nat) do
      throw (IO.userError "only an ordinary destination may cross instance keys")
  IO.println "Verified pointwise guard destination frame"

#eval show IO Unit from do
  let base := { ctx.st with
    units := #[default], cur := 0, record := true
    within := some ctx.key, body := {ctx := .fn, hasSelf := true, selfTy := .int}}
  let sp : Span := ⟨32,36⟩
  let site := (0,sp.lo,sp.hi)
  for (mono,syn) in [(true,false),(false,true),(true,true),(false,false)] do
    let active := mono || syn
    let b := {base with inMono := mono, synthetic := syn}
    let (_,z) ← IO.ofExcept (((Check.exprAt 12 (.mk .selfValue sp) (some .nat)).run b).mapError (·.msg))
    let (_,lit) ← IO.ofExcept (((Check.exprAt 12 (.mk (.int 3) sp) (some .nat)).run b).mapError (·.msg))
    let ordinary := fun (t : Check.Ty) => if active then none else some t
    let keyed := fun (t : Check.Ty) => if active then some t else none
    unless z.tyAt.get? site == ordinary .int && z.wantAt.get? site == ordinary .nat &&
        z.monoTy.get? (ctx.key,site) == keyed .int && z.monoWant.get? (ctx.key,site) == keyed .nat &&
        lit.tyAt.get? site == ordinary .nat && lit.monoTy.get? (ctx.key,site) == keyed .nat &&
        lit.wantAt.get? site == none && lit.monoWant.get? (ctx.key,site) == none do
      throw (IO.userError "the same span must record at exactly the active mode's address")
  IO.println "Verified generated same-span recordings"

#eval show IO Unit from do
  let b := { ctx.st with
    units := #[default], record := true, cur := 0
    body := {ctx := .fn, hasSelf := true, selfTy := .int} }
  let x : SExpr := .mk (.int 3) ⟨2,3⟩
  let domain : SExpr := .mk (.set [.mk (.int 3) ⟨8,9⟩]) ⟨7,10⟩
  let guard : SStmt := .require (.mk (.binary .in_ x domain) ⟨2,10⟩) ⟨0,11⟩
  let tail : SExpr := .mk .selfValue ⟨12,16⟩
  let (_,before) ← IO.ofExcept (((actionHeads 24 [guard]).run b).mapError (·.msg))
  let (_,same) ← IO.ofExcept (((BodyStmt.steps 24 .int [guard] tail).run b).mapError (·.msg))
  let (_,narrow) ← IO.ofExcept (((BodyStmt.steps 24 .nat [guard] tail).run b).mapError (·.msg))
  unless before.tyAt.get? (0,2,10) == some .bool && before.tyAt.get? (0,12,16) == none &&
      same.tyAt.get? (0,12,16) == some .int && same.wantAt.get? (0,12,16) == none &&
      narrow.wantAt.get? (0,12,16) == some .nat do
    throw (IO.userError "only the narrowing return should record a receiver coercion")
  IO.println "Verified action guard and receiver coercions"

#eval show IO Unit from do
  let b := { ctx.st with
    units := #[default], cur := 0, record := true, within := some ctx.key, inMono := true
    wantAt := ctx.st.wantAt.insert (0,3,4) .nat
    monoWant := ctx.st.monoWant.insert (ctx.key,0,21,25) .bool }
  let pat := fun (sp : Span) => _root_.Surface.Pattern.mk (.path ⟨[⟨"x",sp⟩],sp⟩) sp
  let first : SStmt := .let_ (pat ⟨0,1⟩) none (.mk (.int 1) ⟨3,4⟩) ⟨0,4⟩
  let fn : SExpr := .mk (.path ⟨[⟨"one_of",⟨13,19⟩⟩],⟨13,19⟩⟩) ⟨13,19⟩
  let domain : SExpr := .mk (.set [.mk (.bool true) ⟨21,25⟩]) ⟨20,26⟩
  let draw : SStmt := .let_ (pat ⟨9,10⟩) none (.mk (.call fn [.mk none domain]) ⟨13,27⟩) ⟨9,27⟩
  let (_,mid) ← IO.ofExcept (((actionHeads 24 [first]).run b).mapError (·.msg))
  let (_,after) ← IO.ofExcept (((actionHeads 24 [first,draw]).run b).mapError (·.msg))
  unless (BodyBindings.visible mid "x").map Prod.fst == some .int &&
      (BodyBindings.visible after "x").map Prod.fst == some .bool &&
      after.wantAt.get? (0,3,4) == some .nat && after.monoWant.get? (ctx.key,0,21,25) == some .bool &&
      after.monoWant.get? (ctx.key,0,3,4) == none do
    throw (IO.userError "the draw must shadow x while preserving both destinations")
  IO.println "Verified action draw shadowing and coercions"

#eval show IO Unit from do
  let base := { ctx.st with units := #[default], record := true, cur := 0, patTy := ∅, resAt := ∅ }
  let name : Ident := ⟨"x",4,5⟩
  let (_,start) ← IO.ofExcept (((Check.bind "x" (.set .int)).run base).mapError (·.msg))
  let read := fun (s : Span) => _root_.Surface.Expr.mk (.path ⟨[⟨"x",s⟩],s⟩) s
  let domain := read ⟨6,7⟩
  let arm := read ⟨9,10⟩
  let block := _root_.Surface.Block.mk [] (read ⟨13,14⟩) ⟨12,15⟩
  let binder : SBinder := .mk (.mk (.path ⟨[name],name.span⟩) name.span) (.in_ domain) ⟨4,7⟩
  let site : Span := ⟨0,16⟩
  let run := fun (kind : _root_.Surface.ExprKind) =>
    IO.ofExcept (((Check.stepAt 24 (.mk kind site) .nat).run start).mapError (·.msg))
  let (_,draw) ← run (.random name domain block)
  let (_,arms) ← run (.any [binder] (.arms [arm,.mk (.block block) ⟨12,15⟩]))
  let (_,single) ← run (.any [binder] (.block block))
  for last in [draw,arms,single] do
    unless last.tyAt.get? (0,6,7) == some (.set .int) &&
        last.tyAt.get? (0,13,14) == some .int && last.wantAt.get? (0,13,14) == some .nat &&
        last.tyAt.get? (0,0,16) == none && last.wantAt.get? (0,0,16) == none &&
        (BodyBindings.visible last "x").map Prod.fst == some (.set .int) do
      throw (IO.userError "the choice must narrow the bound x inside its scope and restore the outer set")
  unless arms.wantAt.get? (0,9,10) == some .nat && single.wantAt.get? (0,9,10) == none do
    throw (IO.userError "both any arms must retain their own coercions")
  let (_,hit) ← run (.any [binder] (.arms [read site]))
  unless hit.wantAt.get? (0,0,16) == some .nat do
    throw (IO.userError "a same-span any arm must reach the protected destination")
  IO.println "Verified any and random recording intervals"

#eval show IO Unit from do
  let base := { ctx.st with units := #[default], record := true, cur := 0, patTy := ∅, resAt := ∅ }
  let (_,start) ← IO.ofExcept (((Check.bind "x" .int).run base).mapError (·.msg))
  let read := fun (s : Span) => _root_.Surface.Expr.mk (.path ⟨[⟨"x",s⟩],s⟩) s
  let test : SExpr := .mk (.bool true) ⟨1,2⟩
  let first := _root_.Surface.Block.mk [] (read ⟨4,5⟩) ⟨3,6⟩
  let second := _root_.Surface.Block.mk [] (read ⟨10,11⟩) ⟨9,12⟩
  let on : _root_.Surface.Arm := .mk (.mk (.bool true) ⟨17,18⟩) (read ⟨19,20⟩) ⟨17,20⟩
  let off : _root_.Surface.Arm := .mk (.mk (.bool false) ⟨21,22⟩) (read ⟨23,24⟩) ⟨21,24⟩
  let tail := fun arms => _root_.Surface.Expr.mk (.match_ (.mk (.bool false) ⟨15,16⟩) arms) ⟨13,25⟩
  let action := fun other => _root_.Surface.Expr.mk (.if_ test first
    (some (.mk (.if_ (.mk (.bool false) ⟨7,8⟩) second other) ⟨6,26⟩))) ⟨0,27⟩
  let run := fun other => (Check.stepAt 24 (action other) .nat).run start
  let (_,last) ← IO.ofExcept ((run (some (tail [on,off]))).mapError (·.msg))
  for i in [4,10,19,23] do
    unless last.tyAt.get? (0,i,i+1) == some .int && last.wantAt.get? (0,i,i+1) == some .nat do
      throw (IO.userError "every conditional and match arm must retain its own narrowing")
  for span in [(0,0,27),(0,6,26),(0,13,25)] do
    unless last.tyAt.get? span == none && last.wantAt.get? span == none do
      throw (IO.userError "an action branch must not stamp its wrapper")
  if (run none).isOk || (run (some (tail [on]))).isOk then
    throw (IO.userError "incomplete action branches cannot form a committed interval")
  IO.println "Verified conditional and match action recordings"

#eval show IO Unit from do
  let base := { ctx.st with
    units := #[default], record := true, cur := 0, within := some "caller", stepped := ∅
    callables := ctx.st.callables.insert "go" (.action [.nat] .bool) }
  let (_,start) ← IO.ofExcept (((Check.bind "x" .int).run base).mapError (·.msg))
  let read : SExpr := .mk (.path ⟨[⟨"x",31,32⟩],⟨31,32⟩⟩) ⟨31,32⟩
  let call : SExpr := .mk (.call (.mk (.path ⟨[⟨"go",1,3⟩],⟨1,3⟩⟩) ⟨1,3⟩)
    [.mk none read]) ⟨1,33⟩
  let table : SExpr := .mk (.map [(.mk (.int 2) ⟨2,3⟩,.mk (.bool true) ⟨8,12⟩)]) ⟨1,13⟩
  let method : SExpr := .mk (.method table ⟨"contains_key",14,26⟩ [.mk none read]) ⟨1,33⟩
  let run := fun e => IO.ofExcept (((Check.stepAt 32 e .bool).run start).mapError (·.msg))
  let (_,hit) ← run call
  unless hit.stepped.get? "caller" == some ["go"] && hit.tyAt.get? (0,1,33) == none &&
      hit.wantAt.get? (0,31,32) == some .nat do
    throw (IO.userError "an action call must narrow its argument without stamping the call")
  let .ok (none,mid) := (Check.actionCallAt 31 method).run start
    | throw (IO.userError "a builtin method should miss the action probe")
  let (_,miss) ← run method
  unless (mid.tyAt.get? (0,1,13)).isSome && mid.tyAt.get? (0,1,33) == none &&
      miss.tyAt.get? (0,1,13) == mid.tyAt.get? (0,1,13) &&
      miss.tyAt.get? (0,1,33) == some .bool && miss.stepped.get? "caller" == none do
    throw (IO.userError "a missed probe must record the receiver before the value fallback")
  IO.println "Verified action call and value fallback recordings"

#eval show IO Unit from do
  let key := "Box<Int>::put"
  let base := { ctx.st with
    units := #[default], cur := 0, record := true, within := some "caller"
    genericStructs := .ofList [("Box",(⟨⟨"Box",60,63⟩,[⟨"T",64,65⟩],[],[],⟨60,68⟩⟩,0))] }
  let (_,start) ← IO.ofExcept (((Check.bind "x" .int).run base).mapError (·.msg))
  let arg : SExpr := .mk (.path ⟨[⟨"x",17,18⟩],⟨17,18⟩⟩) ⟨17,18⟩
  let int := TypeExpr.mk (.path ⟨[⟨"Int",5,8⟩],⟨5,8⟩⟩ []) ⟨5,8⟩
  let callee : SExpr := .mk (.genericPath ⟨[⟨"Box",0,3⟩],⟨0,3⟩⟩ [int] (some ⟨"put",12,15⟩)) ⟨0,15⟩
  let probe := Check.actionCallAt 24 (.mk (.call callee [.mk none arg]) ⟨0,19⟩)
  let .ok (none,miss) := probe.run start
    | throw (IO.userError "a missing generic action must return none")
  unless miss.monoDone.contains start.types.size && miss.tyAt.get? (0,17,18) == none &&
      miss.resAt.get? (0,0,3) == none do
    throw (IO.userError "a missed action must retain the instance and skip arguments and resolution")
  let .ok (some call,hit) := probe.run { miss with
      callables := miss.callables.insert key (.action [.nat] .bool) }
    | throw (IO.userError "expected a cached instance action")
  unless call.key == key && hit.types.size == miss.types.size &&
      hit.wantAt.get? (0,17,18) == some .nat && hit.resAt.get? (0,0,3) == some (.fn key) &&
      hit.tyAt.get? (0,0,19) == none do
    throw (IO.userError "a hit must narrow the argument and resolve the base path only")
  IO.println "Verified generic action probe miss and cached hit"

#eval show IO Unit from do
  let pat := TypeExpr.mk (.path ⟨[⟨"T",7,8⟩],⟨7,8⟩⟩ []) ⟨7,8⟩
  let imp : ImplItem := ⟨[⟨"T",0,1⟩],[],none,[],⟨"Box",3,6⟩,[pat],[],⟨0,11⟩⟩
  let st := { ctx.st with
    units := #[default,default], cur := 1, inMono := true, within := some "caller"
    types := #[⟨"Box<Int>",.struct []⟩], typeUnits := #[0], monoDone := []
    monoOrigin := .ofList [(0,("Box",[.int]))], genericImpls := .ofList [("Box",[(0,imp)])] }
  if ((Check.ensureMonoAt 1 0).run st).isOk then
    throw (IO.userError "depth one cannot match the type parameter")
  let .ok ((),after) := (Check.ensureMonoAt 2 0).run st
    | throw (IO.userError "an empty implementation can finish at depth two")
  unless after.monoDone == [0] && after.cur == 1 && after.inMono &&
      after.within == some "caller" && after.pending.isEmpty do
    throw (IO.userError "an empty implementation must return to the generated caller without jobs")
  IO.println "Verified shallow generic registration"

#eval show IO Unit from do
  let start := { ctx.st with
    units := #[default], cur := 0, record := true
    callables := ctx.st.callables.insert "go" (.action [.int] .int) }
  let op : SExpr := .mk (.path ⟨[⟨"weakly_fair",0,11⟩],⟨0,11⟩⟩) ⟨0,11⟩
  let action : SExpr := .mk (.path ⟨[⟨"go",12,14⟩],⟨12,14⟩⟩) ⟨12,14⟩
  let e : SExpr := .mk (.call op [.mk none action]) ⟨0,15⟩
  let .ok ((),direct) := (Check.fairnessInAt 1 e .int 0).run start
    | throw (IO.userError "one level must suffice for a direct fairness entry")
  if ((Check.fairAt 1 e .int 0).run start).isOk then
    throw (IO.userError "the formula must consume a level before checking the entry")
  let .ok (.fair,wrapped) := (Check.fairAt 2 e .int 0).run start
    | throw (IO.userError "two levels must suffice for a fairness formula")
  for out in [direct,wrapped] do
    unless out.resAt.get? (0,12,14) == some (.fn "go") && out.tyAt.get? (0,0,15) == none &&
        out.wantAt.get? (0,0,15) == none do
      throw (IO.userError "fairness must resolve its action without a value stamp")
  IO.println "Verified direct and wrapped fairness entry depths"

#eval show IO Unit from do
  let base := { ctx.st with units := #[default], cur := 0, record := true, patTy := ∅ }
  let (_,start) ← IO.ofExcept (((Check.bind "xs" (.set .int)).run base).mapError (·.msg))
  let read := fun (n : String) (s : Span) => _root_.Surface.Expr.mk (.path ⟨[⟨n,s⟩],s⟩) s
  let bind : SBinder := .mk (.mk (.path ⟨[⟨"x",4,5⟩],⟨4,5⟩⟩) ⟨4,5⟩)
    (.in_ (read "xs" ⟨9,11⟩)) ⟨4,11⟩
  let nat := TypeExpr.mk (.path ⟨[⟨"Nat",31,34⟩],⟨31,34⟩⟩ []) ⟨31,34⟩
  let action : SExpr := .mk (.closure [.mk ⟨"s",28,29⟩ nat ⟨28,34⟩] (read "x" ⟨36,37⟩)) ⟨27,37⟩
  let call : SExpr := .mk (.call (read "weakly_fair" ⟨15,26⟩) [.mk none action]) ⟨15,38⟩
  let root : SExpr := .mk (.quant .all [bind] (.mk [] call ⟨13,40⟩)) ⟨0,40⟩
  let run := fun e => (Check.fairnessInAt 2 e .nat 0).run start
  if (run call).isOk then
    throw (IO.userError "the action must not resolve x without the quantifier")
  let .ok ((),last) := run root
    | throw (IO.userError "the lifted action must capture the quantified name")
  unless last.tyAt.get? (0,9,11) == some (.set .int) &&
      last.tyAt.get? (0,36,37) == some .int && last.wantAt.get? (0,36,37) == some .nat &&
      last.tyAt.get? (0,0,40) == none && last.wantAt.get? (0,0,40) == none do
    throw (IO.userError "the captured action read must narrow without a formula stamp")
  IO.println "Verified quantified fairness action capture"
  let temporal := fun q => (Check.temporalAt 4
    (.mk (.quant q [bind] (.mk [] call ⟨13,40⟩)) ⟨0,40⟩) .nat 0 false none).run start
  let .ok (.all .fair,allOut) := temporal .all
    | throw (IO.userError "expected a universal temporal fairness formula")
  let .ok (.any .fair,exOut) := temporal .exists_
    | throw (IO.userError "expected an existential temporal fairness formula")
  for out in [allOut,exOut] do
    unless (BodyBindings.visible out "x").isNone &&
        (BodyBindings.visible out "xs").map Prod.fst == some (.set .int) &&
        out.wantAt.get? (0,36,37) == some .nat && out.tyAt.get? (0,0,40) == none do
      throw (IO.userError "temporal scope exit must retain the captured check but release its binder")
  IO.println "Verified temporal quantifier scope exit"

#eval show IO Unit from do
  let site : Span := ⟨1,9⟩
  let base := { ctx.st with
    units := #[default], record := true, cur := 0, patTy := ∅
    tyAt := ctx.st.tyAt.insert (0,1,9) .int, wantAt := ctx.st.wantAt.insert (0,1,9) .nat }
  let ty := Check.Ty.tuple [.option .int,.bool]
  let (_,start) ← IO.ofExcept (((Check.bind "xs" (.set ty)).run base).mapError (·.msg))
  let name : _root_.Surface.Pattern := .mk (.path ⟨[⟨"None",2,6⟩],⟨2,6⟩⟩) ⟨2,6⟩
  let pair : _root_.Surface.Pattern := .mk (.tuple [name,.mk .wild ⟨7,8⟩]) site
  let input : SExpr := .mk (.path ⟨[⟨"xs",13,15⟩],⟨13,15⟩⟩) ⟨13,15⟩
  let binder : SBinder := .mk pair (.in_ input) ⟨1,15⟩
  let (_,bound) ← IO.ofExcept (((Check.bindersAt 16 [binder] false).run start).mapError (·.msg))
  let (_,tested) ← IO.ofExcept (((Check.patternAt 16 pair ty none).run start).mapError (·.msg))
  unless (BodyBindings.visible bound "None").map Prod.fst == some (.option .int) &&
      (BodyBindings.visible tested "None").isNone && bound.patTy.get? (0,1,9) == some ty &&
      bound.tyAt.get? (0,1,9) == some .int && bound.wantAt.get? (0,1,9) == some .nat do
    throw (IO.userError "the tuple binder must bind None, preserve the value, and differ from a guard")
  IO.println "Verified tuple binder and constructor guard recordings"

#eval show IO Unit from do
  let boolTy := _root_.Surface.TypeExpr.mk (.path ⟨[⟨"Bool",34,38⟩],⟨34,38⟩⟩ []) ⟨34,38⟩
  let alias := _root_.Surface.TypeExpr.mk (.path ⟨[⟨"Option",27,33⟩],⟨27,33⟩⟩ [boolTy]) ⟨27,39⟩
  let base := { ctx.st with
    units := #[default,default], record := true, cur := 0, within := some "job", inMono := true
    names := ctx.st.names.insert "Opt" (.alias alias 1), aliasTys := ∅
    wantAt := ctx.st.wantAt.insert (0,1,10) .nat }
  let path : _root_.Surface.Path := ⟨[⟨"Opt",1,4⟩,⟨"None",6,10⟩],⟨1,10⟩⟩
  let (_,last) ← IO.ofExcept (((Check.patternAt 32 (.mk (.path path) path.span)
    (.option .bool) none).run base).mapError (·.msg))
  unless last.aliasTys.get? "Opt" == some (.option .bool) && last.cur == 0 &&
      last.within == some "job" && last.inMono && last.wantAt.get? (0,1,10) == some .nat &&
      (BodyBindings.visible last "None").isNone do
    throw (IO.userError "the qualified guard must resolve the alias and restore the caller")
  IO.println "Verified qualified guard alias recordings"

#eval show IO Unit from do
  let base := { ctx.st with units := #[default], record := true, cur := 0, patTy := ∅, resAt := ∅ }
  let (_,start) ← IO.ofExcept (((Check.bind "x" (.set .int)).run base).mapError (·.msg))
  let read := fun (name : String) (s : Span) => _root_.Surface.Expr.mk (.path ⟨[⟨name,s⟩],s⟩) s
  let binder := fun (name : String) (pos dom : Span) =>
    _root_.Surface.Binder.mk (.mk (.path ⟨[⟨name,pos⟩],pos⟩) pos)
      (.in_ (read "x" dom)) ⟨pos.lo,dom.hi⟩
  let first := binder "i" ⟨16,17⟩ ⟨19,20⟩
  let second := binder "j" ⟨22,23⟩ ⟨25,26⟩
  let i := read "i" ⟨2,3⟩
  let pair : SExpr := .mk (.tuple [i,read "j" ⟨4,5⟩]) ⟨1,6⟩
  let value := read "i" ⟨9,10⟩
  let run := fun (kind : _root_.Surface.ExprKind) (want : Check.Ty) =>
    IO.ofExcept (((Check.exprAt 32 (.mk kind ⟨0,27⟩) (some want)).run start).mapError (·.msg))
  let (_,single) ← run (.mapOf i value [first]) (.map .int .nat)
  let (_,both) ← run (.mapOf pair value [first,second]) (.map (.tuple [.int,.int]) .nat)
  let cond : SExpr := .mk (.bool true) ⟨24,26⟩
  let (_,filtered) ← run (.setOf value [first] (some cond)) (.set .nat)
  let (_,ordered) ← run (.seqOf value [first] (some cond)) (.seq .nat)
  for last in [single,both,filtered,ordered] do
    unless last.tyAt.get? (0,9,10) == some .int && last.wantAt.get? (0,9,10) == some .nat &&
        last.tyAt.get? (0,19,20) == some (.set .int) &&
        (BodyBindings.visible last "i").isNone && (BodyBindings.visible last "j").isNone do
      throw (IO.userError "the scoped projection must narrow i and restore both names")
  unless single.tyAt.get? (0,2,3) == none && both.tyAt.get? (0,2,3) == some .int &&
      both.tyAt.get? (0,1,6) == some (.tuple [.int,.int]) &&
      filtered.tyAt.get? (0,24,26) == some .bool && ordered.tyAt.get? (0,24,26) == some .bool do
    throw (IO.userError "only tuple maps check the key, and both filters must be recorded")
  let atMap := fun (v : SExpr) => IO.ofExcept (((Check.exprBodyAt 30
    (.mk (.mapOf i v [first]) ⟨0,27⟩) (some (.map .int .nat))).run start).mapError (·.msg))
  let (_,beforeStamp) ← atMap value
  let (_,collision) ← atMap (read "i" ⟨0,27⟩)
  unless BodyExpr.ordinaryPair 0 ⟨0,27⟩ beforeStamp == BodyExpr.ordinaryPair 0 ⟨0,27⟩ start &&
      beforeStamp.wantAt.get? (0,9,10) == some .nat && single.tyAt.get? (0,0,27) == some (.map .int .nat) &&
      BodyExpr.ordinaryPair 0 ⟨0,27⟩ collision == (some .int,some .nat) do
    throw (IO.userError "only an overlapping value may stamp the map site before the outer check")
  IO.println "Verified map body before the enclosing stamp"
  IO.println "Verified scoped comprehension recordings"

#eval show IO Unit from do
  let base := { ctx.st with units := #[default], record := true, cur := 0, tyAt := ∅, wantAt := ∅ }
  let name : Ident := ⟨"x",4,5⟩
  let read := fun (s : Span) => _root_.Surface.Expr.mk (.path ⟨[⟨"x",s⟩],s⟩) s
  let binder : SBinder := .mk (.mk (.path ⟨[name],name.span⟩) name.span)
    (.in_ (read ⟨8,9⟩)) ⟨4,9⟩
  let predicate := _root_.Surface.Block.mk [] (.mk (.bool true) ⟨12,16⟩) ⟨11,17⟩
  let total := _root_.Surface.Block.mk [] (read ⟨12,13⟩) ⟨11,14⟩
  let run := fun st q body =>
    (Check.exprBodyAt 24 (.mk (.quant q [binder] body) ⟨0,17⟩) (some .nat)).run st
  let (_,set) ← IO.ofExcept (((Check.bind "x" (.set .int)).run base).mapError (·.msg))
  let (_,seq) ← IO.ofExcept (((Check.bind "x" (.seq .int)).run base).mapError (·.msg))
  for q in [_root_.Surface.Quant.all,.exists_,.choose] do
    let (v,last) ← IO.ofExcept ((run set q predicate).mapError (·.msg))
    unless v.ty == (if q == .choose then .int else .bool) &&
        last.tyAt.get? (0,12,16) == some .bool && last.tyAt.get? (0,0,17) == none &&
        last.wantAt.get? (0,0,17) == none && !(run seq q predicate).isOk do
      throw (IO.userError "quantified predicates must reject sequences and leave the outer stamp to exprAt")
  let (v,last) ← IO.ofExcept ((run seq .sum total).mapError (·.msg))
  unless v.ty == .int && last.tyAt.get? (0,8,9) == some (.seq .int) &&
      last.tyAt.get? (0,12,13) == some .int && last.wantAt.get? (0,12,13) == none &&
      (BodyBindings.visible last "x").map Prod.fst == some (.seq .int) do
    throw (IO.userError "sum must read the element without narrowing it and restore the sequence")
  IO.println "Verified quantified intrinsic recordings"

#eval show IO Unit from do
  let base := { ctx.st with
    units := #[default], record := true, cur := 0
    tyAt := ∅, wantAt := ∅, monoTy := ∅, monoWant := ∅, within := some "act" }
  let site : Span := ⟨2,3⟩
  let guard : SStmt := .require (.mk (.binary .in_ (.mk (.int 1) site)
    (.mk (.set [.mk (.int 1) ⟨8,9⟩]) ⟨7,10⟩)) ⟨2,10⟩) ⟨0,11⟩
  let next : SStmt := .require (.mk (.bool true) ⟨14,18⟩) ⟨12,19⟩
  let name : Ident := ⟨"y",27,28⟩
  let xs : SExpr := .mk (.path ⟨[⟨"xs",32,34⟩],⟨32,34⟩⟩) ⟨32,34⟩
  let binding : SBinder := .mk (.mk (.path ⟨[name],name.span⟩) name.span) (.in_ xs) ⟨27,34⟩
  let pred := _root_.Surface.Block.mk [] (.mk (.bool true) ⟨37,41⟩) ⟨35,43⟩
  for (mono,synthetic) in [(false,false),(true,false),(false,true),(true,true)] do
    let keyed := mono || synthetic
    let (_,start) ← IO.ofExcept (((Check.bind "xs" (.set .int)).run
      { base with inMono := mono, synthetic := synthetic }).mapError (·.msg))
    let run := fun pos => IO.ofExcept (((BodyStmt.steps 32 .nat [guard,next]
      (.mk (.quant .choose [binding] pred) pos)).run start).mapError (·.msg))
    let (_,apart) ← run ⟨20,43⟩
    let (_,overlap) ← run site
    let slot := fun pos s => wantSlot ⟨0,if keyed then some "act" else none,pos,none,none⟩ s
    unless slot site apart == none && slot ⟨20,43⟩ apart == some .nat &&
        slot site overlap == some .nat && (BodyBindings.visible apart "y").isNone do
      throw (IO.userError "a choose return must narrow only at its own span after both guards")
    let other := fun pos s => wantSlot ⟨0,if keyed then none else some "act",pos,none,none⟩ s
    unless other site overlap == none && other ⟨20,43⟩ apart == none do
      throw (IO.userError "the inactive owner must remain empty even under a same-span return")
    let switched := { apart with inMono := !keyed, synthetic := false }
    let (_,again) ← IO.ofExcept (((BodyStmt.steps 32 .nat [guard,next]
      (.mk (.quant .choose [binding] pred) site)).run switched).mapError (·.msg))
    unless other site again == some .nat && slot site again == none &&
        slot ⟨20,43⟩ again == some .nat do
      throw (IO.userError "switching the recording owner must preserve the earlier destination")
  IO.println "Verified inactive guard destinations"
  IO.println "Verified guard suffix with quantified return"

#eval show IO Unit from do
  let b := { ctx.st with units := #[default], cur := 0, record := true }
  let test := fun (n : Int) => _root_.Surface.Stmt.requireLet (.mk (.int n) ⟨1,4⟩)
    (.mk (.bitVec "255u8") ⟨6,11⟩) ⟨0,12⟩
  let (_,after) ← IO.ofExcept (((actionHeads 24 [test 255]).run b).mapError (·.msg))
  unless after.tyAt.get? (0,6,11) == some (.bv false 8) && after.wantAt.get? (0,6,11) == none do
    throw (IO.userError "the u8 guard must use its intrinsic width with no destination")
  if let .ok _ := (actionHeads 24 [test 256]).run b then
    throw (IO.userError "an integer pattern outside u8 must still be rejected")
  IO.println "Verified refutable fixed-width guard boundary"

#eval show IO Unit from do
  let pos : Span := ⟨75,76⟩
  let x : SExpr := .mk (.int 7) pos
  let b := { ctx.st with units := #[default], record := true, cur := 0 }
  let c := { ctx with unit := 0, key := "instance" }
  let want := fun (s : Check.St) => ({ c with st := s } : Cx).wantAtRec c.unit pos
  let .ok (_,narrow) := (Check.exprAt 8 x (some .nat)).run b
    | throw (IO.userError "a nonnegative literal must check against Nat")
  unless narrow.tyAt.get? (0,75,76) == some .nat && want narrow == none do
    throw (IO.userError "literal narrowing changes the type without creating a coercion")
  let ordinary := { b with wantAt := b.wantAt.insert (0,75,76) .nat }
  let instanceCheck := { ordinary with inMono := true, within := some c.key }
  let .ok (_,seen) := (Check.exprAt 8 x (some .int)).run instanceCheck
    | throw (IO.userError "instance integer literal rejected")
  unless seen.monoTy.get? (c.key,0,75,76) == some .int &&
      seen.monoWant.get? (c.key,0,75,76) == none && want seen == some .nat do
    throw (IO.userError "an instance type write must leave the ordinary coercion visible")
  let earlier := { b with synthetic := true, within := some c.key,
                          monoWant := b.monoWant.insert (c.key,0,75,76) .nat }
  let .ok (_,seen) := (Check.exprAt 8 x none).run earlier
    | throw (IO.userError "synthetic integer literal rejected")
  unless seen.wantAt.get? (0,75,76) == none && want seen == some .nat do
    throw (IO.userError "an earlier instance coercion must remain visible")
  let computed := { b with body := { b.body with hasSelf := true, selfTy := .int } }
  let .ok (_,meet) := (Check.exprAt 8 (.mk .selfValue pos) (some .nat)).run computed
    | throw (IO.userError "an Int receiver must be allowed to meet Nat")
  unless want meet == some .nat do
    throw (IO.userError "a computed narrowing must record its destination")
  IO.println "Verified independent coercion recordings"

#eval show IO Unit from do
  let Γ : TyEnv := fun _ => none
  let byte := Ty.bv .signed .w8
  let seven : SExpr := .mk (.int 7) ⟨55,56⟩
  let singleton : SExpr := .mk (.set [seven]) ⟨54,57⟩
  let _ ← IO.ofExcept (trAt 2 .empty Γ ctx .bool truth)
  let _ ← IO.ofExcept (trAt 2 .empty Γ ctx .int seven)
  let .error _ := trAt 1 .empty Γ ctx .bool truth
    | throw (IO.userError "Boolean arguments need a value visit")
  let _ ← IO.ofExcept (trAt 3 .empty Γ ctx (.set byte) singleton)
  let .error _ := tr 2 .empty Γ ctx singleton
    | throw (IO.userError "ordinary set translation needs its type slot")
  let .error _ := trAt 2 .empty Γ ctx (.set byte) singleton
    | throw (IO.userError "the fixed-width override must pay for the element")
  let .error _ := trAt 3 .empty Γ ctx (.set byte) (.mk (.set []) ⟨54,57⟩)
    | throw (IO.userError "the empty set still needs ordinary translation")
  let c := { ctx with st.tyAt := ctx.st.tyAt.insert (0,55,56) (.bv true 8) }
  for (i,expected) in [(127,true),(128,false),(-128,true),(-129,false)] do
    let e : SExpr := if i < 0 then .mk (.unary .neg (.mk (.int (-i)) ⟨56,57⟩)) ⟨55,56⟩
                     else .mk (.int i) ⟨55,56⟩
    let set : SExpr := .mk (.set [e]) ⟨54,57⟩
    unless (BodyLimits.immediateCheck c e).isOk == expected &&
        (trAt 3 .empty Γ c (.set byte) set).isOk == expected do
      throw (IO.userError s!"signed byte set lost its width check at {i}")
  IO.println "Verified literal argument allowances"

#eval show IO Unit from do
  let b : _root_.Surface.Block := .mk [] test ⟨19,21⟩
  for q in [_root_.Surface.Quant.all, .exists_] do
    unless !fits 6 (.quant q [] b) && fits 7 (.quant q [] b) &&
        !fits 8 (.quant q [first,second] b) && fits 9 (.quant q [first,second] b) do
      throw (IO.userError "Boolean quantifier lost a binder or the final block charge")
  if fits 10 (.setOf truth [] none) || fits 1 (.quant .choose [first] b) ||
      fits 1 (.quant .sum [first] b) then
    throw (IO.userError "empty set comprehension or unpaid named block accepted")
  IO.println "Verified quantifier and projection dispatch"

#eval show IO Unit from do
  let singleton : SExpr := .mk (.tuple [key]) ⟨13,18⟩
  let shifted : SExpr := .mk (.tuple [.mk (.path ⟨[y],16,17⟩) ⟨16,17⟩,key]) ⟨13,18⟩
  unless fits 10 (.mapOf key truth [first]) &&
      fits 10 (.mapOf keys truth [first,second]) do
    throw (IO.userError "a checked map key shape did not reach its value")
  if fits 10 (.mapOf singleton truth [first]) ||
      fits 10 (.mapOf shifted truth [first,second]) ||
      fits 1 (.mapOf key truth [first]) || fits 1 (.mapOf keys truth [first,second]) then
    throw (IO.userError "invalid map shape or unpaid value accepted")
  IO.println "Verified map projection dispatch"

end ScanExample

/-- The old child premise could demand this impossible post-frame.
The receiver is Int before the Boolean write, even at an empty prefix. -/
theorem anyRejectsCapture {Γ Δ : TyEnv} {c parent : Cx} {s m : Check.St}
    (x : _root_.Surface.Ident) (pos : Span) (k : Nat)
    (frame : BodyStmt.Frame s Γ c) (has : s.body.hasSelf = true)
    (layout : Front.lay c.st Front.layDepth s.body.selfTy = some .int)
    (aliasing : c.self = some (c.name x.text))
    (write : (Check.bind x.text .bool).run s = .ok ((),m)) :
    Γ (c.name x.text) = some .int ∧
    ¬ BodyStmt.Frame m (Γ.extend (c.name x.text) .bool) (c.bind x.text) ∧
    ¬ AnyPrefix .empty Δ parent [boolBinder x pos] (k+1) (k+1) Γ c [boolBinder x pos] := by
  refine ⟨?_,?_,fun path => path.separate.1 x.text aliasing⟩
  · obtain ⟨y,τ,recv,ty,hit⟩ := frame.scope.receiver has
    cases Option.some.inj (aliasing.symm.trans recv)
    cases Option.some.inj (layout.symm.trans ty)
    exact hit
  · intro post
    cases write
    obtain ⟨y,τ,recv,ty,hit⟩ := post.scope.receiver has
    cases Option.some.inj (aliasing.symm.trans recv)
    cases Option.some.inj (layout.symm.trans ty)
    simp [TyEnv.extend] at hit

/-- The very same write reaches the body when x shadows a local.
Its target becomes Bool and self still reads the distinct Int slot. -/
theorem anyReachesShadow {Γ : TyEnv} {c : Cx} {s m : Check.St} {y : Var}
    (x : _root_.Surface.Ident) (pos : Span) (k : Nat)
    (frame : BodyStmt.Frame s Γ c) (sep : BodyStmt.Separate c)
    (recv : c.self = some y) (slot : Γ y = some .int)
    (outer : Γ (c.name x.text) = some .int)
    (read : c.patTyRec c.unit pos = some .bool)
    (write : (Check.bind x.text .bool).run s = .ok ((),m)) :
    AnyPrefix .empty Γ c [boolBinder x pos] (k+3) (k+2)
      (Γ.extend (c.name x.text) .bool) (c.bind x.text) [] ∧
    BodyStmt.Frame m (Γ.extend (c.name x.text) .bool) (c.bind x.text) ∧
    (Γ.extend (c.name x.text) .bool) (c.name x.text) = some .bool ∧
    (Γ.extend (c.name x.text) .bool) y = some .int := by
  obtain ⟨bind,_,localRead,_⟩ := anyShadowsInt (Δ := Γ) x pos pos (k+3) outer (fun _ _ h => h)
  refine ⟨?_,frame.afterChoice sep (fun _ _ => rfl) write rfl,localRead,?_⟩
  · have dom : DomainChild (k+2) .empty Γ c pos
        (.type (.mk (.path ⟨[⟨"Bool",pos⟩],pos⟩ []) pos)) .bool .bool :=
      ⟨read,_,boolDomain⟩
    exact AnyPrefix.ordinary (.start sep) rfl dom bind True.intro (sep.bind x.text)
  · have ne : y ≠ c.name x.text := fun eq => sep.1 x.text (recv.trans (congrArg some eq))
    simp [TyEnv.extend,ne,slot]

/-- At zero the outer probe must propagate exhaustion, even when the
fallback would succeed. At one an unsupported type can fall back. -/
theorem outerRetryBoundary (Γ : TyEnv) (c : Cx) :
    tryTranslation (outerElems 0 .empty Γ c .int .int Γ)
      (fun _ => .ok ()) (fun _ => .ok ()) = .error exhausted ∧
    tryTranslation (outerElems 1 .empty Γ c .int .int Γ)
      (fun _ => .error "unexpected enumeration") (fun _ => .ok ()) = .ok () := by
  constructor <;> unfold outerElems <;> rw [tyDom.eq_def] <;> rfl

/-- A typed outer Bool does not install the mapDomain temporary. The
induction hypothesis is needed only under the ordinary name write. -/
theorem outerBoolName {Γ : TyEnv} {c : Cx} {τ : Ty} {b : SBinder} {bs : List SBinder}
    {value : SExpr} {filter : Option SExpr} (x : _root_.Surface.Ident) (pos : Span) (k : Nat)
    (read : c.patTyRec c.unit pos = some .bool)
    (child : ∃ a, trUnion (k+3) .empty (Γ.extend (c.name x.text) .bool) (c.bind x.text)
      τ (b :: bs) value filter = .ok a) :
    ∃ a, trUnion (k+4) .empty Γ c τ (boolBinder x pos :: b :: bs) value filter = .ok a := by
  unfold boolBinder
  refine outerBinder (k := k+2) (typed := true) (t := .bool) (σ := .bool)
    (u := setLit .bool [Tm.boolLit false, Tm.boolLit true])
    (x := c.name x.text) (ls := []) (next := c.bind x.text) ?_ rfl ?_ ⟨True.intro,child⟩
  · rw [binderDom]
    change c.patTyRec c.unit (.mk (.path ⟨[x],pos⟩) pos : _root_.Surface.Pattern).sp =
      some .bool at read
    rw [read]
    simp only [boolDomain] <;> rfl
  · intro bad
    rw [tyDom.eq_def] at bad
    contradiction

/-- With two typed binders, both writes are visible at the projection.
The second binder and the projection both receive k+3. -/
theorem twoBinderProjection {Γ : TyEnv} {c : Cx} {τ : Ty} {value : SExpr}
    {filter : Option SExpr} (x y : _root_.Surface.Ident) (p q : Span) (k : Nat)
    (left : c.patTyRec c.unit p = some .bool)
    (right : (c.bind x.text).patTyRec (c.bind x.text).unit q = some .bool)
    (project : Projection (k+3) .empty
      ((Γ.extend (c.name x.text) .bool).extend ((c.bind x.text).name y.text) .bool)
      ((c.bind x.text).bind y.text) τ value filter) :
    ∃ a, trUnion (k+5) .empty Γ c τ [boolBinder x p,boolBinder y q] value filter = .ok a := by
  refine outerBoolName x p (k+1) left ?_
  unfold boolBinder
  refine finalBinder (k := k+2) (typed := true) (t := .bool) (σ := .bool)
    (u := setLit .bool [Tm.boolLit false, Tm.boolLit true])
    (x := (c.bind x.text).name y.text) (ls := []) (next := (c.bind x.text).bind y.text)
    ?_ rfl True.intro project
  rw [binderDom]
  change (c.bind x.text).patTyRec (c.bind x.text).unit
    (.mk (.path ⟨[y],q⟩) q : _root_.Surface.Pattern).sp = some .bool at right
  rw [right]
  simp only [boolDomain] <;> rfl

/-- Only an enumerated, nonfinal expression binder installs mapDomain.
The slot survives shadowing at the source name, and the corresponding
typed and final binders leave the old environment untouched. -/
theorem unionSlots (Γ : TyEnv) (c : Cx) (x : String) (b : SBinder) (k : Nat)
    (fresh : c.temp "mapDomain" ∉ c.live)
    (hit : ∃ xs, outerElems k .empty Γ c .bool .bool
      (Γ.extend (c.temp "mapDomain") (.set .bool)) = .ok xs) :
    BodyStmt.Preserves c Γ (unionBase k .empty Γ c .bool .bool false [b]) ∧
    (TyEnv.extend (unionBase k .empty Γ c .bool .bool false [b]) (c.name x) .bool)
      (c.temp "mapDomain") = some (.set .bool) ∧
    unionBase k .empty Γ c .bool .bool true [b] = Γ ∧
    unionBase k .empty Γ c .bool .bool false [] = Γ := by
  refine ⟨unionPreserves (fun _ _ _ _ => fresh),?_,rfl,rfl⟩
  obtain ⟨xs,read⟩ := hit
  have base : unionBase k .empty Γ c .bool .bool false [b] =
      Γ.extend (c.temp "mapDomain") (.set .bool) := by
    simp [unionBase,unionEnv,Cx.closedValues,read]
  rw [base]
  simp [TyEnv.extend,c.temp_ne_name c "mapDomain" x]

/-- The second outer visit on Set<Set<Bool>> exhausts four units.
Five suffice even when quotation chooses a symbolic powerset. -/
theorem nestedProbeBudget (Γ : TyEnv) (c : Cx) :
    tyDom 4 .empty Γ c (.set (.set .bool)) = .error exhausted ∧
    (∃ σ u, tyDom 5 .empty Γ c (.set (.set .bool)) = .ok ⟨.set σ,u⟩) := by
  have closed : c.closedValues (.set (.set .bool)) = true := rfl
  have low := closedDomain (Φ := .empty) (Γ := Γ) (k := 4) closed
  have high := closedDomain (Φ := .empty) (Γ := Γ) (k := 5) closed
  rw [ite_eq_right (show ¬ closedCost (.set (.set .bool)) ≤ 4 by decide)] at low
  rw [ite_eq_left (show closedCost (.set (.set .bool)) ≤ 5 by decide)] at high
  exact ⟨low,high⟩

/-- The accepted scan covers the translator's exact cutoff. At four
units no count can be returned. Five give sixteen values and rule
out exhaustion of the independent outer enumeration probe. -/
theorem nestedProbeScan (visit : BodyLimits.ValueVisit) (a : BodyLimits.ScanCx)
    (sp : Span) (Γ : TyEnv) :
    (∀ count, BodyLimits.sizeOfDomain visit a sp 4 .tyDom (.set (.set .bool)) ≠ .ok count) ∧
    BodyLimits.sizeOfDomain visit a sp 5 .tyDom (.set (.set .bool)) = .ok 16 ∧
    tyDom 5 .empty Γ a.toCx (.set (.set .bool)) ≠ .error exhausted := by
  have size : BodyLimits.sizeOfDomain visit a sp 5 .tyDom (.set (.set .bool)) = .ok 16 := rfl
  refine ⟨?_,size,(closedBudget rfl).2 (scannedClosedCost size)⟩
  intro count hit
  exact (by decide : ¬ closedCost (.set (.set .bool)) ≤ 4) (scannedClosedCost hit)

/-- The probe of a middle expression binder uses one unit less
than the first, even if both are identical. Only four remain here. -/
theorem middleProbeExhausted {visit : BodyLimits.ValueVisit} {a : BodyLimits.ScanCx}
    {p : _root_.Surface.Pattern} {e : SExpr} {sp : Span} {last : SBinder}
    {done : Bool} (read : a.patTyRec a.unit p.sp = some (.set (.set .bool))) :
    BodyLimits.domains visit a 6 .union
      [.mk p (.in_ e) sp,.mk p (.in_ e) sp,last] ≠ .ok done := by
  intro scan
  obtain ⟨count,size⟩ := unionSizeAtPrefix (fuel := 5) (n := 4) (bs := [last])
    (left := [.mk p (.in_ e) sp]) (p := p) (sp := sp) (e := e) scan rfl (by simp) read rfl
  exact (by decide : ¬ closedCost (.set (.set .bool)) ≤ 4) (scannedClosedCost size)

/-- Raising the probe budget preserves both successful enumeration
and the refusal that selects the symbolic union for a listed type. -/
theorem raisedProbe (Γ : TyEnv) (c : Cx) (k : Nat) :
    tyDom (k+5) .empty Γ c (.set (.set .bool)) = tyDom 5 .empty Γ c (.set (.set .bool)) ∧
    tyDom (k+5) .empty Γ c (.option .bool) = tyDom 1 .empty Γ c (.option .bool) := by
  obtain ⟨_,_,hit⟩ := (nestedProbeBudget Γ c).2
  constructor
  · apply Fuel.domain (by omega)
    rw [hit]
    exact nofun
  · apply Fuel.domain (by omega)
    rw [tyDom.eq_def]
    exact fun bad => (by decide : "translator: a binder over this type" ≠ exhausted)
      (Except.error.inj bad)

/-- The endpoint hypotheses pay for the original translations only.
The outer probe uses two more steps and does not need fresh visits. -/
theorem raisedRangeProbe {Φ : FnTyEnv} {Γ Δ : TyEnv} {c : Cx} {k : Nat}
    {l h : String} {lower adjust : Bool}
    (lo : ∃ a, trBound k Φ Γ c l = .ok (a,lower))
    (hi : ∃ b, trBound k Φ Γ c h = .ok (b,adjust)) :
    outerElems (k+3) Φ Γ c (.range l h) .int Δ ≠ .error exhausted := by
  obtain ⟨_,hit⟩ := rangeDomain lo hi
  exact outerProbe _ _ (typedProbeBudget hit)

/-- A listed tuple takes the symbolic route even when typeDom has
successfully listed its members. No tyDom success is assumed. -/
theorem listedProbeFallback {Φ : FnTyEnv} {Γ : TyEnv} {c : Cx} {k : Nat}
    {ts : List Check.Ty} {σ : Ty} {v : Tm Φ Γ (.set σ)}
    (hit : typeDom k Φ Γ c (.tuple ts) = .ok ⟨.set σ,v⟩) :
    ProbeBudget (k+1) Φ Γ c (.tuple ts) true ∧
    tryTranslation (outerElems (k+1) Φ Γ c (.tuple ts) σ Γ)
      (fun _ => .error "unexpected enumeration") (fun _ => .ok ()) = .ok () := by
  refine ⟨typedProbeBudget hit,?_⟩
  unfold outerElems
  rw [tyDom.eq_def]
  rfl

/-- A type binder uses the ordinary extended environment even if a
live variable occupies the mapDomain slot. The continuation supplies
no second domain proof or budget. -/
theorem typedOuterStep {Φ : FnTyEnv} {Γ : TyEnv} {c next : Cx} {k : Nat}
    {t : Check.Ty} {te : _root_.Surface.TypeExpr} {σ τ : Ty} {u : Tm Φ Γ (.set σ)}
    {pat : _root_.Surface.Pattern} {sp : Span} {typed : Bool} {x : Var} {ls : List (PLet Φ)}
    {b : SBinder} {bs : List SBinder} {value : SExpr} {filter : Option SExpr}
    (read : binderDom (k+1) Φ Γ c pat.sp (.type te) = .ok (⟨.set σ,u⟩,t,typed))
    (bind : bindPat (Φ := Φ) (k+1) c pat t σ = .ok (x,ls,next))
    (ready : BodyStmt.Ready ls (Γ.extend x σ))
    (child : ∃ v, trUnion (k+1) Φ (BodyStmt.letEnv ls (Γ.extend x σ)) next τ
      (b :: bs) value filter = .ok v) :
    ∃ v, trUnion (k+2) Φ Γ c τ (.mk pat (.type te) sp :: b :: bs) value filter = .ok v := by
  obtain ⟨paid,keep⟩ := typedBinderProbe read
  apply outerBinder read bind paid
  have eq : unionEnv (k+1) Φ Γ c t σ typed = Γ := keep (b :: bs)
  rw [eq]
  exact ⟨ready,child⟩

/-- A singleton map checks the expression domain against the map's
key type and the value against its value type. The general binder loop
would check the domain without this key expectation. -/
theorem expectedMapDomain {d : Nat} {before after : Check.St} {raw : Check.V}
    {set value : SExpr} {x : _root_.Surface.Ident} {p q sp : Span}
    (run : (Check.exprBodyAt (d+3)
      (.mk (.mapOf (.mk (.path ⟨[x],q⟩) q) value
        [.mk (.mk (.path ⟨[x],p⟩) p) (.in_ set) p]) sp)
      (some (.map .bool .int))).run before = .ok (raw,after)) :
    ∃ s t b m u a z, Check.enter.run before = .ok ((),s) ∧
      (Check.valueDomainAt d set (some .bool) false).run s = .ok (t,b) ∧
      (Check.notePat p t).run b = .ok ((),m) ∧
      (Check.bind x.text t).run m = .ok ((),u) ∧
      (Check.exprAt (d+1) value (some .int)).run u = .ok (a,z) ∧
      Check.leave.run z = .ok ((),after) := by
  obtain ⟨s,t,b,m,u,a,z,enter,domain,note,write,body,_,leave⟩ :=
    mapNameRun (x := x) (y := x) (d := d+1) rfl run
  rw [Check.domainWantAt.eq_def] at domain
  exact ⟨s,t,b,m,u,a,z,enter,domain,note,write,body,leave⟩

/-- Reversing two distinct names preserves length, but the mapKey
scan must reject it before the projections can be installed. -/
theorem tupleOrder (x y : _root_.Surface.Ident) (p q sp : Span)
    (different : x.text ≠ y.text) :
    BodyLimits.keyMatches (.mk (.tuple [.mk (.path ⟨[y],q⟩) q,.mk (.path ⟨[x],p⟩) p]) sp)
      [boolBinder x p,boolBinder y q] ≠ true := by
  intro accepted
  have names : [y.text,x.text] = [x.text,y.text] := (tupleNames accepted).1
  exact different (List.cons.inj names).1.symm

/-- In the accepted ordering, the second scope receives two writes
besides the alias, even when both source names are spelled alike. -/
theorem tupleWritesBoth {d : Nat} {before after : Check.St} {raw : Check.V}
    {value : SExpr} (x y : _root_.Surface.Ident) (p q px qy key sp : Span)
    (run : (Check.exprBodyAt (d+2)
      (.mk (.mapOf (.mk (.tuple [.mk (.path ⟨[x],px⟩) px,.mk (.path ⟨[y],qy⟩) qy]) key)
        value [boolBinder x p,boolBinder y q]) sp) none).run before = .ok (raw,after)) :
    ∃ w cs j l, (Check.bind "(key)" (.tuple cs)).run w = .ok ((),j) ∧
      ([x.text,y.text].zip cs).length = 2 ∧
      (keyWrites ([x.text,y.text].zip cs)).run j = .ok ((),l) := by
  have accepted : BodyLimits.keyMatches
      (.mk (.tuple [.mk (.path ⟨[x],px⟩) px,.mk (.path ⟨[y],qy⟩) qy]) key)
      [boolBinder x p,boolBinder y q] = true := by
    change (some [x.text,y.text] == some [x.text,y.text]) = true
    simp
  obtain ⟨_,_,_,_,_,_,w,cs,j,l,_,_,_,_,_,_,_,count,_,slot,fields,_⟩ :=
    tupleMapRun accepted run
  exact ⟨w,cs,j,l,slot,by simp [List.length_zip,count],fields⟩

/-- With two key fields, three units give the empty projection
suffix one dispatch but leave zero for the value. The scan must
exclude that case, even when the key itself fits. -/
theorem tupleValueBoundary (d : Nat) (Γ : TyEnv) (c : Cx)
    (x y : _root_.Surface.Ident) (p q : Span) (value : SExpr) (τ : Ty) :
    (¬ BodyLimits.AtTypeScan d c (3 - [boolBinder x p,boolBinder y q].length - 1) value) ∧
    trBinds 1 .empty Γ c τ [.bool,.bool] (c.temp "mapKey") [] value = .error exhausted := by
  refine ⟨?_,?_⟩
  · intro scan
    obtain ⟨k,pos,total,_⟩ := tupleBudget (n := 3) [boolBinder x p,boolBinder y q] scan
    simp only [List.length_cons,List.length_nil] at total
    omega
  · rw [trBinds.eq_def]
    change trAt 0 .empty Γ c τ value = .error exhausted
    rw [trAt.eq_def] <;> rfl

/-- Even restoring the first pattern type cannot repair a conflict.
This uses three actual specialized writes, where the first value wins. -/
theorem patternRestored {s first second : Check.St} {c : Cx} {p : Span}
    (one : (Check.notePat p .int).run s = .ok ((),first))
    (two : (Check.notePat p .bool).run first = .ok ((),second))
    (three : (Check.notePat p .int).run second = .ok ((),c.st))
    (record : first.record = true) (owner : first.within = some c.key)
    (unit : first.cur = c.unit) (special : (first.inMono || first.synthetic) = true) :
    BodyLimits.typeSite c p .pattern ≠ .ok () := by
  intro ok
  have left := patternLookup one record unit owner (.trans (.note two) (.note three))
    (by simp [special]) ok
  have flags : second.record = true ∧ second.cur = c.unit ∧ second.within = some c.key ∧
      (second.inMono || second.synthetic) = true := by
    unfold Check.notePat at two
    simp only [StateT.run_bind,StateT.run_get,pure_bind,record,Bool.not_true,
      Bool.false_eq_true,↓reduceIte,special,owner] at two
    cases two
    exact ⟨rfl,unit,rfl,special⟩
  have right := patternLookup two flags.1 flags.2.1 flags.2.2.1 (.note three)
    (by simp [flags.2.2.2]) ok
  rw [left] at right
  cases right

/-- Both components are bindings, including the constructor spelling.
The later source write also hides the earlier tuple slot. -/
theorem tupleAliasShadow (c : Cx) (sp : Span) :
    let leaf := fun name => _root_.Surface.Pattern.mk
      (.path ⟨[⟨name,0,1⟩],sp⟩) sp
    let p := _root_.Surface.Pattern.mk (.tuple [leaf "Some",leaf "(tuple)"]) sp
    ∃ ls next, bindPat (Φ := .empty) 2 c p (.tuple [.bool,.bool]) (Front.tupTy [.bool,.bool]) =
      .ok (c.temp "b",ls,next) ∧ next.locals.lookup "Some" = some (c.name "Some") ∧
        next.locals.lookup "(tuple)" = some (c.name "(tuple)") := by
  exact ⟨_,_,rfl,rfl,rfl⟩

namespace KeyExample

def caller : Cx :=
  let state : Check.St := {
    units := #[], model := default
    cur := 0, within := some "f", record := true
    body := {ctx := .fn, hasSelf := true, selfTy := .int}
    consts := Std.HashMap.ofList [("K",⟨default,0,some (.mk (.int 1) ⟨1,2⟩),0,false⟩)]
    resAt := Std.HashMap.ofList [((0,3,4),.const "K")]
    tyAt := Std.HashMap.ofList [((0,3,4),.int),((0,5,6),.bool),((0,7,8),.int)] }
  { st := state, unit := 0, fn := "f", key := "f", stack := ["f"], self := some "receiver" }

def key : Ty := Front.tupTy [.bool,.bool]

def env : TyEnv := TyEnv.extend (fun _ => none) "receiver" .int

def fields (c : Cx) : Cx :=
  ((c.deeper.bindVar BindingOrigin.key.name (c.temp "mapKey")).bind "x").bind "y"

def extended (c : Cx) (Γ : TyEnv) : TyEnv :=
  ((Γ.extend (c.temp "mapKey") key).extend (c.name "x") .bool).extend (c.name "y") .bool

def constant : SExpr := .mk (.path ⟨[⟨"K",3,4⟩],3,4⟩) ⟨3,4⟩

def localBlock : SExpr := .mk (.block (.mk
    [.let_ (.mk .wild ⟨4,5⟩) none (.mk (.bool true) ⟨5,6⟩) ⟨4,6⟩]
    (.mk .selfValue ⟨7,8⟩) ⟨4,8⟩)) ⟨4,8⟩

def cycle (c : Cx) := { fields c with consts := ["K"] }
def capture (c : Cx) := { fields c with self := some ((fields c).temp "l") }
def capturedEnv (c : Cx) := extended c (env.extend ((fields c).temp "l") .int)


def aliasState : Check.St := { caller.st with body := { caller.st.body with
  scopes := [[("(key)",.tuple [.bool,.bool],.none)]] } }
def firstState : Check.St := { caller.st with body := { caller.st.body with
  scopes := [[("x",.bool,.none),("(key)",.tuple [.bool,.bool],.none)]] } }
def valueState : Check.St := { caller.st with body := { caller.st.body with
  scopes := [[("y",.bool,.none),("x",.bool,.none),("(key)",.tuple [.bool,.bool],.none)]] } }

/-- The value hypothesis at 1308417a checked exactly these facts. -/
def prior (Δ : TyEnv) (q : Cx) : Prop :=
  BodyStmt.Frame valueState Δ q ∧ BodyStmt.Separate q ∧
  q.st = caller.st ∧ q.key = caller.key ∧ q.recs = caller.recs ∧
  Δ (caller.temp "mapKey") = some key

private theorem projected (c : Cx) (Γ : TyEnv)
    (frame : BodyStmt.Frame caller.st Γ c) (sep : BodyStmt.Separate c)
    (free : c.temp "mapKey" ∉ c.live) :
    BodyStmt.Frame valueState (extended c Γ) (fields c) ∧ BodyStmt.Separate (fields c) := by
  have write : (Check.bind "(key)" (.tuple [.bool,.bool])).run caller.st = .ok ((),aliasState) := rfl
  have one : (Check.bind "x" .bool).run aliasState = .ok ((),firstState) := rfl
  have two : (Check.bind "y" .bool).run firstState = .ok ((),valueState) := rfl
  have layout : Front.lay c.st Front.layDepth (.tuple [.bool,.bool]) = some key := rfl
  obtain ⟨slot,safe⟩ := keyFrame frame sep free write layout
  have x := slot.afterChoice (Δ := Γ.extend (c.temp "mapKey") key) (σ := .bool)
    safe (fun _ _ => rfl) one rfl
  exact ⟨x.afterChoice (Δ := (Γ.extend (c.temp "mapKey") key).extend (c.name "x") .bool)
    (safe.bind "x") (fun _ _ => rfl) two rfl,(safe.bind "x").bind "y"⟩

private theorem callerSeparate : BodyStmt.Separate caller := by
  refine ⟨?_,by simp [caller]⟩
  intro x eq
  have first := congrArg (fun v : String => v.toList[0]?) (Option.some.inj eq)
  simp [caller,Cx.name,String.toList_append] at first

private theorem callerFrame : BodyStmt.Frame caller.st env caller :=
  ⟨rfl,rfl,rfl,rfl,fun _ => ⟨"receiver",.int,rfl,rfl,rfl⟩,by intros; contradiction⟩

private theorem oldCycle : prior (extended caller env) (cycle caller) := by
  obtain ⟨frame,sep⟩ := projected {caller with consts := ["K"]} env
    ⟨rfl,rfl,rfl,rfl,callerFrame.scope.receiver,callerFrame.scope.visible⟩
    callerSeparate (by simp [Cx.live,caller]; decide)
  exact ⟨frame,sep,rfl,rfl,rfl,rfl⟩

private theorem oldCapture : prior (capturedEnv caller) (capture caller) := by
  let tmp := (fields caller).temp "l"
  let c := { caller with self := some tmp }
  have sep : BodyStmt.Separate c :=
    ⟨fun x eq => Cx.temp_ne_name (fields caller) c "l" x (Option.some.inj eq),by simp [c,caller]⟩
  obtain ⟨frame,safe⟩ := projected c (env.extend tmp .int)
    ⟨rfl,rfl,rfl,rfl,fun _ => ⟨tmp,.int,rfl,rfl,by simp [TyEnv.extend]⟩,
      by intros; contradiction⟩ sep (by simp [Cx.live,c,caller]; decide)
  exact ⟨frame,safe,rfl,rfl,rfl,rfl⟩

def reached (Δ : TyEnv) (q : Cx) : Prop :=
  KeyPrefix env caller [.bool,.bool] ["x","y"] 2 [] Δ q

#eval show Lean.CoreM Unit from do
  let c := caller
  let good := extended c env
  let .ok _ := trAt 7 .empty good (fields c) .int constant
    | throwError "tuple-map value failed to translate K"
  let .error "translator: the constant K needs itself" := trAt 7 .empty good (cycle c) .int constant
    | throwError "fabricated constant cycle did not reject K"
  let .ok _ := trAt 8 .empty good (fields c) .int localBlock
    | throwError "tuple-map value lost the integer receiver"
  let .error "translator: a block has the wrong type" :=
      trAt 8 .empty (capturedEnv c) (capture c) .int localBlock
    | throwError "wildcard let failed to expose the captured receiver"
  IO.println "Verified tuple-map constant and receiver controls"

end KeyExample

open KeyExample in
/-- The checked two-field projection admits the original caller and
excludes both variants even though they satisfy all prior hypotheses. -/
theorem tupleValueContexts :
    reached (extended caller env) (fields caller) ∧
    prior (extended caller env) (cycle caller) ∧ ¬ reached (extended caller env) (cycle caller) ∧
    prior (capturedEnv caller) (capture caller) ∧ ¬ reached (capturedEnv caller) (capture caller) := by
  refine ⟨?_,oldCycle,?_,oldCapture,?_⟩
  · have first := KeyPrefix.field (Γ := env) (base := caller) (ts := [.bool,.bool])
      (whole := ["x","y"]) (i := 0) (x := "x") (rest := ["y"]) (σ := .bool) .start rfl
    exact KeyPrefix.field (σ := .bool) first rfl
  · intro bad
    have h := KeyPrefix.consts bad
    contradiction
  · intro bad
    have space : BodyStmt.Spare caller := by
      intro role _ j _
      refine ⟨?_,by simp [caller]⟩
      intro eq
      have first := congrArg (fun v : String => v.toList[0]?) (Option.some.inj eq)
      simp [caller,BodyStmt.slot,generated,String.toList_append] at first
    exact ((KeyPrefix.spare bad space) "l" (.inl rfl) _ (Nat.le_refl _)).1 rfl

#eval show Lean.CoreM Unit from do
  let names := [
    ``BodyHistory.RecordingFrame.Walks.annotation, ``BodyHistory.RecordingFrame.Walks.binding,
    ``BodyHistory.RecordingFrame.Walks.addStep, ``BodyHistory.RecordingFrame.Walks.stepStmtAt,
    ``drawWrapper,
    ``BodyHistory.RecordingFrame.Walks.valueDomainAt, ``BodyHistory.RecordingFrame.Walks.randomStepAt,
    ``BodyHistory.RecordingFrame.Walks.stepBranchAt, ``BodyHistory.RecordingFrame.Walks.anyStepAt,
    ``randomBeforeWrite, ``anyArmsBeforeWrite,
    ``BodyHistory.RecordingFrame.Walks.notePat, ``BodyHistory.RecordingFrame.Walks.domainWantAt,
    ``BodyHistory.RecordingFrame.Walks.bindersAt, ``BodyHistory.RecordingFrame.Walks.namesAt,
    ``BodyHistory.RecordingFrame.Walks.binderDomains, ``anyArmsFromDomains, ``patternAtValue,
    ``BodyHistory.RecordingFrame.Walks.query, ``BodyHistory.RecordingFrame.Walks.structFields,
    ``BodyHistory.RecordingFrame.Walks.structPattern, ``BodyHistory.RecordingFrame.Walks.letPatternAt,
    ``BodyHistory.RecordingFrame.Walks.checkedDomains,
    ``BodyHistory.RecordingFrame.Walks.extend, ``BodyHistory.RecordingFrame.Walks.fromEmpty,
    ``BodyHistory.RecordingFrame.Walks.resolveCtorAt, ``BodyHistory.RecordingFrame.Walks.patternAt,
    ``BodyHistory.RecordingFrame.Walks.guardPattern, ``BodyHistory.RecordingFrame.Blocks.ofChildren,
    ``BodyHistory.RecordingFrame.Walks.quantBody, ``BodyHistory.RecordingFrame.Walks.comprehension,
    ``chooseInterval, ``filteredSetInterval,
    ``chooseFromBelow, ``filteredFromBelow,
    ``BodyHistory.RecordingFrame.Walks.mapContents, ``BodyHistory.RecordingFrame.mapBeforeStamp,
    ``BodyHistory.RecordingFrame.Walks.mapOfAt, ``mapBeforeWrite,
    ``BodyHistory.RecordingFrame.Walks.ifStepAt, ``BodyHistory.RecordingFrame.Walks.matchStepAt,
    ``BodyHistory.RecordingFrame.Walks.exhaustive, ``ifActionAtRoot,
    ``BodyHistory.RecordingFrame.Walks.expectTy, ``BodyHistory.RecordingFrame.Walks.actionReturn,
    ``BodyHistory.RecordingFrame.Walks.stepAt,
    ``BodyHistory.RecordingFrame.Walks.focusType, ``BodyHistory.RecordingFrame.BlockCalls.ofExpressions,
    ``BodyHistory.RecordingFrame.Walks.ensureMonoAt, ``BodyHistory.RecordingFrame.BlockCalls.ofChildren,
    ``BodyHistory.RecordingFrame.Walks.callArgsAt, ``BodyHistory.RecordingFrame.Walks.actionCallAt,
    ``BodyHistory.RecordingFrame.Walks.stepBlockAt, ``BodyHistory.RecordingFrame.Walks.blockAt,
    ``BodyHistory.RecordingFrame.Walks.bindName, ``BodyHistory.RecordingFrame.Walks.propagate,
    ``BodyHistory.RecordingFrame.Walks.resultStmt, ``BodyHistory.RecordingFrame.Walks.fnBlock,
    ``BodyHistory.RecordingFrame.Blocks.ofStatements, ``propagatingOperand,
    ``BodyHistory.RecordingFrame.BlockCalls.binding, ``BodyHistory.RecordingFrame.BlockCalls.value,
    ``BodyHistory.RecordingFrame.BlockCalls.statement, ``BodyHistory.RecordingFrame.BlockCalls.domain,
    ``BodyHistory.RecordingFrame.BlockCalls.binders, ``BodyHistory.RecordingFrame.Blocks.ofCalls,
    ``BodyHistory.RecordingFrame.Walks.declarationType, ``BodyHistory.RecordingFrame.Rules.ofBodies,
    ``BodyHistory.RecordingFrame.Walks.rangeInput, ``BodyHistory.RecordingFrame.Walks.fairAt,
    ``BodyHistory.RecordingFrame.Rules.ofChecks,
    ``BodyHistory.RecordingFrame.BlockCalls.actionTail, ``windowActionTail,
    ``BodyHistory.RecordingFrame.BlockCalls.stepBranch, ``BodyHistory.RecordingFrame.formulaCalls,
    ``BodyHistory.RecordingFrame.Rules.ofExpressions,
    ``BodyHistory.RecordingFrame.intrinsicBranches, ``BodyHistory.RecordingFrame.Rules.ofIntrinsic,
    ``BodyHistory.RecordingFrame.BlockCalls.ofDepth, ``BodyHistory.RecordingFrame.BlockCalls.ofBelow,
    ``BodyHistory.RecordingFrame.Walks.quantified, ``BodyHistory.RecordingFrame.Walks.filtered,
    ``BodyHistory.RecordingFrame.Walks.mapBody, ``fallbackFromIntrinsic,
    ``BodyHistory.RecordingFrame.ordinaryFrames, ``ordinaryFromBodies,
    ``BodyHistory.RecordingFrame.AssignmentSources.ofRegistry,
    ``BodyHistory.RecordingFrame.AssignmentSources.ofCharge,
    ``BodyHistory.RecordingFrame.definedConstants, ``wantPassive, ``assignedSlotExcluded,
    ``keyedConstantPass,
    ``BodyHistory.RecordingFrame.Walks.needsContext, ``BodyHistory.RecordingFrame.Walks.ifExprAt,
    ``conditionalBeforeStamp,
    ``BodyHistory.RecordingFrame.conditionalSources, ``BodyHistory.RecordingFrame.Walks.conditionalClose,
    ``generatedConditional, ``ordinaryConditionalCollision,
    ``BodyHistory.RecordingFrame.Walks.expectedInt, ``literalProbeInterval,
    ``BodyHistory.RecordingFrame.typeValues, ``BodyHistory.RecordingFrame.Walks.exprInnerAt,
    ``BodyHistory.RecordingFrame.Walks.exprAt, ``wantValues, ``generatedBool,
    ``BodyHistory.RecordingFrame.Walks.attempt, ``BodyHistory.RecordingFrame.Walks.withBody,
    ``BodyHistory.RecordingFrame.Walks.withSubst, ``BodyHistory.RecordingFrame.Walks.withSelfTy,
    ``BodyHistory.RecordingFrame.Walks.inDeclaration, ``generatedDeclaration,
    ``guardLocalAfter, ``guardLocal, ``BodyHistory.RecordingFrame.atBlockOf, ``BodyHistory.RecordingFrame.Rules.fallback,
    ``BodyHistory.RecordingFrame.activeOfState, ``BodyHistory.RecordingFrame.actionPrefix,
    ``BodyHistory.RecordingFrame.actionBoundary, ``BodyHistory.RecordingFrame.predicateBlock,
    ``predicateDestination, ``predicateMemberPlain, ``predicateProbePlain,
    ``BodyHistory.RecordingFrame.predicatePrefix, ``predicateAfterLet,
    ``BodyHistory.RecordingFrame.loopStates, ``BodyHistory.RecordingFrame.Rules.chargedLoop,
    ``BodyHistory.RecordingFrame.activeOfSaved, ``BodyHistory.RecordingFrame.actionStates,
    ``BodyHistory.RecordingFrame.BlockCalls.suffix, ``BodyHistory.RecordingFrame.Walks.actionSuffix,
    ``BodyHistory.RecordingFrame.Rules.inactive, ``inactiveObservation,
    ``guardResumeAfter, ``guardResume, ``guardSuffixAfter, ``guardSuffix,
    ``guardDestinationAfter, ``guardDestination, ``membershipDestinationAfter, ``membershipDestination,
    ``guardAfterLet,
    ``GuardSite.ofVisit, ``generatedOrdinaryEmpty, ``scheduledGuardPlain,
    ``scheduledGuardReadyAfter, ``scheduledGuardReady, ``guardWithFollowingStatement,
    ``LiteralScan.member, ``membershipGuardScan, ``membershipRoom,
    ``pathGuardReady, ``reachedGuardReady, ``guardFromSuffix, ``guardPath, ``guardAtActionDepth,
    ``literalPredicateInputs, ``reachedPredicateReady,
    ``literalGuardInputs, ``predicatePath, ``predicateOccurrence, ``predicateMembershipScan, ``predicateProbeBudget,
    ``LiteralScan.restoreSite, ``LiteralScan.Restores.expectedAt, ``LiteralScan.restoreSet,
    ``LiteralScan.tree, ``LiteralTree.scan, ``LiteralTree.expectedScan, ``nestedMapScan,
    ``BodyHistory.RecordingFrame.actionExit, ``BodyHistory.RecordingFrame.Rules.charged,
    ``chargedActionLookups,
    ``scannedFits, ``LiteralOperand.atCaller,
    ``BodyHistory.RecordingFrame.Walks.inUnit, ``BodyHistory.RecordingFrame.Walks.enter,
    ``BodyHistory.RecordingFrame.Walks.leave, ``BodyHistory.RecordingFrame.Walks.scope,
    ``BodyHistory.RecordingFrame.Rules.action, ``keyedGuardExit,
    ``BodyHistory.RecordingFrame.Walks.read, ``BodyHistory.RecordingFrame.Walks.pure,
    ``BodyHistory.RecordingFrame.Walks.loop, ``BodyHistory.RecordingFrame.Walks.edit,
    ``BodyHistory.RecordingFrame.declareSpecs, ``BodyHistory.RecordingFrame.Walks.arrayLoop,
    ``BodyHistory.RecordingFrame.Walks.failure, ``BodyHistory.RecordingFrame.checkGivens,
    ``BodyHistory.RecordingFrame.registrationPrefix, ``givenAndSpecDestination,
    ``BodyHistory.RecordingFrame.typePassive, ``BodyHistory.RecordingFrame.Rules.typeSlot,
    ``nestedTypeControl,
    ``BodyHistory.RecordingFrame.start, ``BodyHistory.RecordingFrame.selectedEntries,
    ``BodyHistory.RecordingFrame.Walks.bind, ``BodyHistory.RecordingFrame.Rules.gaps,
    ``BodyHistory.RecordingFrame.Rules.ordinary, ``BodyHistory.RecordingFrame.Rules.selected,
    ``ordinaryPass, ``resolvedWithoutBodies, ``BodyHistory.RecordingFrame.Entries.ofRegistry,
    ``ordinaryTypeFrame, ``ordinaryWantFrame, ``wantRules, ``ordinaryRecordings,
    ``BodyHistory.RecordingFrame.Passive.change, ``BodyHistory.RecordingFrame.Sources.same,
    ``BodyHistory.RecordingFrame.Passive.pop, ``BodyHistory.RecordingFrame.Passive.output,
    ``BodyHistory.RecordingFrame.openVisit, ``BodyHistory.RecordingFrame.visits,
    ``BodyHistory.RecordingFrame.Gaps.block, ``instanceReturn,
    ``BodyHistory.RecordingFrame.Carries.refl, ``BodyHistory.RecordingFrame.Carries.trans,
    ``BodyHistory.RecordingFrame.Gaps.whole, ``BodyHistory.RecordingFrame.Gaps.outside,
    ``BodyHistory.RecordingFrame.ordinarySchedule, ``BodyHistory.RecordingFrame.Gaps.around,
    ``BodyHistory.RecordingFrame.Gaps.chosen, ``queuedDestination,
    ``BodyHistory.RecordingFrame.headers, ``BodyHistory.RecordingFrame.Headers.before,
    ``BodyHistory.RecordingFrame.Headers.read, ``BodyHistory.RecordingFrame.Headers.after,
    ``BodyHistory.RecordingFrame.registration, ``BodyHistory.RecordingFrame.ordinarySources,
    ``BodyHistory.RecordingFrame.selectedHeaders, ``omittedHeader, ``keyedRegistration,
    ``BodyHistory.RecordingFrame.specializedStamp, ``BodyHistory.RecordingFrame.specializedExpected,
    ``BodyHistory.RecordingFrame.ordinaryClear, ``BodyHistory.RecordingFrame.ordinaryBody, ``wantClear,
    ``queuedBodySupport, ``generatedSameSpan, ``directSameSpanRejected,
    ``omittedMethodSupport,
    ``expectedWant, ``wantFrame, ``directWant, ``guardInterval, ``guardPlain,
    ``plainMemberChildren, ``guardChildren, ``framedGuardReady, ``narrowingGuardChildren, ``overlappingGuardRejected,
    ``BodyHistory.RecordingFrame.registeredBodies,
    ``BodyHistory.RecordingFrame.frame,
    ``BodyHistory.RecordingFrame.Keeps.bind,
    ``BodyHistory.RecordingFrame.Keeps.attempt,
    ``BodyHistory.RecordingFrame.complete,
    ``BodyHistory.RecordingFrame.Direct.keeps,
    ``BodyHistory.RecordingFrame.ordinaryFrame, ``ordinaryTupleLookup,
    ``directVisitTables, ``directAndEarlyLookup,
    ``literalQueueTables, ``earlyQueueTables, ``lateQueueTables, ``lateTreeReady, ``loweringDestination,
    ``skippedVisitTables, ``scheduledVisitTables, ``skippedMethodLookup,
    ``visitStartTables, ``instanceVisitLookup, ``freeVisitStart,
    ``literalVisitTables, ``literalEntryTables, ``committedGuardAbsence, ``predicateVisitFallback,
    ``checkedProbeTables, ``matchingGuardTables,
    ``drawAfterBinding,
    ``literalActionTables, ``guardLiteralReturn,
    ``literalActionPrefix, ``repeatedGuardLookup,
    ``LiteralCheck.tables, ``literalSuffixTables, ``literalLetAbsence,
    ``RangeVisit.order, ``computedUpperGuard,
    ``ProbeOrder.observe, ``ProbeOrder.literalArgument, ``literalSetGuardReady,
    ``LiteralTree.bitInputs, ``setGuardReady,
    ``mapAtTrace, ``setAtTrace, ``LiteralTree.ready, ``guardDomainValue,
    ``probeChildrenAtVisit, ``plainRangeGuard,
    ``ProbeOrder.writes, ``RangeVisit.writes, ``RangeVisit.endpoints, ``rangeGuardRecordings,
    ``writesAtExit, ``membershipInsideAtVisit, ``guardProbeWrite,
    ``intrinsicProbeTables, ``ProbeOrder.tables, ``membershipTables, ``suffixProbeFallback,
    ``LiteralTree.tables, ``LiteralTree.wantAtRec,
    ``pivotInBounds, ``LiteralTree.probe, ``LiteralTree.pivotState, ``deferredPivot,
    ``collectionOfScan, ``singletonChildObligation, ``receiverChildObligation,
    ``LiteralTree.observe, ``nestedMapWrites,
    ``LiteralTree.setInputsIn, ``DomainIH.literalSet, ``sumSetTranslations,
    ``LiteralTree.collectionAtUse, ``expectedSetTree,
    ``LiteralTree.input, ``LiteralTree.setInputs, ``LiteralTree.mapInputs, ``LiteralTree.collection, ``nestedReachedMap,
    ``setDescendantInside, ``setInsideAtVisit, ``mapInSetWrite,
    ``mapEntryInside, ``mapInsideAtVisit, ``setEntryElementWrite,
    ``LiteralOperand.mapChild, ``booleanMapEntry,
    ``LiteralOperand.read, ``ChildValue.ofReady, ``LiteralOperand.setChild, ``booleanSetEntry,
    ``mapReached, ``setReached, ``emptyIntProbe,
    ``mapNoCoerce, ``setNoCoerce, ``unchangedExit, ``emptyMapExit,
    ``mapNoDestination, ``setNoDestination, ``setTables, ``atomicMapTables, ``atomicSetTables, ``expectedMapWithoutDestination, ``setKeepsFallback,
    ``elementWriteAtVisit, ``setChildrenAtVisit, ``atomicSetElements, ``atomicReachedSet,
    ``setCons, ``pivotSafe, ``elementCost, ``elementRoom, ``elementSnapshot, ``setElementInside, ``sharedElementSpan, ``indexedSetWrite,
    ``enclosedWrite, ``entryWritesAtVisit, ``inferredMapEntries,
    ``mapChildrenAtVisit, ``atomicReachedMap,
    ``returnedEntryWrite, ``lastReturnedEntry,
    ``entryCost, ``entryRoom, ``entrySnapshot, ``mapEntrySnapshot, ``sharedEntrySpan,
    ``ChildValue.term, ``LiteralOperand.argument, ``LiteralOperand.entry, ``ElementCheck.atPost, ``booleanSetChildren, ``atomicEntry,
    ``destinationTables, ``noCoercion, ``atomicTables, ``pairTables, ``mapWithoutDestination,
    ``bindingChildren, ``drawCheck, ``DrawCheck.layouts, ``DrawCheck.domainLayout,
    ``LiteralOperand.value, ``ElementCheck.operand, ``ProbeOrder.rightRecord,
    ``joinLayout, ``ElementCheck.layout, ``mapResultLayout, ``pairLayouts,
    ``setElementTerms, ``ProbeOrder.right, ``checkedBitChildren,
    ``ProbeOrder.domain, ``ProbeOrder.probe, ``ProbeOrder.layouts, ``ProbeOrder.bits,
    ``bitSetLayout, ``scannedLayout, ``probeLayout, ``probeArgument, ``rangeVisit, ``RangeVisit.noBits,
    ``membershipScan, ``probeBits_eq, ``bitSetTerm, ``literalChildren, ``probeChildren,
    ``visitSurvives, ``matchingCollectionLayout, ``returnedCollectionWrite, ``pendingCollectionWrites,
    ``directCollectionCases, ``setLiteralAtVisit, ``mapLiteralAtVisit,
    ``membershipReached, ``membershipAtUse, ``memberProbeAndExit,
    ``widthAtUse, ``widthProbeDomain, ``pendingScan, ``widthPending, ``widthChoice,
    ``UnionPrefix.caller, ``FilterRun.frame, ``ProjectionVisits.inputs, ``plainBooleanProjection,
    ``plainBooleanNameMap, ``BinderScan.valueDomain, ``namedMapAtValueDomain,
    ``namedBinding, ``namedValueBinding,
    ``pendingAtUse, ``optionSetJoin, ``choiceAtJoin,
    ``innerCause, ``noBooleanInner, ``booleanReached, ``noSumInner, ``sumReached,
    ``widthProbeNoTrace,
    ``scannedMembership, ``innerDepth, ``statementReached, ``ValueInputs.cases,
    ``mapVisits, ``setVisits, ``mapPairsRun, ``pairVisit, ``scannedMapLiteral,
    ``nonemptySetRun, ``setLoopRun, ``elementVisit, ``scannedSetLiteral,
    ``mapDomainValue, ``domainWantFrame, ``checkDomainFrame, ``binderEntry,
    ``visitScope, ``reachedLayout, ``tupleRead, ``UnionScan.children,
    ``layoutAtUse, ``setAtUse, ``scannedSet, ``scannedMapName, ``scannedTupleMap,
    ``setScan, ``nameMapScan, ``tupleMapScan, ``mapShape,
    ``mapRoom, ``mapProjectionAtUse, ``scannedMapProjection, ``containsScan, ``mapsScan,
    ``mapsRun, ``methodReceiver, ``mapProbeRun, ``mapsNotWidth, ``mapsAtUse, ``scannedMaps,
    ``containsAtUse, ``scannedContains,
    ``namedRoom, ``namedScan, ``sumNotSequence,
    ``booleanResult, ``sumResult, ``mapProjectionResult, ``chooseAtUse, ``scannedChoose, ``scannedSum,
    ``KeyPrefix.consts, ``KeyPrefix.spare, ``tupleValueContexts,
    ``KeyPrefix.caller, ``KeyOperand.term, ``plainBooleanTupleValue,
    ``BinderScan.domain, ``BinderScan.separated, ``scannedAnyOrdinary, ``scannedUnionChildren,
    ``tupleBinding, ``binderWrite, ``QuantPrefix.unit, ``domainValue,
    ``scannedChildren, ``scannedBoolean, ``tupleAliasShadow, ``booleanScan,
    ``PatternTrail.refl, ``patternLookup, ``domainScans, ``scanAtPrefix,
    ``PlainEndpoint.value, ``PlainEndpoint.term, ``EndpointInput.term, ``literalRangeSets,
    ``EndpointInteger.ofRun, ``EndpointInteger.ordinary, ``EndpointInteger.literal,
    ``computedInput, ``storedNegative,
    ``integerPair, ``EndpointInteger.operands, ``EndpointInteger.widths, ``deferredOperandVisits,
    ``ArithmeticTree.value, ``arithmeticInput, ``computedRange,
    ``literalArithmeticValue, ``EndpointWrite.arithmeticPair, ``rightFirstEndpoint,
    ``EndpointWrite.arithmeticChain, ``threeTermEndpoint,
    ``EndpointWrite.subtractionChain, ``threeDifferences,
    ``EndpointWrite.subtractionPair, ``rightFirstDifference,
    ``subtractionVisits, ``EndpointWrite.subtraction, ``productDifferenceEndpoint,
    ``arithmeticVisits, ``EndpointWrite.literalArithmetic,
    ``EndpointWrite.computed, ``sumEndpointInput,
    ``endpointWrite, ``EndpointWrite.plain, ``EndpointWrite.input, ``sharedEndpointRange,
    ``powersetDomain, ``mapTypeDomain, ``scannedTypeDomain, ``mapRangeSets,
    ``sizedVisits, ``BinderScan.sizedVisits,
    ``scannedRange, ``EndpointVisit.room, ``rangeVisits, ``BinderScan.rangeVisits,
    ``BinderScan.checked, ``patternRestored,
    ``binderBudget, ``boolDomain, ``rangeValue,
    ``quantNil, ``anyBlock, ``anyEmpty, ``noUnion,
    ``noQuantFuel, ``noAnyFuel, ``noPickFuel, ``emptySetElements,
    ``emptyMapEntries, ``armsRun, ``anyBlockRun, ``branchesCons,
    ``ArmPrefix.advance, ``repeatedArm, ``scannedRandom, ``armScans, ``anyEntries, ``choiceDispatch, ``drawVisits,
    ``scannedPicks, ``scannedDraw, ``scannedAnyChildren, ``scannedAny,
    ``AnyPrefix.scanContext, ``armReturn,
    ``anyArms, ``scopeBinders, ``bindersRun, ``bindersCons,
    ``bindersInduction, ``booleanRun, ``anyNotValue, ``booleanNotStep,
    ``selectedTrace, ``choiceSuffix, ``guardOperand, ``anyVisit,
    ``selfAvailable, ``noMissingSelf, ``noBoolBlockAtInt, ``noBoolResultAtInt,
    ``noBoolActionAtInt, ``extendBinder, ``LocalBinders.frame, ``anyShadowsInt,
    ``LocalBinders.advance, ``elements, ``moreValue, ``setLiteral,
    ``emptyBracesMap, ``firstEntryReceiver, ``entryStep, ``entries, ``mapLiteral, ``interval,
    ``bitMembership, ``setMembership, ``rangeMembership, ``containsKey,
    ``mapsValue, ``DomainChild.term, ``recordedBound, ``rangeDomain,
    ``LocalBinders.enter, ``walkBinders, ``nameBinding, ``quantNameBinding,
    ``nameRun, ``checkedName, ``quantify, ``boolean,
    ``choose, ``mapOfName, ``sum, ``closedCount,
    ``emptyLeaf, ``random, ``picks, ``mapsChild,
    ``AnyPrefix.separate, ``separatedNameBinding, ``anyRejectsCapture, ``anyReachesShadow,
    ``oneOf, ``anyBinders, ``anyStep, ``setRun,
    ``setLayout, ``finalBinder, ``setComprehension, ``keyFields,
    ``closedDomain, ``closedBudget, ``nestedProbeBudget, ``scannedClosedCost, ``nestedProbeScan,
    ``unionSizeAtPrefix, ``middleProbeExhausted,
    ``Fuel.domain, ``raisedProbe,
    ``typedProbeBudget, ``raisedRangeProbe, ``listedProbeFallback,
    ``typedBinderProbe, ``typedOuterStep,
    ``UnionPrefix.separate, ``unionBinders, ``twoBinderProjection,
    ``unionPreserves, ``unionNameBinding, ``unionSlots,
    ``outerProbe, ``outerBinder, ``outerRetryBoundary, ``outerBoolName,
    ``mapNameRun, ``mapLayout, ``checkedMapName, ``expectedMapDomain,
    ``tupleNames, ``keyArity, ``tupleMapRun, ``tupleMap, ``tupleOrder, ``tupleWritesBoth,
    ``tupleBudget, ``keyScope, ``checkedTupleMap, ``tupleValueBoundary,
    ``keyFrame, ``keyBody, ``literalProbe, ``probeRun,
    ``membership, ``declaredContains]
  for name in names do
    for ax in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
  IO.println s!"Verified {names.length} quantifier axiom reports"

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyQuant
