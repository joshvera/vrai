import Pipeline.Surface.Tr.Whole.Records.BodyStmtInputs

/-! F0019, #440. Separate the result of evaluating a key expression
from quoting its members as terms and spending the statement budget. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Picks
open _root_.Surface TypedTLA
open _root_.Surface.Check (St)
open BodyLimits (RequestRoots PicksScan enumeration)

variable {st : St} {rs : RequestRoots st} {Γ : TyEnv} {c : Cx} {Φ : FnTyEnv} {κ : Ty}
  {e : SExpr} {dom : Tm Φ Γ (.set κ)} {ks : List (Tm Φ Γ κ)}

private theorem quoteMembers {xs : List Val} (hit : quoteAllAt κ xs = some ks) :
    ks.length = xs.length ∧ ∀ x ∈ xs, ∃ a : Tm Φ Γ κ, quoteAt κ x = some a := by
  induction xs generalizing ks with
  | nil => rw [quoteAllAt] at hit; cases hit; simp
  | cons x xs ih =>
    rw [quoteAllAt] at hit
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at hit
    obtain ⟨a,key,ts,tail,rfl⟩ := hit
    obtain ⟨len,rest⟩ := ih tail
    refine ⟨by simp [len],?_⟩
    intro y mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨a,key⟩
    · exact rest y mem

theorem evaluated (closed : closedElems (Φ := Φ) (Γ := Γ) "maps" κ dom.e = .ok ks) :
    ∃ xs, evalM elabCfg .empty (fun _ => none) dom.e = .ok (.set xs) ∧
      ks.length = xs.length ∧ ∀ x ∈ xs, ∃ a : Tm Φ Γ κ, quoteAt κ x = some a := by
  unfold closedElems at closed
  split at closed <;> try contradiction
  rename_i xs done
  split at closed <;> try contradiction
  rename_i ts hit
  cases closed
  exact ⟨xs,done,quoteMembers hit⟩

private theorem insertSize (x : Val) (xs : List Val) :
    (insertSorted x xs).length = xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons y ys ih => rw [insertSorted]; split <;> simp [ih]

private theorem sortedSize (xs : List Val) : (sortVals xs).length = xs.length := by
  induction xs <;> simp [sortVals,insertSize, *]

private theorem uniqueSize (xs : List Val) : (dedupSorted xs).length ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    cases xs with
    | nil => exact Nat.le_refl _
    | cons y ys =>
      rw [dedupSorted]
      split <;> simp only [List.length_cons] at * <;> omega

theorem intervalSize (lo hi : Int) :
    (makeRangeSet lo hi).length ≤ (hi-lo+1).toNat := by
  unfold makeRangeSet
  split
  · simp
  · exact Nat.le_trans (uniqueSize _) (by simp [sortedSize])

/-- This is a relation on source and target observations. It does not
mention picks, fuel or translation of the value set. -/
def Observed (c : Cx) (e : SExpr) (dom : Tm Φ Γ (.set κ)) : Prop :=
  ∀ xs, evalM elabCfg .empty (fun _ => none) dom.e = .ok (.set xs) →
    xs ≠ [] → (∀ x ∈ xs, ∃ a : Tm Φ Γ κ, quoteAt κ x = some a) →
    ∀ strategy, enumeration (scanCx c) e = .ok strategy →
      match strategy with
      | .closed count => xs.length ≤ count
      | .fallback _ => False

theorem observedRange {lo hi : Tm Φ Γ .int} {x y : Int}
    (left : evalM elabCfg .empty (fun _ => none) lo.e = .ok (.int x))
    (right : evalM elabCfg .empty (fun _ => none) hi.e = .ok (.int y))
    (source : enumeration (scanCx c) e = .ok (.closed (y-x+1).toNat)) :
    Observed c e (Tm.rangeSet lo hi) := by
  intro xs run _ _ strategy ok
  cases Except.ok.inj (source.symm.trans ok)
  change evalM _ _ _ (.rangeSet lo.e hi.e) = _ at run
  rw [evalM,left,right] at run
  cases run
  exact intervalSize x y

/-- Successful evaluation of an exclusive interval exposes either the
original upper value or a folded literal with a representable predecessor.
The latter also covers an exclusive upper bound of 2^63. -/
def UpperValue (hi : Tm Φ Γ .int) (y : Int) : Prop :=
  evalM elabCfg .empty (fun _ => none) hi.e = .ok (.int y) ∨
    hi.e = .intLit y ∧ inI64b (y-1) = true

private theorem differenceSize (x y : Int) :
    (canonSet ((makeRangeSet x y).filter fun z => decide (¬ z ∈ [Val.int y]))).length ≤
      (y-x).toNat := by
  apply Nat.le_trans (uniqueSize _)
  rw [sortedSize]
  by_cases lt : y < x
  · simp [makeRangeSet,lt]
  have mem : Val.int y ∈ makeRangeSet x y := by
    simp only [makeRangeSet,lt,↓reduceIte,mem_canonSet,List.mem_map,List.mem_range]
    exact ⟨(y-x).toNat, by omega, congrArg Val.int (by omega)⟩
  have sub := List.filter_sublist (p := fun z => decide (¬ z ∈ [Val.int y]))
    (l := makeRangeSet x y)
  have strict := sub.length_le
  have size := intervalSize x y
  apply Classical.byContradiction
  intro tooMany
  have same := sub.eq_of_length (by omega)
  have keep := List.filter_eq_self.mp same _ mem
  simp at keep

private theorem difference {lo hi : Tm Φ Γ .int} {xs : List Val}
    (run : evalM elabCfg .empty (fun _ => none)
      (Tm.setDiff (Tm.rangeSet lo hi) (setLit .int [hi])).e = .ok (.set xs)) :
    ∃ x y, evalM elabCfg .empty (fun _ => none) lo.e = .ok (.int x) ∧
      UpperValue hi y ∧ xs.length ≤ (y-x).toNat := by
  simp only [Tm.setDiff,Tm.rangeSet,setLit,Tm.setInsert,Tm.setEmpty,evalM] at run
  cases left : evalM elabCfg .empty (fun _ => none) lo.e with
  | err => rw [left] at run; contradiction
  | ok l =>
    rw [left] at run
    cases l <;> try contradiction
    cases right : evalM elabCfg .empty (fun _ => none) hi.e with
    | err => rw [right] at run; contradiction
    | ok r =>
      rw [right] at run
      cases r <;> try contradiction
      rename_i x y
      have hs : canonSet [Val.int y] = [Val.int y] := rfl
      simp only [hs] at run
      cases run
      exact ⟨x,y,rfl,.inl right,differenceSize x y⟩

theorem exclusive {lo hi : Tm Φ Γ .int} {xs : List Val}
    (run : evalM elabCfg .empty (fun _ => none) (rangeExcl lo hi).e = .ok (.set xs)) :
    ∃ x y, evalM elabCfg .empty (fun _ => none) lo.e = .ok (.int x) ∧
      UpperValue hi y ∧ xs.length ≤ (y-x).toNat := by
  unfold rangeExcl at run
  split at run
  · rename_i y lit
    split at run
    · rename_i fit
      have endValue := IntMode.chk_of elabCfg.ints (inI64b_iff.mp fit)
      simp only [Tm.rangeSet,Tm.intLit,evalM,endValue] at run
      cases left : evalM elabCfg .empty (fun _ => none) lo.e with
      | err => rw [left] at run; contradiction
      | ok l =>
        rw [left] at run
        cases l <;> try contradiction
        cases run
        rename_i x
        exact ⟨x,y,rfl,.inr ⟨lit,fit⟩,Nat.le_trans (intervalSize x (y-1)) (by omega)⟩
    · exact difference run
  · exact difference run

open BodyLimits (observe typed)

private theorem setSlot {d b v u n} (input : Operand c Γ d b e none v u n κ) :
    (typed (scanCx c) e.sp).any Check.isBv = false := by
  obtain ⟨raw,read,_,eq⟩ := TypeWrite.agreement input.run input.frame.recording input.slot
  have hit : typed (scanCx c) e.sp = some raw := read
  rw [hit]
  have lay := input.layout
  rw [← eq rfl] at lay
  cases raw <;> try rfl
  rw [show Front.layDepth = 999+1 from rfl] at lay
  simp [Front.lay] at lay
  split at lay <;> cases lay

private theorem finishCount {a : Cx} {s : Span} {n : Nat}
    (ordinary : (typed a s).any Check.isBv = false) :
    BodyLimits.Observation.finish a s (.count n) = .ok (.count n) ∨
    BodyLimits.Observation.finish a s (.count n) = .error .unknown := by
  simp only [BodyLimits.Observation.finish,ordinary,Bool.false_eq_true,↓reduceIte]
  split
  · split
    · simp only [BodyLimits.Observation.convert]
      split
      · exact .inr rfl
      · split <;> first | exact .inl rfl | exact .inr rfl
    · exact .inr rfl
  · exact .inl rfl

/-- A count at a checked set site cannot be reclassified as unquotable
by a bit-vector slot. Unknown observations cannot pass enumeration. -/
theorem rangeCount {l h : SExpr} {incl : Bool} {s : Span} {d b v u n x y answer}
    (input : Operand c Γ d b (.mk (.range l h incl) s) none v u n κ)
    (left : observe 999 (scanCx c) [] none l = .ok (.int x))
    (right : BodyLimits.Observation.upper 999 (scanCx c) h incl (observe 999 (scanCx c) [] none h) = .ok (.int y))
    (ok : enumeration (scanCx c) (.mk (.range l h incl) s) = .ok answer) :
    answer = .closed (y-x+(if incl then 1 else 0)).toNat := by
  rw [BodyLimits.enumeration_eq,BodyLimits.observe_mk,BodyLimits.Observation.step] at ok
  simp only [left,right,Bind.bind,Except.bind,pure,Except.pure] at ok
  rcases finishCount (s := s) (n := (y-x+(if incl then 1 else 0)).toNat) (setSlot input) with hit | fail
  · rw [hit] at ok; cases ok; rfl
  · rw [fail] at ok; contradiction

def Endpoint (c : Cx) (e : SExpr) (incl : Bool) (a : Tm Φ Γ .int) : Prop :=
  ∀ y, (if incl then evalM elabCfg .empty (fun _ => none) a.e = .ok (.int y)
        else UpperValue a y) →
    BodyLimits.Observation.upper 999 (scanCx c) e incl
      (observe 999 (scanCx c) [] none e) = .ok (.int y)

private theorem checkedInt {i y : Int} (ok : elabCfg.ints.chk i = .ok (.int y)) :
    y = i ∧ inI64b i = true := by
  simp only [elabCfg,IntMode.chk] at ok
  split at ok <;> cases ok
  exact ⟨rfl,by assumption⟩

private theorem integerEnd {i y : Int} {incl : Bool}
    (hit : if incl then evalM elabCfg .empty (fun _ => none) (.intLit i) = .ok (.int y)
      else UpperValue (Tm.intLit (Φ := Φ) (Γ := Γ) i) y) :
    y = i ∧ (inI64b i = true ∨ incl = false ∧ inI64b (i-1) = true) := by
  cases incl <;> simp only [Bool.false_eq_true,↓reduceIte,UpperValue,Tm.intLit,evalM] at hit
  · rcases hit with ev | ⟨eq,fit⟩
    · obtain ⟨rfl,fit⟩ := checkedInt ev
      exact ⟨rfl,.inl fit⟩
    · cases eq
      exact ⟨rfl,.inr ⟨rfl,fit⟩⟩
  · obtain ⟨rfl,fit⟩ := checkedInt hit
    exact ⟨rfl,.inl fit⟩

/-- The translator and observer fold exactly one negation applied
directly to a literal. The inner literal is not evaluated separately. -/
inductive Literal : ExprKind → Int → Prop where
  | direct (i : Int) : Literal (.int i) i
  | negated (i : Int) (inner : Span) : Literal (.unary .neg (.mk (.int i) inner)) (-i)

/-- A plain integer endpoint agrees even if only its predecessor fits. -/
theorem literalEnd {s : Span} {i : Int} {incl : Bool} {a : Tm Φ Γ .int} {n k}
    (shape : Literal k i)
    (plain : c.wantAtRec c.unit s = none) (read : c.tyAtRec c.unit s = some .int)
    (term : trAt n Φ Γ c .int (.mk k s) = .ok a) :
    Endpoint c (.mk k s) incl a := by
  have eq : a = Tm.intLit i := by
    cases n with
    | zero => rw [trAt] at term; contradiction
    | succ n =>
      cases n with
      | zero => simp only [trAt] at term; rw [tr] at term; contradiction
      | succ n =>
        have noBv : bvAt c s = none := by unfold bvAt; rw [read]; rfl
        cases shape <;> simp only [trAt] at term <;> rw [tr,plain,noBv] at term <;>
          exact (Except.ok.inj term).symm
  subst a
  intro y hit
  obtain ⟨rfl,fit⟩ := integerEnd (Φ := Φ) (Γ := Γ) (incl := incl) (i := i) hit
  have raw : (scanCx c).wantAtRec (scanCx c).unit s = none := plain
  have ty : typed (scanCx c) s = some .int := read
  have seen : observe 999 (scanCx c) [] none (.mk k s) =
      (BodyLimits.checked y >>= BodyLimits.Observation.finish (scanCx c) s) := by
    cases shape <;> rw [BodyLimits.observe_mk,BodyLimits.Observation.step] <;> rfl
  rw [seen]
  by_cases ok : inI64b y = true
  · simp only [BodyLimits.checked,ok,↓reduceIte,Bind.bind,Except.bind,
      BodyLimits.Observation.finish,raw,ty]
    cases incl <;> rfl
  · obtain ⟨rfl,pred⟩ := fit.resolve_left ok
    have head : BodyLimits.Observation.head 999 (scanCx c) (.mk k s) = .literal y := by
      cases shape <;> rw [BodyLimits.Observation.head] <;>
        simp [BodyLimits.Observation.variableAt,Expr.k,Expr.sp,raw]
    simp [BodyLimits.checked,ok,Bind.bind,Except.bind,BodyLimits.Observation.upper,head,pred]

/-- It suffices to compare the two endpoints. Exclusive intervals can
evaluate even when the unfolded upper endpoint would overflow. -/
theorem observedInterval {l h : SExpr} {incl : Bool} {s : Span} {d b v u n}
    {lo hi : Tm Φ Γ .int}
    (input : Operand c Γ d b (.mk (.range l h incl) s) none v u n .int)
    (left : ∀ x, evalM elabCfg .empty (fun _ => none) lo.e = .ok (.int x) →
      observe 999 (scanCx c) [] none l = .ok (.int x))
    (right : ∀ x, evalM elabCfg .empty (fun _ => none) lo.e = .ok (.int x) →
      ∀ y, (if incl then evalM elabCfg .empty (fun _ => none) hi.e = .ok (.int y)
        else UpperValue hi y) →
      BodyLimits.Observation.upper 999 (scanCx c) h incl
        (observe 999 (scanCx c) [] none h) = .ok (.int y)) :
    Observed c (.mk (.range l h incl) s) (if incl then Tm.rangeSet lo hi else rangeExcl lo hi) := by
  intro xs run _ _ strategy ok
  cases incl with
  | false =>
    obtain ⟨x,y,lx,hy,size⟩ := exclusive (lo := lo) (hi := hi) run
    cases rangeCount input (left x lx) (right x lx y hy) ok
    simpa using size
  | true =>
    change evalM _ _ _ (.rangeSet lo.e hi.e) = _ at run
    rw [evalM] at run
    cases lx : evalM elabCfg .empty (fun _ => none) lo.e with
    | err => rw [lx] at run; contradiction
    | ok a =>
      rw [lx] at run
      cases a <;> try contradiction
      cases hy : evalM elabCfg .empty (fun _ => none) hi.e with
      | err => rw [hy] at run; contradiction
      | ok z =>
        rw [hy] at run
        cases z <;> try contradiction
        rename_i x y
        cases run
        cases rangeCount input (left x lx) (right x lx y hy) ok
        exact intervalSize x y

def PlainInt (c : Cx) (e : SExpr) : Prop :=
  ∃ k i s, e = .mk k s ∧ Literal k i ∧ c.wantAtRec c.unit s = none ∧ c.tyAtRec c.unit s = some .int

private theorem endpointOf {n} {a : Tm Φ Γ .int} {incl : Bool}
    (term : trAt n Φ Γ c .int e = .ok a)
    (other : ¬ PlainInt c e → Endpoint c e incl a) : Endpoint c e incl a := by
  by_cases simple : PlainInt c e
  · obtain ⟨k,i,s,rfl,shape,plain,read⟩ := simple
    exact literalEnd shape plain read term
  exact other simple

/-- Require agreement only for the two actual translations, and only
for the upper endpoint when the lower endpoint evaluates. -/
def Bounds (Φ : FnTyEnv) (Γ : TyEnv) (c : Cx) (n : Nat) (l h : SExpr) (incl : Bool) : Prop :=
  ∀ lo hi : Tm Φ Γ .int, trAt n Φ Γ c .int l = .ok lo → trAt n Φ Γ c .int h = .ok hi →
    (¬ PlainInt c l → Endpoint c l true lo) ∧
    (∀ x, evalM elabCfg .empty (fun _ => none) lo.e = .ok (.int x) →
      ¬ PlainInt c h → Endpoint c h incl hi)

theorem rangeTranslation {l h : SExpr} {incl : Bool} {s : Span} {d b v u n}
    (input : Operand c Γ d b (.mk (.range l h incl) s) none v u n κ)
    (plain : c.wantAtRec c.unit s = none)
    (term : tr n Φ Γ c (.mk (.range l h incl) s) = .ok ⟨.set κ,dom⟩)
    (bounds : Bounds Φ Γ c (n-1) l h incl) :
    Observed c (.mk (.range l h incl) s) dom := by
  cases n with
  | zero => rw [tr] at term; contradiction
  | succ n =>
    rw [tr,plain] at term
    cases left : trAt n Φ Γ c .int l with
    | error => rw [left] at term; contradiction
    | ok lo =>
      rw [left] at term
      cases right : trAt n Φ Γ c .int h with
      | error => rw [right] at term; contradiction
      | ok hi =>
        rw [right] at term
        change Except.ok (⟨.set .int,if incl then Tm.rangeSet lo hi else rangeExcl lo hi⟩ : STm Φ Γ) = _ at term
        cases term
        obtain ⟨lower,upper⟩ := bounds lo hi left right
        apply observedInterval (lo := lo) (hi := hi) input
        · exact endpointOf left lower
        · intro x hit
          exact endpointOf right (upper x hit)

theorem observedEmpty (empty : dom.e = .setEmpty) : Observed c e dom := by
  intro xs run many
  rw [empty,evalM] at run
  cases run
  exact False.elim (many rfl)

theorem observedVariable {x} (free : dom.e = .var x) : Observed c e dom := by
  intro xs run
  rw [free,evalM] at run
  contradiction

private theorem strategy {n vals} (seen : PicksScan c n e vals) :
    ∃ s, enumeration c e = .ok s := by
  unfold PicksScan at seen
  obtain ⟨_,_,rest⟩ := BodyLimits.splitRun seen
  obtain ⟨_,_,last⟩ := BodyLimits.splitRun rest
  split at last
  · contradiction
  · exact ⟨_,by assumption⟩
  · exact ⟨_,by assumption⟩

/-- The scanner rejects an unknown strategy. A nonempty closed read
also rules out fallback. Quoting preserves the number of values. -/
theorem count {n vals}
    (seen : PicksScan (scanCx c) n e vals) (obs : Observed c e dom)
    (closed : closedElems (Φ := Φ) (Γ := Γ) "maps" κ dom.e = .ok ks) (nonempty : ks ≠ []) :
    ∃ size, enumeration (scanCx c) e = .ok (.closed size) ∧ ks.length ≤ size := by
  obtain ⟨xs,run,len,quotes⟩ := evaluated (dom := dom) closed
  have many : xs ≠ [] := by
    intro eq
    apply nonempty
    exact List.length_eq_zero_iff.mp (by rw [len,eq]; rfl)
  obtain ⟨answer,hit⟩ := strategy seen
  have size := obs xs run many quotes answer hit
  cases answer with
  | fallback => contradiction
  | closed n => exact ⟨n,hit,len ▸ size⟩

theorem Operand.room {d b w v u n} (input : Operand c Γ d b e w v u n κ) : 0 < n := by
  have scan : ∃ a : BodyLimits.ScanCx,
      BodyLimits.Failure.visit (999+1) a n (.value e) = .ok () := ⟨_,input.scan⟩
  obtain ⟨a,ok⟩ := scan
  exact Nat.zero_lt_of_lt (BodyLimits.Failure.valueSite (d := 999) ok).2

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Picks
