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

theorem setSlot {d b v u n} (input : Operand c Γ d b e none v u n κ) :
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

private theorem literalTerm {s : Span} {i : Int} {a : Tm Φ Γ .int} {n k}
    (shape : Literal k i)
    (plain : c.wantAtRec c.unit s = none) (read : c.tyAtRec c.unit s = some .int)
    (term : trAt n Φ Γ c .int (.mk k s) = .ok a) :
    a = Tm.intLit i := by
  cases n with
  | zero => rw [trAt] at term; contradiction
  | succ n =>
    cases n with
    | zero => simp only [trAt] at term; rw [tr] at term; contradiction
    | succ n =>
      have noBv : bvAt c s = none := by unfold bvAt; rw [read]; rfl
      cases shape <;> simp only [trAt] at term <;> rw [tr,plain,noBv] at term <;>
        exact (Except.ok.inj term).symm

private theorem literalObservation {s : Span} {i : Int} {k : ExprKind}
    (shape : Literal k i) (depth : Nat) (a : Cx) :
    observe (depth+1) a [] none (.mk k s) =
      (BodyLimits.checked i >>= BodyLimits.Observation.finish a s) := by
  cases shape <;> rw [BodyLimits.observe_mk,BodyLimits.Observation.step] <;> rfl

/-- A plain integer endpoint agrees even if only its predecessor fits. -/
theorem literalEnd {s : Span} {i : Int} {incl : Bool} {a : Tm Φ Γ .int} {n k}
    (shape : Literal k i)
    (plain : c.wantAtRec c.unit s = none) (read : c.tyAtRec c.unit s = some .int)
    (term : trAt n Φ Γ c .int (.mk k s) = .ok a) :
    Endpoint c (.mk k s) incl a := by
  have eq := literalTerm shape plain read term
  subst a
  intro y hit
  obtain ⟨rfl,fit⟩ := integerEnd (Φ := Φ) (Γ := Γ) (incl := incl) (i := i) hit
  have raw : (scanCx c).wantAtRec (scanCx c).unit s = none := plain
  have ty : typed (scanCx c) s = some .int := read
  rw [literalObservation shape 998]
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

private theorem distinctSorted {xs : List Val} (sorted : IsSorted xs) :
    (dedupSorted xs).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a xs ih =>
    cases xs with
    | nil => simp [dedupSorted]
    | cons b bs =>
      have tail := ih sorted.2
      rw [dedupSorted]
      split
      · exact tail
      · rename_i ne
        refine List.nodup_cons.mpr ⟨?_,tail⟩
        intro mem
        rcases List.mem_cons.mp (mem_dedupSorted.mp mem) with same | later
        · exact ne same
        rcases Val.lt_trichotomy a b with ab | eq | ba
        · exact sorted.2.1 a later ab
        · exact ne eq
        · exact sorted.1 b List.mem_cons_self ba

private theorem consValue {t : Tm Φ Γ κ} {ts : List (Tm Φ Γ κ)} {xs : List Val}
    (run : evalM elabCfg .empty (fun _ => none) (setLit κ (t::ts)).e = .ok (.set xs)) :
    ∃ x ys, evalM elabCfg .empty (fun _ => none) t.e = .ok x ∧
      evalM elabCfg .empty (fun _ => none) (setLit κ ts).e = .ok (.set ys) ∧
      xs = canonSet (x::ys) := by
  rw [setLit,Tm.setInsert,evalM] at run
  cases first : evalM elabCfg .empty (fun _ => none) t.e with
  | err => rw [first] at run; contradiction
  | ok v =>
    rw [first] at run
    cases last : evalM elabCfg .empty (fun _ => none) (setLit κ ts).e with
    | err => rw [last] at run; contradiction
    | ok w =>
      rw [last] at run
      cases w <;> try contradiction
      cases run
      exact ⟨_,_,rfl,rfl,rfl⟩

theorem literalMembers {ts : List (Tm Φ Γ κ)} {xs : List Val}
    (run : evalM elabCfg .empty (fun _ => none) (setLit κ ts).e = .ok (.set xs)) :
    xs.Nodup ∧ ∀ x ∈ xs, ∃ t ∈ ts, evalM elabCfg .empty (fun _ => none) t.e = .ok x := by
  induction ts generalizing xs with
  | nil =>
    simp only [setLit,Tm.setEmpty,evalM] at run
    cases run
    simp
  | cons t ts ih =>
    obtain ⟨v,ys,first,last,rfl⟩ := consValue run
    refine ⟨distinctSorted (sortVals_sorted _),?_⟩
    intro x mem
    rcases List.mem_cons.mp (mem_canonSet.mp mem) with rfl | tail
    · exact ⟨t,List.mem_cons_self,first⟩
    obtain ⟨child,hit,ev⟩ := (ih last).2 x tail
    exact ⟨child,List.mem_cons_of_mem _ hit,ev⟩

private theorem factEquality : LawfulBEq BodyLimits.Fact where
  rfl := by
    intro a
    cases a <;> simp [BEq.beq,BodyLimits.instBEqFact.beq]
  eq_of_beq := by
    intro a b
    cases a <;> cases b <;> simp [BEq.beq,BodyLimits.instBEqFact.beq]

def scalarValue (c : Cx) : BodyLimits.Fact → Option Val
  | .int i => some (.int i)
  | .bool b => some (.bool b)
  | .atom t i => some (.atom (c.atomBase t + i))
  | _ => none

/-- Every target member needs a source witness. Distinct source atoms
may share an encoding without invalidating this upper bound. -/
theorem literalSize {vs : List BodyLimits.Fact} {xs : List Val} (distinct : xs.Nodup)
    (cover : ∀ x ∈ xs, ∃ v ∈ vs, scalarValue c v = some x) :
    xs.length ≤ vs.eraseDups.length := by
  letI := factEquality
  apply Nat.le_trans _ (List.length_filterMap_le (scalarValue c) vs.eraseDups)
  apply distinct.length_le_of_subset
  intro x mem
  obtain ⟨v,hit,eq⟩ := cover x mem
  exact List.mem_filterMap.mpr ⟨v,List.mem_eraseDups.mpr hit,eq⟩

variable {depth : Nat} {stack : List String}

/-- The scanner keeps the caller's constant stack when entering a value.
The translator adds the constant. Both read the same unit and instance. -/
def Element (c : Cx) (depth : Nat) (stack : List String) (e : SExpr) (t : Tm Φ Γ κ) : Prop :=
  ∀ x, evalM elabCfg .empty (fun _ => none) t.e = .ok x →
    (∃ a : Tm Φ Γ κ, quoteAt κ x = some a) →
    ∃ v, observe (depth+1) (scanCx {c with consts := stack}) [] none e = .ok v ∧ scalarValue c v = some x

/-- Resolution is read at the path span. The expression's span is used
separately for the conversion and bit-vector checks. -/
inductive AtomRead (c : Cx) : ExprKind → Nat → Nat → Prop where
  | path {p : _root_.Surface.Path} {tid i : Nat}
      (read : c.resAtRec c.unit p.span = some (.atom tid i)) :
      AtomRead c (.path p) tid i
  | member {p : _root_.Surface.Path} {ts : List TypeExpr} {m : Ident} {tid i : Nat}
      (read : c.resAtRec c.unit p.span = some (.atom tid i)) :
      AtomRead c (.genericPath p ts (some m)) tid i

private theorem atomTerm {n tid i k s} {t : Tm Φ Γ .atom}
    (atom : AtomRead c k tid i) (plain : c.wantAtRec c.unit s = none)
    (term : trAt n Φ Γ c .atom (.mk k s) = .ok t) :
    t = Tm.atomLit (c.atomBase tid + i) := by
  cases n with
  | zero => rw [trAt] at term; contradiction
  | succ n =>
    simp only [trAt] at term
    cases n with
    | zero => rw [tr] at term; contradiction
    | succ n =>
      cases atom with
      | path read | member read =>
        rw [tr,plain] at term
        cases n with
        | zero => rw [trPath] at term; contradiction
        | succ n =>
          rw [trPath,Cx.res,read] at term
          exact (Except.ok.inj term).symm

theorem atomElement {n tid i k s} {t : Tm Φ Γ .atom}
    (atom : AtomRead c k tid i) (plain : c.wantAtRec c.unit s = none)
    (slot : (typed (scanCx c) s).any Check.isBv = false)
    (term : trAt n Φ Γ c .atom (.mk k s) = .ok t) : Element c depth stack (.mk k s) t := by
  have eq := atomTerm atom plain term
  subst t
  intro x hit _
  cases hit
  refine ⟨.atom tid i,?_,rfl⟩
  let view := scanCx {c with consts := stack}
  have raw : view.wantAtRec view.unit s = none := plain
  have ordinary : (typed view s).any Check.isBv = false := slot
  cases atom with
  | path read | member read =>
    have found : BodyLimits.resolved view _ = some (.atom tid i) := read
    unfold view at raw ordinary found
    rw [BodyLimits.observe_mk,BodyLimits.Observation.step]
    simp only [BodyLimits.Observation.read,found,Bind.bind,Except.bind,pure,Except.pure,
      BodyLimits.Observation.finish,raw,ordinary,Bool.false_eq_true,↓reduceIte]

inductive PlainElement (c : Cx) : Ty → SExpr → Prop where
  | int {e : SExpr} (lit : PlainInt c e) : PlainElement c .int e
  | bool {b : Bool} {s : Span} (plain : c.wantAtRec c.unit s = none)
      (slot : (typed (scanCx c) s).any Check.isBv = false) :
      PlainElement c .bool (.mk (.bool b) s)
  | atom {k : ExprKind} {tid i : Nat} {s : Span} (read : AtomRead c k tid i)
      (plain : c.wantAtRec c.unit s = none)
      (slot : (typed (scanCx c) s).any Check.isBv = false) :
      PlainElement c .atom (.mk k s)

theorem plainElement {n} {t : Tm Φ Γ κ}
    (simple : PlainElement c κ e) (term : trAt n Φ Γ c κ e = .ok t) : Element c depth stack e t := by
  cases simple with
  | int lit =>
    obtain ⟨k,i,s,rfl,shape,plain,read⟩ := lit
    intro x hit _
    have form := literalTerm shape plain read term
    subst t
    simp only [Tm.intLit,evalM,elabCfg,IntMode.chk] at hit
    split at hit <;> cases hit
    refine ⟨.int i,?_,rfl⟩
    have ok : inI64b i = true := by assumption
    let view := scanCx {c with consts := stack}
    have raw : view.wantAtRec view.unit s = none := plain
    have ty : typed view s = some .int := read
    unfold view at raw ty
    rw [literalObservation shape depth]
    simp only [BodyLimits.checked,ok,↓reduceIte,Bind.bind,Except.bind,
      BodyLimits.Observation.finish,raw,ty]
    rfl
  | atom read plain slot => exact atomElement read plain slot term
  | @bool b s plain slot =>
    let view := scanCx {c with consts := stack}
    have raw : view.wantAtRec view.unit s = none := plain
    have ordinary : (typed view s).any Check.isBv = false := slot
    cases n with
    | zero => rw [trAt] at term; contradiction
    | succ n =>
      cases n with
      | zero => simp only [trAt] at term; rw [tr] at term; contradiction
      | succ n =>
        simp only [trAt] at term
        rw [tr,plain] at term
        cases term
        intro x hit _
        cases hit
        refine ⟨.bool b,?_,rfl⟩
        unfold view at raw ordinary
        rw [BodyLimits.observe_mk,BodyLimits.Observation.step]
        simp only [Bind.bind,Except.bind,pure,Except.pure,BodyLimits.Observation.finish,
          raw,ordinary,Bool.false_eq_true,↓reduceIte]

def Elements (Φ : FnTyEnv) (Γ : TyEnv) (c : Cx) (depth : Nat) (stack : List String)
    (κ : Ty) (n : Nat) (es : List SExpr) : Prop :=
  ∀ i e, es[i]? = some e → ∀ t : Tm Φ Γ κ,
    trAt (n-(i+1)) Φ Γ c κ e = .ok t → ¬ PlainElement c κ e → Element c depth stack e t

theorem scalarElements {es : List SExpr} {n} {ts : List (Tm Φ Γ κ)}
    (children : Elements Φ Γ c depth stack κ n es)
    (terms : trListAt n Φ Γ c κ es = .ok ts)
    (xs : List Val) (run : evalM elabCfg .empty (fun _ => none) (setLit κ ts).e = .ok (.set xs))
    (quotes : ∀ x ∈ xs, ∃ a : Tm Φ Γ κ, quoteAt κ x = some a) :
    ∃ vs, es.mapM (observe (depth+1) (scanCx {c with consts := stack}) [] none) = .ok vs ∧
      vs.all BodyLimits.Observation.scalar = true ∧
      ∀ t ∈ ts, ∀ x, evalM elabCfg .empty (fun _ => none) t.e = .ok x →
        ∃ v ∈ vs, scalarValue c v = some x := by
  induction es generalizing n ts xs with
  | nil =>
    cases n <;> rw [trListAt] at terms <;> cases terms
    exact ⟨[],rfl,rfl,by simp⟩
  | cons e es ih =>
    cases n with
    | zero => rw [trListAt] at terms; contradiction
    | succ n =>
      rw [trListAt] at terms
      cases first : trAt n Φ Γ c κ e with
      | error => rw [first] at terms; contradiction
      | ok t =>
        rw [first] at terms
        cases tail : trListAt n Φ Γ c κ es with
        | error => rw [tail] at terms; contradiction
        | ok rest =>
          rw [tail] at terms
          cases terms
          obtain ⟨x,ys,ev,more,rfl⟩ := consValue run
          have here : Element c depth stack e t := by
            by_cases simple : PlainElement c κ e
            · exact plainElement simple first
            exact children 0 e rfl t first simple
          obtain ⟨v,seen,value⟩ := here x ev
            (quotes x (mem_canonSet.mpr List.mem_cons_self))
          have later : Elements Φ Γ c depth stack κ n es := by
            intro i a mem b hit
            apply children (i+1) a mem b
            rwa [show n+1-(i+1+1) = n-(i+1) by omega]
          obtain ⟨vs,read,all,cover⟩ := ih later tail _ more
            (fun z mem => quotes z (mem_canonSet.mpr (List.mem_cons_of_mem _ mem)))
          refine ⟨v::vs,by rw [List.mapM_cons,seen,read]; rfl,?_,?_⟩
          · have scalar : BodyLimits.Observation.scalar v = true := by
              cases v <;> first | rfl | contradiction
            simp [scalar,all]
          · intro a mem z val
            rcases List.mem_cons.mp mem with rfl | mem
            · cases EvalRes.ok.inj (ev.symm.trans val)
              exact ⟨v,List.mem_cons_self,value⟩
            obtain ⟨b,hit,eq⟩ := cover a mem z val
            exact ⟨b,List.mem_cons_of_mem _ hit,eq⟩

/-- The evaluator at an initializer has one less step than at a root
operand. The same count proof applies at either observation depth. -/
theorem literalCount {es : List SExpr} {s : Span} {n} {xs : List Val} {ts : List (Tm Φ Γ κ)}
    (slot : (typed (scanCx c) s).any Check.isBv = false)
    (terms : trListAt n Φ Γ c κ es = .ok ts)
    (run : evalM elabCfg .empty (fun _ => none) (setLit κ ts).e = .ok (.set xs))
    (quotes : ∀ x ∈ xs, ∃ a : Tm Φ Γ κ, quoteAt κ x = some a)
    (children : Elements Φ Γ c depth stack κ n es) :
    let result := observe (depth+2) (scanCx {c with consts := stack}) [] none (.mk (.set es) s)
    result = .error .unknown ∨ ∃ m, result = .ok (.count m) ∧ xs.length ≤ m := by
  obtain ⟨vs,seen,scalar,cover⟩ := scalarElements children terms xs run quotes
  obtain ⟨distinct,source⟩ := literalMembers run
  dsimp only
  rw [BodyLimits.observe_mk,BodyLimits.Observation.step]
  simp only [seen,scalar,Bind.bind,Except.bind,↓reduceIte,pure,Except.pure]
  rcases finishCount (s := s) (n := vs.eraseDups.length)
      (a := scanCx {c with consts := stack}) slot with hit | fail
  · refine .inr ⟨_,hit,literalSize (c := c) distinct ?_⟩
    intro x mem
    obtain ⟨t,elem,value⟩ := source x mem
    exact cover t elem x value
  · exact .inl fail

/-- Keep element agreement conditional on the successful closed read.
A strict failure in a sibling can select symbolic fallback instead. -/
def SetChildren (Φ : FnTyEnv) (Γ : TyEnv) (c : Cx) (κ : Ty) (n : Nat) (es : List SExpr) : Prop :=
  ∀ ts xs, trListAt n Φ Γ c κ es = .ok ts →
    evalM elabCfg .empty (fun _ => none) (setLit κ ts).e = .ok (.set xs) →
    xs ≠ [] → (∀ x ∈ xs, ∃ a : Tm Φ Γ κ, quoteAt κ x = some a) →
    Elements Φ Γ c 998 c.consts κ n es

theorem observedLiteral {es : List SExpr} {s : Span} {d b u v n j}
    {ts : List (Tm Φ Γ κ)}
    (input : Operand c Γ d b (.mk (.set es) s) none v u n κ)
    (terms : trListAt j Φ Γ c κ es = .ok ts)
    (elements : SetChildren Φ Γ c κ j es) :
    Observed c (.mk (.set es) s) (setLit κ ts) := by
  intro xs run many quotes strategy ok
  rw [BodyLimits.enumeration_eq] at ok
  rcases literalCount (s := s) (setSlot input) terms run quotes
      (elements ts xs terms run many quotes) with fail | ⟨m,hit,size⟩
  · change observe 1000 (scanCx c) [] none (.mk (.set es) s) = .error .unknown at fail
    rw [fail] at ok; contradiction
  · change observe 1000 (scanCx c) [] none (.mk (.set es) s) = .ok (.count m) at hit
    rw [hit] at ok; cases ok
    exact size

theorem literalTranslation {es : List SExpr} {s : Span} {d b u v n}
    (input : Operand c Γ d b (.mk (.set es) s) none v u n κ)
    (plain : c.wantAtRec c.unit s = none) (layout : c.tyAt s = .ok (.set κ))
    (term : tr n Φ Γ c (.mk (.set es) s) = .ok ⟨.set κ,dom⟩)
    (children : SetChildren Φ Γ c κ (n-1) es) :
    Observed c (.mk (.set es) s) dom := by
  cases n with
  | zero => rw [tr] at term; contradiction
  | succ n =>
    rw [tr,plain,layout] at term
    simp only [Bind.bind,Except.bind] at term
    cases terms : trListAt n Φ Γ c κ es with
    | error => rw [terms] at term; contradiction
    | ok ts =>
      rw [terms] at term
      cases term
      exact observedLiteral input terms children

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
