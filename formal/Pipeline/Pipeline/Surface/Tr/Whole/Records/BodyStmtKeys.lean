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
