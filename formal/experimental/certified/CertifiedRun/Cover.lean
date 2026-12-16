import Certificate273.Bridge
import SpockIR.ValueJson

/-! Check the actual IR cover. Closure checks admission, but cannot account for
raw evaluator errors, deadlock or invariants on excluded candidates. -/
namespace CertifiedRun

open Pipeline Pipeline.Lowering SpockIR

structure CoverOK (c : Ctx) (states : List Val) : Prop where
  closed : Certificate273.closure c states = true
  assumes : ∀ f ∈ c.prog.model.assumptions, IR.closedPred c f = .ok true
  init : ∃ l, c.initStates = .ok l ∧ (∃ x ∈ l, c.stateIn x = .ok true) ∧
    ∀ x ∈ l, (∃ b, c.stateIn x = .ok b) ∧ (c.stateIn x = .ok false → IRHolds c x)
  rows : ∀ x ∈ states, ∃ l, c.successors x = .ok l ∧ IRLocal c x l

mutual
def rangeD (c : Ctx) (t : TyId) (v : Val) : Decidable (InTy c t v) := by
  cases v <;> simp only [InTy] <;> (repeat' split)
  all_goals first
    | contradiction
    | exact fieldsD _ _ _
    | exact valuesD _ _ _
    | exact entriesD _ _ _ _
    | exact @instDecidableAnd _ _ (by infer_instance) (valuesD _ _ _)
    | infer_instance
def fieldsD (c : Ctx) (ts : List TyId) (vs : List Val) : Decidable (InTyL c ts vs) := by
  cases vs <;> cases ts <;> simp only [InTyL]
  all_goals first | contradiction | exact @instDecidableAnd _ _ (rangeD _ _ _) (fieldsD _ _ _) | infer_instance
def valuesD (c : Ctx) (t : TyId) (vs : List Val) : Decidable (InTyE c t vs) := by
  cases vs <;> simp only [InTyE]
  all_goals first | contradiction | exact @instDecidableAnd _ _ (rangeD _ _ _) (valuesD _ _ _) | infer_instance
def entriesD (c : Ctx) (k w : TyId) (ps : List (Val × Val)) : Decidable (InTyM c k w ps) := by
  match ps with
  | [] => simp only [InTyM]; infer_instance
  | (_,_) :: _ =>
    simp only [InTyM]
    exact @instDecidableAnd _ _ (@instDecidableAnd _ _ (rangeD _ _ _) (rangeD _ _ _))
      (entriesD _ _ _ _)
end

variable {c : Ctx} {x y : Val} {xs : List Val}

def good (c : Ctx) (x : Val) : Bool :=
  vtB c.prog (stateTy c.prog) x &&
  @decide _ (rangeD c (stateTy c.prog) x) &&
  c.prog.model.invariants.all fun f => holds (c.predicate f x)

theorem good_sound (h : good c x = true) : IRHolds c x := by
  simp only [good, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, holds_iff] at h
  exact ⟨h.1.2, h.2⟩

def candidate (c : Ctx) (x : Val) (r : M Bool) : Bool :=
  match r with
  | .ok true => true
  | .ok false => good c x
  | .error _ => false

theorem candidate_sound {r : M Bool} (h : candidate c x r = true) :
    (∃ b, r = .ok b) ∧ (r = .ok false → IRHolds c x) := by
  cases r with
  | error => cases h
  | ok b =>
    refine ⟨⟨b,rfl⟩,fun e => ?_⟩
    cases e
    exact good_sound h

def row (c : Ctx) (x : Val) : Bool :=
  good c x && (c.successors x).toOption.any fun ys =>
    (!c.prog.model.deadlock || !ys.isEmpty ||
      c.prog.model.terminal.any (fun f => holds (c.predicate f x))) &&
    ys.all fun y => candidate c y (c.inModel x y) &&
      (decide (y = x) || c.prog.ownStepProps.all fun f => holds (c.stepPredicate f x y))

theorem row_sound (h : row c x = true) :
    ∃ ys, c.successors x = .ok ys ∧ IRLocal c x ys := by
  unfold row at h
  cases he : c.successors x with
  | error => rw [he] at h; simp [Except.toOption] at h
  | ok ys =>
    rw [he] at h
    simp only [Except.toOption, Option.any_some, Bool.and_eq_true, Bool.or_eq_true,
      Bool.not_eq_true', List.all_eq_true, holds_iff, decide_eq_true_eq] at h
    refine ⟨ys,rfl,good_sound h.1,?_,?_⟩
    · intro dead empty
      have quiet := h.2.1
      simpa [dead, empty, Option.any_eq_true, holds_iff] using quiet
    · intro y hy
      obtain ⟨a,b⟩ := h.2.2 y hy
      exact ⟨(candidate_sound a).1,(candidate_sound a).2,fun ne => b.resolve_left ne⟩

def initial (c : Ctx) : Bool :=
  (c.initStates.toOption.any fun ys => ys.any c.stateOk &&
    ys.all fun x => candidate c x (c.stateIn x))

theorem initial_sound (h : initial c = true) :
    ∃ l, c.initStates = .ok l ∧ (∃ x ∈ l, c.stateIn x = .ok true) ∧
    ∀ x ∈ l, (∃ b, c.stateIn x = .ok b) ∧ (c.stateIn x = .ok false → IRHolds c x) := by
  unfold initial at h
  cases he : c.initStates with
  | error => rw [he] at h; cases h
  | ok ys =>
    rw [he] at h
    simp only [Except.toOption, Option.any_some, Bool.and_eq_true, List.any_eq_true,
      List.all_eq_true, Ctx.stateOk, holds_iff] at h
    exact ⟨ys,rfl,h.1,fun z hz => candidate_sound (h.2 z hz)⟩

/-- Only diagnose after a failed check. Keep the success path to one row scan. -/
def badRow (c : Ctx) (xs : List Val) : String := Id.run do
  for x in xs do
    if !row c x then
      let state := (encodeVal x).compress
      for f in c.prog.model.invariants do
        if let some fn := c.prog.fns[f]? then
          if let .ok false := c.predicate f x then return s!"cover row {state} violates {fn.name}"
      if !good c x then return s!"invalid state or undefined invariant at {state}"
      return s!"invalid cover expansion at {state}"
  return "invalid cover"

def cover (c : Ctx) (xs : List Val) : Except String Unit :=
  if !(c.prog.model.assumptions.all fun f => holds (IR.closedPred c f)) then
    .error "false or undefined assumption"
  else if !initial c then .error "invalid initialization"
  else if !Certificate273.closure c xs then .error "cover not closed"
  else if !(xs.all (row c)) then .error (badRow c xs)
  else .ok ()

theorem cover_ok (h : cover c xs = .ok ()) : CoverOK c xs := by
  unfold cover at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  simp only [Bool.not_eq_true', Bool.not_eq_false, List.all_eq_true, holds_iff] at *
  exact ⟨by assumption,by assumption,initial_sound (by assumption),
    fun z hz => row_sound (by exact (by assumption : ∀ x ∈ xs, row c x = true) z hz)⟩

theorem safe (h : CoverOK c xs) : (∀ x, IRReach c x → x ∈ xs) ∧ IRSafe c :=
  Certificate273.cover_sound h.closed h.assumes h.init h.rows

end CertifiedRun
