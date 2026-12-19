import Pipeline.Ledger.SymmetryProof
import Pipeline.Refine

/-! Experimental F0023. A fairness-free refinement adds two predicates to the
inventory (spock_types/src/lower/refine.rs, refinement, refined_init and
refined_steps). Compare their actual answers on mapped states and edges,
including stuttering. Require total images and error-free abstract actions.
This checks preservation of the predicates, without assuming they hold. -/
namespace Pipeline.Ledger.Symmetry
open TypedTLA

structure Refinement where
  spec : Model
  map : Expr

def Refinement.initial (r : Refinement) (M : Model) (s : Val) : Option Bool := do
  let x ← mapOf M r.map s
  let i := r.spec.evA (fun _ => none) r.spec.init
  if i.2 then none else some (memB x i.1)

def Refinement.step (r : Refinement) (M : Model) (s v : Val) : Option Bool := do
  let x ← mapOf M r.map s
  let y ← mapOf M r.map v
  let n := r.spec.evA (Model.env x) r.spec.next
  if n.2 then none else some (eqBy Val.cmp x y || memB y n.1)

def agreeAnswers (x y : Option Bool) := x.isSome && x == y

def refineAt (r : Refinement) (M : Model) (g : Swap) (s : Val) : Bool :=
  let u := exchange g s
  agreeAnswers (r.initial M s) (r.initial M u) &&
  -- Check next at every image, even of a dead end.
  (r.step M s s).isSome &&
  (M.evA (Model.env s) M.next).1.all fun v =>
    agreeAnswers (r.step M s v) (r.step M u (exchange g v))

def refineCheck (r : Refinement) (M : Model) (t : VTree) (gs : List Swap) : Bool :=
  M.plain && r.spec.plain && r.spec.fairness.isEmpty &&
    gs.all fun g => t.all (refineAt r M g)

theorem equalAnswers {x y : Option Bool} (h : agreeAnswers x y = true) :
    ∃ b, x = some b ∧ y = some b := by
  simp only [agreeAnswers, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp h.1
  exact ⟨b,hb,h.2.symm.trans hb⟩

theorem refinementPredicates {M t gs r} (h : refineCheck r M t gs = true)
    (g : Gen gs) (s : Val) (hs : s ∈ t.toList) :
    (∃ b, r.initial M s = some b ∧ r.initial M (exchange g.val s) = some b) ∧
    ∀ v, M.Next s v → ∃ b, r.step M s v = some b ∧
      r.step M (exchange g.val s) (exchange g.val v) = some b := by
  simp only [refineCheck, Bool.and_eq_true, List.all_eq_true] at h
  have ht := VTree.all_sound (h.2 g.val g.property) s hs
  simp only [refineAt, Bool.and_eq_true, List.all_eq_true] at ht
  exact ⟨equalAnswers ht.1.1, fun v hv => equalAnswers (ht.2 v hv)⟩

end Pipeline.Ledger.Symmetry
