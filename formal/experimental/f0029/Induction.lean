import ModelLoad
import SurfaceQuote
import Lean.Util.CollectAxioms
import Lean.Elab.Command

/- Three universal obligations over the independent source interpreter.
A representation may strengthen the user's assertion only with proved
initial and inductive facts. No graph traversal or search bound. -/
namespace F0029.Induction
open Machine TypedTLA Pipeline
variable {g : _root_.Surface.Graph} {name : String} (c : Checked g name)

def observed (v : Val) := (c.source.observations v).all isTrue

def assertion (repr : Val → Prop) (v : Val) := repr v ∧ observed c v = true

def startsOK : Bool :=
  decide (c.load = .ready) && c.source.assumptions.all isTrue &&
    !c.source.initial.2 && !c.source.initial.1.isEmpty &&
    c.source.initial.1.all (observed c)

def Initialization (repr : Val → Prop) :=
  startsOK c = true ∧ ∀ v, c.source.starts v → repr v

def Preservation (repr : Val → Prop) :=
  ∀ v, assertion c repr v → ∀ w, c.source.follows v w → assertion c repr w

def Safety (repr : Val → Prop) :=
  ∀ v, assertion c repr v →
    (c.source.successors v).2 = false ∧
    (∀ r ∈ c.source.observations v, r = .ok (.bool true)) ∧
    (c.source.frame.header.deadlock = true → (c.source.successors v).1 ≠ [])

theorem observations {v : Val} (h : observed c v = true) :
    ∀ r ∈ c.source.observations v, r = .ok (.bool true) := by
  simpa [observed,List.all_eq_true,isTrue_iff] using h

structure Result : Prop where
  selected : g.models.contains name = true
  checked : produce g name = some c
  typed : c.model.Typed c.source.plan.state.core
  loaded : c.load = .ready ∧ c.source.load = .ready
  core : Safe c.model
  source : c.source.safe

theorem conclude {repr : Val → Prop} (selected : g.models.contains name = true)
    (base : Initialization c repr) (step : Preservation c repr)
    (safe : Safety c repr) : Result c := by
  have ok := base.1
  simp only [startsOK,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    Bool.not_eq_true',List.isEmpty_eq_false_iff,isTrue_iff] at ok
  obtain ⟨⟨⟨⟨load,assumptions⟩,init⟩,populated⟩,first⟩ := ok
  have holds : c.source.safe := by
    refine ⟨assumptions,init,List.exists_mem_of_ne_nil _ populated,?_⟩
    intro v reach
    apply safe
    induction reach with
    | init hi => exact ⟨base.2 _ hi,first _ hi⟩
    | step _ move prev =>
      rcases move with h | rfl
      · exact step _ prev _ h
      · exact prev
  exact ⟨selected,produce_complete c,c.typed,⟨load,c.load_eq.symm.trans load⟩,
    c.safe_iff.mpr holds,holds⟩

/-- Test one substitution in the preservation VC. No induction failure
is inferred from lack of a proof. Both ends must evaluate without faults. -/
def breaksAt (i : Nat) (v w : Val) : Bool :=
  observed c v && !(c.source.successors v).2 &&
  decide (w ∈ (c.source.successors v).1) &&
  (c.source.observations w).all (fun | .ok (.bool _) => true | _ => false) &&
  ((c.source.observations w).take (c.source.index i)).all isTrue

def failsAt (i : Nat) (v w : Val) : Bool :=
  breaksAt c i v w &&
  decide ((c.source.observations w)[c.source.index i]? = some (.ok (.bool false)))

theorem counterexample {i : Nat} {v w : Val} (h : failsAt c i v w = true) :
    observed c v = true ∧ c.source.follows v w ∧ observed c w ≠ true ∧
    ∀ repr : Val → Prop, repr v → ¬ Preservation c repr := by
  simp only [failsAt,breaksAt,Bool.and_eq_true,decide_eq_true_eq] at h
  have pre := h.1.1.1.1.1
  have step : c.source.follows v w := h.1.1.1.2
  have bad : observed c w ≠ true := by
    intro good
    have eq := observations c good _ (List.mem_of_getElem? h.2)
    contradiction
  exact ⟨pre,step,bad,fun _ r hpres => bad (hpres v ⟨r,pre⟩ w step).2⟩

open Lean in
def input : IO (_root_.Surface.Graph × String) := do
  let raw ← IO.ofExcept (Json.parse (← IO.FS.readFile "surface.json"))
  let g ← IO.ofExcept (_root_.Surface.decodeGraph raw)
  return (g,← IO.FS.readFile "selection")

open Lean Elab Command in
def audit (decl : Name) : CommandElabM Unit := do
  let axioms ← collectAxioms decl
  unless axioms.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) do
    throwError "unchecked proof or unapproved axiom for {decl}"

#print axioms conclude
#print axioms counterexample
end F0029.Induction
