import ModelConstraintInput
import ModelMeaning
import Pipeline.Constrained

namespace F0029.Machine
open TypedTLA Pipeline
variable {g : Surface.Graph} {name : String}

/-- The input header has a final constraints list. Resolve every occurrence
against the same declaration environment as the other requests. -/
structure FilteredSource (g : Surface.Graph) (name : String) where
  input : Frame.Filtered
  origin : Frame.selectFiltered g name = some input
  base : Source input.base name
  filters : List Term
  positions : base.plan.requests input.filters.refs = some filters

def readFiltered (g : Surface.Graph) (name : String) : Option (FilteredSource g name) :=
  match h : Frame.selectFiltered g name with
  | none => none
  | some input => do
    let base ← readSource input.base name
    match p : base.plan.requests input.filters.refs with
    | none => none
    | some fs => some ⟨input,h,base,fs,p⟩

theorem read_filtered_complete (s : FilteredSource g name) : readFiltered g name = some s := by
  rcases s with ⟨i,h,b,fs,p⟩
  unfold readFiltered
  split <;> rename_i e
  · rw [h] at e; contradiction
  cases Option.some.inj (e.symm.trans h)
  rw [read_complete b]
  change (match h : b.plan.requests i.filters.refs with
          | none => none
          | some xs => some (FilteredSource.mk i _ b xs h)) = _
  split <;> rename_i a
  · rw [p] at a; contradiction
  cases Option.some.inj (a.symm.trans p)
  rfl

def ordered : List EvalRes → Option Bool
  | [] => some true
  | .ok (.bool true) :: rs => ordered rs
  | .ok (.bool false) :: _ => some false
  | _ => none

namespace FilteredSource
variable (s : FilteredSource g name)

def test (v : Val) :=
  ordered (s.filters.map fun e => e.eval s.base.size (Source.bind v))

def starts (v : Val) := s.base.starts v ∧ s.test v = some true
def follows (v w : Val) := s.base.follows v w ∧ s.test w = some true
def holds (v : Val) := ∀ r ∈ s.base.observations v, r = .ok (.bool true)
def valid (v : Val) := s.test v ≠ none ∧ (s.test v = some false → s.holds v)

/-- Only admitted states are expanded. Excluded states must satisfy all
invariants and a raw successor counts for deadlock even if excluded. -/
def safe : Prop :=
  ((∀ r ∈ s.base.assumptions, r = .ok (.bool true)) ∧
    s.base.initial.2 = false ∧ ∃ v, s.base.starts v) ∧
  (∃ v, s.starts v) ∧ (∀ v, s.base.starts v → s.valid v) ∧
  ∀ v, Reachable s.starts s.follows v →
    (s.base.successors v).2 = false ∧ s.holds v ∧
    (s.base.frame.header.deadlock = true → (s.base.successors v).1 ≠ []) ∧
    ∀ w, s.base.follows v w → s.valid w

end FilteredSource

structure Constrained (g : Surface.Graph) (name : String) where
  source : FilteredSource g name
  baseProof : Derivation source.base
  predicates : Evidence (Predicate source.base.plan.state) source.filters

def produceConstrained (g : Surface.Graph) (name : String) : Option (Constrained g name) := do
  let s ← readFiltered g name
  return ⟨s,← derive s.base,← gather (checkPred s.base.plan.state) s.filters⟩

theorem constrained_complete (c : Constrained g name) : produceConstrained g name = some c := by
  have h : ∀ e (v : Predicate c.source.base.plan.state e),
      checkPred c.source.base.plan.state e = some v := by
    intro e v
    simp [checkPred,v.complete,expect]
  simp [produceConstrained,read_filtered_complete c.source,derive_complete c.baseProof,
    Evidence.complete h c.predicates]

theorem ordered_eq (m : Model) (ρ : ValEnv) (es : List Expr) :
    m.allOf ρ es = ordered (es.map (m.ev ρ)) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [Model.allOf,List.map_cons,ih]
    cases m.ev ρ e with
    | err => rfl
    | ok v => cases v <;> try rfl
              rename_i b; cases b <;> rfl

namespace Constrained
variable (c : Constrained g name)

def base : Checked c.source.input.base name := ⟨c.source.base,c.baseProof⟩
def model : Model := { c.base.model with
  constraints := emitPreds c.source.base.size c.predicates }

theorem typed : c.model.Typed c.source.base.plan.state.core := by
  obtain ⟨i,n,iv,fa,_,st,sp,te,a⟩ := c.base.typed
  exact ⟨i,n,iv,fa,emit_typed c.predicates,st,sp,te,a⟩

theorem filters (v : Val) : c.model.constraints.map (c.model.ev (Model.env v)) =
    c.source.filters.map (fun e => e.eval c.source.base.size (Source.bind v)) :=
  emit_preserves c.predicates

theorem request (i : Nat) (v : Val) :
    (c.model.constraints[i]?).isSome = (c.source.input.filters.refs[i]?).isSome ∧
    (c.model.constraints[i]?).map (c.model.ev (Model.env v)) =
      ((c.source.input.filters.refs[i]?).bind c.source.base.plan.lookup).map
        (fun e => e.eval c.source.base.size (Source.bind v)) := by
  obtain ⟨origin,present⟩ := Program.position c.source.positions i
  have eq := congrArg (fun xs => xs[i]?) (c.filters v)
  simp only [List.getElem?_map] at eq
  exact ⟨by simpa [present] using congrArg Option.isSome eq, by rw [eq,origin]⟩

theorem admitted (v : Val) : c.model.stateIn v = c.source.test v := by
  rw [Model.stateIn,ordered_eq,c.filters]
  rfl

theorem edge (v w : Val) : c.model.inModel v w = c.source.test w := by
  rw [Model.inModel,c.admitted]
  cases c.source.test w with
  | none => rfl
  | some b => cases b <;> rfl

theorem starts : c.model.InitC = c.source.starts := by
  funext v
  exact propext (and_congr (congrFun c.base.starts v |>.to_iff) (by rw [c.admitted]))

theorem follows : c.model.NextC = c.source.follows := by
  funext v w
  exact propext (and_congr ((congrFun (congrFun c.base.follows v) w).to_iff)
    (by rw [c.edge]))

theorem safe_iff : SafeC c.model ↔ c.source.safe := by
  have global : c.model.Global ↔
      ((∀ r ∈ c.source.base.assumptions, r = .ok (.bool true)) ∧
       c.source.base.initial.2 = false ∧ ∃ v, c.source.base.starts v) := by
    change c.base.model.Global ↔ (∀ r ∈ c.base.source.assumptions, _) ∧
      c.base.source.initial.2 = false ∧ ∃ v, c.base.source.starts v
    simp [Model.Global,← c.base.assumptions,c.base.initial,c.base.starts]
  have raw : c.model.Init = c.source.base.starts := c.base.starts
  have next : c.model.Next = c.source.base.follows := c.base.follows
  have ok (v) : c.model.Holds v ↔ c.source.holds v := c.base.holds v
  have steps (v) : c.model.evA (Model.env v) c.model.next = c.source.base.successors v :=
    c.base.successors v
  have terminal : c.model.terminal = none := rfl
  have policy : c.model.deadlock = c.source.base.frame.header.deadlock := rfl
  have empty (v w) : c.model.StepHolds v w := by
    simp [Model.StepHolds,model,Checked.model]
  simp [SafeC,Model.GlobalC,Model.LocalC,Model.InitOk,Model.StepOk,Model.Quiet,
    FilteredSource.safe,FilteredSource.valid,global,c.starts,c.follows,raw,next,
    ok,steps,terminal,policy,empty,c.admitted,c.edge,and_assoc]

#print axioms constrained_complete
#print axioms typed
#print axioms safe_iff
end Constrained
end F0029.Machine
