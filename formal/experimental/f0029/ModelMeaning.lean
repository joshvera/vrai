import ModelCheck

namespace F0029.Machine
open TypedTLA Pipeline
variable {g : Surface.Graph} {name : String}

namespace Source

def size (s : Source g name) := s.frame.header.labels.length
def bind (v : Val) := ValEnv.extend (fun _ => none) "self" v

def initial (s : Source g name) := s.entry.run s.size (fun _ => none)
def successors (s : Source g name) (v : Val) := s.plan.next.run s.size (bind v)
def observations (s : Source g name) (v : Val) :=
  s.checks.map fun e => e.eval s.size (bind v)

def assumptions (s : Source g name) := s.assumes.map fun e => e.eval s.size (fun _ => none)

def starts (s : Source g name) (v : Val) := v ∈ s.initial.1
def follows (s : Source g name) (v w : Val) := w ∈ (s.successors v).1

def safe (s : Source g name) : Prop :=
  (∀ r ∈ s.assumptions, r = .ok (.bool true)) ∧
  s.initial.2 = false ∧ (∃ v, s.starts v) ∧
  ∀ v, Reachable s.starts s.follows v →
    (s.successors v).2 = false ∧
    (∀ r ∈ s.observations v, r = .ok (.bool true)) ∧
    (s.frame.header.deadlock = true → (s.successors v).1 ≠ [])

def trace (s : Source g name) : List Val → Prop
  | [] => False
  | [v] => s.starts v
  | w :: v :: vs => s.trace (v :: vs) ∧ s.follows v w

end Source

def emitPreds (n : Nat) : Evidence (Predicate t) es → List Expr
  | .nil => []
  | .cons v vs => v.emit n :: emitPreds n vs

theorem emit_typed (vs : Evidence (Predicate t) es) :
    ∀ φ ∈ emitPreds n vs, HasTypeM .empty (Model.selfTy t.core) φ .bool := by
  induction vs with
  | nil => simp [emitPreds]
  | cons v _ ih =>
    intro φ h
    rcases List.mem_cons.mp h with rfl | mem
    · have ht := v.typed (n := n)
      rw [Context.core_receiver] at ht
      exact ht
    · exact ih φ mem

theorem emit_preserves (vs : Evidence (Predicate t) es) :
    (emitPreds n vs).map (evalM machineCfg .empty ρ) = es.map (fun e => e.eval n ρ) := by
  induction vs <;> simp_all [emitPreds, Value.preserves]

def emitClosed (n : Nat) : Evidence Closed es → List Expr
  | .nil => []
  | .cons v vs => v.emit n :: emitClosed n vs

theorem closed_typed (vs : Evidence Closed es) :
    ∀ φ ∈ emitClosed n vs, HasTypeM .empty (fun _ => none) φ .bool := by
  induction vs with
  | nil => simp [emitClosed]
  | cons v _ ih =>
    intro φ h
    rcases List.mem_cons.mp h with rfl | mem
    · exact v.typed
    · exact ih φ mem

theorem closed_preserves (vs : Evidence Closed es) :
    (emitClosed n vs).map (evalM machineCfg .empty ρ) = es.map (fun e => e.eval n ρ) := by
  induction vs <;> simp_all [emitClosed, Value.preserves]

namespace Checked
variable (c : Checked g name)

def model : Model where
  cfg := machineCfg
  init := c.proof.init.emit c.source.size
  next := c.proof.next.emit c.source.size
  invs := emitPreds c.source.size c.proof.invs
  assumes := emitClosed c.source.size c.proof.assumptions
  deadlock := c.source.frame.header.deadlock

theorem typed : c.model.Typed c.source.plan.state.core := by
  have nextTy := c.proof.next.typed (n := c.source.size)
  rw [Context.core_receiver] at nextTy
  refine ⟨c.proof.init.typed,nextTy,emit_typed c.proof.invs,?_,?_,?_,?_,?_,closed_typed c.proof.assumptions⟩ <;>
    simp [model]

theorem initial : c.model.evA (fun _ => none) c.model.init = c.source.initial :=
  c.proof.init.preserves

theorem successors (v : Val) :
    c.model.evA (Model.env v) c.model.next = c.source.successors v := c.proof.next.preserves

theorem observations (v : Val) :
    c.model.invs.map (c.model.ev (Model.env v)) = c.source.observations v :=
  emit_preserves c.proof.invs

theorem assumptions :
    c.model.assumes.map (c.model.ev (fun _ => none)) = c.source.assumptions :=
  closed_preserves c.proof.assumptions

theorem assumptionAt (i : Nat) :
    (c.model.assumes[i]?).isSome = (c.source.frame.header.assumptions.refs[i]?).isSome ∧
    (c.model.assumes[i]?).map (c.model.ev (fun _ => none)) =
      ((c.source.frame.header.assumptions.refs[i]?).bind c.source.plan.lookupClosed).map
        (fun e => e.eval c.source.size (fun _ => none)) := by
  obtain ⟨origin,present⟩ := Program.closedPosition c.source.closedOrigins i
  have eq := congrArg (fun xs => xs[i]?) c.assumptions
  simp only [Source.assumptions, List.getElem?_map] at eq
  exact ⟨by simpa [present] using congrArg Option.isSome eq, by rw [eq,origin]⟩

theorem generated (h : c.source.plan.generated = some e) (v : Val) :
    (c.model.invs[0]?).map (c.model.ev (Model.env v)) =
      some (e.eval c.source.size (Source.bind v)) := by
  have eq := congrArg (fun xs => xs[0]?) (c.observations v)
  simpa [Source.observations,Source.checks,h] using eq

/-- After any generated predicate, a core index is occupied iff there was a raw request.
Its evaluation is the observation of precisely the referenced declaration. -/
theorem request (i : Nat) (v : Val) :
    (c.model.invs[c.source.index i]?).isSome = (c.source.frame.header.invs[i]?).isSome ∧
    (c.model.invs[c.source.index i]?).map (c.model.ev (Model.env v)) =
      ((c.source.frame.header.invs[i]?).bind c.source.plan.lookup).map
        (fun e => e.eval c.source.size (Source.bind v)) := by
  obtain ⟨origin,present⟩ := Program.position c.source.origins i
  have eq := congrArg (fun xs => xs[c.source.index i]?) (c.observations v)
  simp only [Source.observations, List.getElem?_map, Source.position] at eq
  exact ⟨by simpa [present] using congrArg Option.isSome eq, by rw [eq,origin]⟩

theorem starts : c.model.Init = c.source.starts := by
  funext v
  simp only [Model.Init, c.initial, Source.starts]

theorem follows : c.model.Next = c.source.follows := by
  funext v w
  simp only [Model.Next, c.successors, Source.follows]

theorem holds (v : Val) :
    c.model.Holds v ↔ ∀ r ∈ c.source.observations v, r = .ok (.bool true) := by
  simp [← c.observations v, Model.Holds]

theorem safe_iff : Safe c.model ↔ c.source.safe := by
  have policy : c.model.deadlock = c.source.frame.header.deadlock := rfl
  simp [Safe,Model.Global,Model.Local,Model.NotDead,Source.safe,← c.assumptions,policy,
    c.initial,c.successors,c.starts,c.follows,c.holds,and_assoc]

end Checked
end F0029.Machine
