import Pipeline.Surface.Tr.Preservation.ModelSettings
import Std.Do
import Std.Tactic.Do

/-! Experimental F0019 / #249. Assemble the translated components at
the winning settings. Require successful fairness translation explicitly,
since fairOf alone would also produce [] on failure. -/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Extension
open _root_.Surface TypedTLA Std.Do
open _root_.Surface.Check (St)

def refs (q : Settings) (k : String) : List SExpr := ((q k).map listOf).getD []

abbrev Initial (S : Ty) := Ta .empty (fun _ => none) S
abbrev Step (S : Ty) := Ta .empty (Pipeline.Model.selfTy S) S
abbrev Pred (S : Ty) := Tm .empty (Pipeline.Model.selfTy S) .bool
abbrev Edge (S : Ty) := Tm .empty (Pipeline.Model.stepTy S) .bool

structure Checks (S : Ty) where
  assumes : List (Tm .empty (fun _ => none) .bool)
  typeOk : Option (Pred S)
  invs : List (Pred S)
  fair : List (TFair .empty (Pipeline.Model.selfTy S) S)
  constraints : List (Pred S)
  stepConstraints : List (Edge S)
  stepProps : List (Edge S)
  terminal : Option (Pred S)
  deadlock : Bool

def Checks.model {S} (x : Checks S) (a : Initial S) (b : Step S) : Pipeline.Model :=
  { assumes := x.assumes.map (·.e), init := a.a, next := b.a, deadlock := x.deadlock
    invs := (x.typeOk.toList ++ x.invs).map (·.e)
    fairness := x.fair.map fun f => ⟨f.strong, f.act.a⟩, cfg := elabCfg
    constraints := x.constraints.map (·.e), stepConstraints := x.stepConstraints.map (·.e)
    stepProps := x.stepProps.map (·.e), terminal := x.terminal.map (·.e) }

structure Built (st : St) (q : Settings) (u main : Nat) (c : Check.Ty) {S} (x : Checks S) : Prop where
  assumes : (refs q "assumptions").mapM (assumption st) = .ok x.assumes
  typeOk : typeOkOf st c S main = .ok x.typeOk
  invs : (refs q "invariants").mapM (statePred st S) = .ok x.invs
  fair : match q "fairness" with
    | none => x.fair = []
    | some e => trFair S 1000 _ { st, unit := u, fn := "fair", self := some "self" } e = .ok x.fair
  constraints : (refs q "constraints").mapM (statePred st S) = .ok x.constraints
  stepConstraints : (refs q "step_constraints").mapM (stepPred st S) = .ok x.stepConstraints
  stepProps : (refs q "step_properties").mapM (stepPred st S) = .ok x.stepProps
  terminal : (q "terminal").mapM (statePred st S) = .ok x.terminal
  deadlock : match q "deadlock" with
    | none => x.deadlock = true
    | some (.mk (.bool b) _) => x.deadlock = b
    | _ => False

variable {st : St} {q : Settings} {u main : Nat} {c : Check.Ty} {S : Ty}
  {x : Checks S} {i n : ResolvedFn} {a : Initial S} {b : Step S}

theorem Built.fairness (built : Built st q u main c x) (r : Readings st q u) :
    fairOf st S u = x.fair := by
  have h := built.fair
  rw [fairOf,r.setting]
  cases eq : q "fairness" <;> rw [eq] at h
  · exact h.symm
  · simp only [h,Except.toOption,Option.getD]

theorem Built.flag (built : Built st q u main c x) (r : Readings st q u) :
    deadlockOf st = .ok x.deadlock := by
  have h := built.deadlock
  rw [deadlockOf,r.setting]
  split <;> simp_all only
  · rfl
  · rfl
  · split at h <;> simp_all

private theorem bindOk {α β} (x : α) (f : α → E β) :
    (Except.ok x >>= f) = f x := rfl

private theorem spec {α : Type} {p : E α} {y : α} (hit : p = .ok y)
    (Q : PostCond α (.except String .pure)) : Triple p (Q.1 y) Q := by
  rw [hit]
  exact fun h => h

private theorem success {p : E TModel} {P : TModel → Prop}
    (wp : ⦃⌜True⌝⦄ p ⦃⇓ t => ⌜P t⌝⦄) : ∃ t, p = .ok t ∧ P t := by
  cases p with
  | ok t => exact ⟨t,rfl,wp trivial⟩
  | error _ => exact False.elim (wp trivial)

theorem assemble (r : Readings st q u) (no : st.effects = [])
    (init : Points st q u "init" i) (next : Points st q u "next" n)
    (state : stateOf st = .ok (c,S)) (built : Built st q u i.2.1 c x)
    (first : stepActOf st S i (fun _ => none) false = .ok a)
    (later : stepActOf st S n (Pipeline.Model.selfTy S) true = .ok b) :
    ∃ t, trModel st = .ok t ∧ t.S = S ∧ t.M = x.model a b := by
  obtain ⟨active,owner,actions⟩ := r.actions no init next
  apply success
  simp only [trModel,active,Bool.false_eq_true,↓reduceIte,state,actions,r.setting,bindOk,
    built.fairness r,built.flag r]
  have start := spec first
  have step := spec later
  have asm := spec built.assumes
  have ty := spec built.typeOk
  have inv := spec built.invs
  have con := spec built.constraints
  have sc := spec built.stepConstraints
  have prop := spec built.stepProps
  have term := spec built.terminal
  unfold refs at asm inv con sc prop
  mvcgen [asm,start,step,ty,inv,con,sc,prop,term] <;> exact ⟨rfl,rfl⟩

end Pipeline.Surface.Tr.Fragment.Preservation.Extension
