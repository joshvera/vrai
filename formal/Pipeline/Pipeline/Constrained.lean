import Pipeline.Verify
import Pipeline.Replay

/-!
# Constraints, step properties and a terminal predicate: the verdict `SafeC`

A spock model may bound its search with state constraints (`constraints`, predicates of a
state) and step constraints (`step_constraints`, predicates of a step), check predicates of
every step (`step_properties`), and say which states may have no successor (`terminal`).
`Model` carries the four; this file gives them their meaning, the one
`SpockIR/Constraint.lean` gives the IR's lists and spock's engine implements
(`spock_engine/src/search.rs`, `Look::look`; RFD0001):

* **A state constraint guards the successor.** A successor that fails one is not a state of
  the model: it is not stored and never expanded. It is still checked: every invariant must
  hold of it.
* **A step constraint drops the step.** It is evaluated only where the successor holds the
  state constraints (`Ctx.inModel`), and a step that fails it leads nowhere. The successor is
  checked for the invariants all the same.
* **`init` is filtered by the state constraints only**; an excluded initial state is checked
  for the invariants.
* **A step property** must hold of every step of a state of the model that changes the
  state, also of a step the constraints exclude.
* **Deadlock**: a state of the model with no successor at all (before the constraints) is a
  failure unless the terminal predicate is `true` there. A state whose successors are all
  excluded is not a deadlock.
* **An error** in a constraint, a step property or the terminal predicate, where it is
  evaluated, is a failure. Constraints are evaluated in order and stop at the first `false`
  (`SpockIR.holdAll`).

`SafeC M` states this in Typed TLA's semantics alone. On a `Model.plain` model it is `Safe M`
(`safeC_iff_safe`). `checkTreeC` is the closure check and `checkTreeC_sound` its soundness;
`verifyCK` and `verifyCN` search and check in one closed term, as `verifyK` and `verifyN`.
`refuteCB` finds a run of the model to a state where a check fails, and `refuteCB_sound`
gives `¬ SafeC`.

One deviation, on the strict side: the engine does not evaluate the step constraints of a
step that leaves the state unchanged (unless it records the graph); `SafeC` requires that
they do not err there either.
-/

namespace Pipeline

open TypedTLA

namespace Model

/-- A step, `self` and `next`. -/
def env2 (s s' : Val) : ValEnv := ValEnv.extend (env s) "next" s'

/-- Whether every predicate of `φs` holds, in order: the first `false` ends the evaluation,
and so does the first error (`none`). `SpockIR.holdAll`. -/
def allOf (M : Model) (ρ : ValEnv) : List Expr → Option Bool
  | [] => some true
  | φ :: φs => match M.ev ρ φ with
    | .ok (.bool true) => allOf M ρ φs
    | .ok (.bool false) => some false
    | _ => none

/-- The state constraints on `s` (`Ctx.stateIn`). -/
def stateIn (M : Model) (s : Val) : Option Bool := M.allOf (env s) M.constraints

/-- The step constraints on the step from `s` to `s'` (`Ctx.stepIn`). -/
def stepIn (M : Model) (s s' : Val) : Option Bool := M.allOf (env2 s s') M.stepConstraints

/-- **Whether the step from `s` to `s'` is in the model** (`Ctx.inModel`): the successor holds
the state constraints and then the step holds the step constraints. `none` is an error. -/
def inModel (M : Model) (s s' : Val) : Option Bool :=
  match M.stateIn s' with
  | some true => M.stepIn s s'
  | r => r

/-- An initial state of the model: one `init` gives that holds the state constraints. -/
def InitC (M : Model) (s : Val) : Prop := M.Init s ∧ M.stateIn s = some true

/-- A step of the model: one `next` gives that the constraints let in. -/
def NextC (M : Model) (s s' : Val) : Prop := M.Next s s' ∧ M.inModel s s' = some true

/-- Every step property is `true` of the step from `s` to `s'`. -/
def StepHolds (M : Model) (s s' : Val) : Prop :=
  ∀ φ ∈ M.stepProps, M.ev (env2 s s') φ = .ok (.bool true)

/-- What is checked of a state `init` gives: its constraints do not err, and if they exclude
it, it holds the invariants. -/
def InitOk (M : Model) (s : Val) : Prop :=
  M.stateIn s ≠ none ∧ (M.stateIn s = some false → M.Holds s)

/-- What is checked of a step `next` gives from a state of the model: the constraints do not
err; a successor they exclude holds the invariants; a step that changes the state holds the
step properties. -/
def StepOk (M : Model) (s s' : Val) : Prop :=
  M.inModel s s' ≠ none ∧ (M.inModel s s' = some false → M.Holds s') ∧
    (s' ≠ s → M.StepHolds s s')

/-- When the model checks deadlock, a state without successors holds the terminal
predicate. Without one, the state has a successor (`NotDead`). -/
def Quiet (M : Model) (s : Val) : Prop :=
  M.deadlock = true → (M.evA (env s) M.next).1 = [] →
    ∃ t, M.terminal = some t ∧ M.ev (env s) t = .ok (.bool true)

def GlobalC (M : Model) : Prop := M.Global ∧ ∀ s, M.Init s → M.InitOk s

/-- What holds at a state of the model. -/
def LocalC (M : Model) (s : Val) : Prop :=
  (M.evA (env s) M.next).2 = false ∧ M.Holds s ∧ M.Quiet s ∧ ∀ s', M.Next s s' → M.StepOk s s'

end Model

/-- **The verdict "holds" of a model with constraints, step properties and a terminal
predicate.** The assumptions hold; `init` does not err and gives a state; every state it gives
is in the model or holds the invariants. At every state reachable from the initial states of
the model by steps of the model (`InitC`, `NextC`): the step does not err, the invariants
hold, a state without successors is terminal (when deadlock is checked), and of every
successor `next` gives, in the model or not: the constraints do not err, the invariants hold
of it if it is excluded (and, being reachable, if it is not), and the step properties hold of
the step if it changes the state. -/
def SafeC (M : Model) : Prop :=
  M.GlobalC ∧ ∀ s, Reachable M.InitC M.NextC s → M.LocalC s

section plain

variable {M : Model}

theorem Model.allOf_nil (ρ : ValEnv) : M.allOf ρ [] = some true := rfl

private theorem nil_of_isEmpty {α : Type} {l : List α} (h : l.isEmpty = true) : l = [] :=
  List.isEmpty_iff.1 h

/-- The parts of `plain`. -/
theorem Model.plain_iff : M.plain = true ↔
    M.constraints = [] ∧ M.stepConstraints = [] ∧ M.stepProps = [] ∧ M.terminal = none := by
  simp only [Model.plain, Bool.and_eq_true, List.isEmpty_iff, Option.isNone_iff_eq_none]
  constructor
  · rintro ⟨⟨⟨a, b⟩, c⟩, d⟩; exact ⟨a, b, c, d⟩
  · rintro ⟨a, b, c, d⟩; exact ⟨⟨⟨a, b⟩, c⟩, d⟩

/-- **On a plain model `SafeC` is `Safe`.** -/
theorem safeC_iff_safe (h : M.plain = true) : SafeC M ↔ Safe M := by
  obtain ⟨hc, hsc, hp, ht⟩ := Model.plain_iff.1 h
  have hin : ∀ s, M.stateIn s = some true := fun s => by simp [Model.stateIn, hc, Model.allOf]
  have hstep : ∀ s s', M.inModel s s' = some true := fun s s' => by
    simp [Model.inModel, hin, Model.stepIn, hsc, Model.allOf]
  have hI : M.InitC = M.Init := by
    funext s; simp [Model.InitC, hin]
  have hN : M.NextC = M.Next := by
    funext s s'; simp [Model.NextC, hstep]
  have hG : M.GlobalC ↔ M.Global := by
    simp [Model.GlobalC, Model.InitOk, hin]
  have hL : ∀ s, M.LocalC s ↔ M.Local s := by
    intro s
    simp only [Model.LocalC, Model.Local, Model.StepOk, hstep, Model.StepHolds, hp, Model.Quiet,
      Model.NotDead, ht]
    constructor
    · rintro ⟨a, b, c, -⟩
      refine ⟨a, b, fun hd he => ?_⟩
      obtain ⟨t, ht', -⟩ := c hd he
      cases ht'
    · rintro ⟨a, b, c⟩
      refine ⟨a, b, fun hd he => absurd he (c hd), fun s' _ => ⟨by simp, by simp, ?_⟩⟩
      intro _ φ hφ; cases hφ
  simp only [SafeC, Safe, hI, hN, hG, hL]

end plain

/-! ## The closure check -/

/-- What `checkTreeC` checks of a successor `s'` of `s`. -/
def checkStepC (M : Model) (t : VTree) (s s' : Val) : Bool :=
  (match M.inModel s s' with
    | some true => t.mem s'
    | some false => M.invs.all (fun φ => isTrue (M.ev (Model.env s') φ))
    | none => false) &&
  (Val.cmp s' s == .eq || M.stepProps.all (fun φ => isTrue (M.ev (Model.env2 s s') φ)))

/-- What `checkTreeC` checks at one state. -/
def checkAtC (M : Model) (t : VTree) (s : Val) : Bool :=
  let r := M.evA (Model.env s) M.next
  !r.2 && M.invs.all (fun φ => isTrue (M.ev (Model.env s) φ)) &&
    (!M.deadlock || !r.1.isEmpty || match M.terminal with
      | some φ => isTrue (M.ev (Model.env s) φ)
      | none => false) &&
    r.1.all (checkStepC M t s)

def checkGlobalC (M : Model) (t : VTree) : Bool :=
  let i := M.evA (fun _ => none) M.init
  M.assumes.all (fun φ => isTrue (M.ev (fun _ => none) φ)) && !i.2 && !i.1.isEmpty &&
    i.1.all fun s => match M.stateIn s with
      | some true => t.mem s
      | some false => M.invs.all (fun φ => isTrue (M.ev (Model.env s) φ))
      | none => false

/-- The closure check of a state set `t` (from any search, untrusted) under the model's
constraints. -/
def checkTreeC (M : Model) (t : VTree) : Bool := checkGlobalC M t && t.all (checkAtC M t)

private theorem holds_of_all {M : Model} {s : Val}
    (h : M.invs.all (fun φ => isTrue (M.ev (Model.env s) φ)) = true) : M.Holds s :=
  fun φ hφ => isTrue_iff.1 (List.all_eq_true.1 h φ hφ)

theorem checkStepC_sound {M : Model} {t : VTree} {s s' : Val} (h : checkStepC M t s s' = true) :
    M.StepOk s s' ∧ (M.inModel s s' = some true → s' ∈ t.toList) := by
  simp only [checkStepC, Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨hin, hprop⟩ := h
  have hp : s' ≠ s → M.StepHolds s s' := by
    intro hne
    rcases hprop with h | h
    · exact absurd ((Val.cmp_eq_iff s' s).1 (by simpa using h)) hne
    · exact fun φ hφ => isTrue_iff.1 (List.all_eq_true.1 h φ hφ)
  unfold Model.StepOk
  cases hm : M.inModel s s' with
  | none => rw [hm] at hin; cases hin
  | some b =>
    rw [hm] at hin
    cases b with
    | true => exact ⟨⟨by simp, by simp, hp⟩, fun _ => VTree.mem_sound hin⟩
    | false => exact ⟨⟨by simp, fun _ => holds_of_all hin, hp⟩, by simp⟩

theorem checkAtC_sound {M : Model} {t : VTree} {s : Val} (h : checkAtC M t s = true) :
    M.LocalC s ∧ ∀ s', M.NextC s s' → s' ∈ t.toList := by
  simp only [checkAtC, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true,
    List.all_eq_true] at h
  obtain ⟨⟨⟨herr, hinv⟩, hdead⟩, hsucc⟩ := h
  refine ⟨⟨herr, holds_of_all (List.all_eq_true.2 hinv), fun hd he => ?_, fun s' hs' =>
    (checkStepC_sound (hsucc s' hs')).1⟩, fun s' hs' =>
    (checkStepC_sound (hsucc s' hs'.1)).2 hs'.2⟩
  rcases hdead with (h | h) | h
  · simp [hd] at h
  · simp [he] at h
  · cases ht : M.terminal with
    | none => rw [ht] at h; cases h
    | some φ => rw [ht] at h; exact ⟨φ, rfl, isTrue_iff.1 h⟩

theorem checkGlobalC_sound {M : Model} {t : VTree} (h : checkGlobalC M t = true) :
    M.GlobalC ∧ ∀ s, M.InitC s → s ∈ t.toList := by
  simp only [checkGlobalC, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, isTrue_iff,
    List.isEmpty_eq_false_iff] at h
  obtain ⟨⟨⟨hA, hi⟩, hne⟩, hiS⟩ := h
  obtain ⟨s0, hs0⟩ := List.exists_mem_of_ne_nil _ hne
  refine ⟨⟨⟨hA, hi, s0, hs0⟩, fun s hs => ?_⟩, fun s hs => ?_⟩
  · have := hiS s hs
    unfold Model.InitOk
    cases hm : M.stateIn s with
    | none => rw [hm] at this; cases this
    | some b =>
      rw [hm] at this
      cases b with
      | true => exact ⟨by simp, by simp⟩
      | false => exact ⟨by simp, fun _ => holds_of_all this⟩
  · have := hiS s hs.1
    rw [hs.2] at this
    exact VTree.mem_sound this

/-- **Soundness of the closure check under constraints.** -/
theorem checkTreeC_sound (M : Model) (t : VTree) (h : checkTreeC M t = true) : SafeC M := by
  simp only [checkTreeC, Bool.and_eq_true] at h
  obtain ⟨hg, ha⟩ := h
  have hat : ∀ s ∈ t.toList, checkAtC M t s = true := fun s hs => VTree.all_sound ha s hs
  have reach : ∀ s, Reachable M.InitC M.NextC s → s ∈ t.toList := by
    intro s hs
    induction hs with
    | init h => exact (checkGlobalC_sound hg).2 _ h
    | step _ hstep ih =>
      rcases hstep with h | rfl
      · exact (checkAtC_sound (hat _ ih)).2 _ h
      · exact ih
  exact ⟨(checkGlobalC_sound hg).1, fun s hs => (checkAtC_sound (hat s (reach s hs))).1⟩

/-- A checked tree holds every state of the model. -/
theorem checkTreeC_reach {M : Model} {t : VTree} (h : checkTreeC M t = true) :
    ∀ s, Reachable M.InitC M.NextC s → s ∈ t.toList := by
  simp only [checkTreeC, Bool.and_eq_true] at h
  intro s hs
  induction hs with
  | init h' => exact (checkGlobalC_sound h.1).2 _ h'
  | step _ hstep ih =>
    rcases hstep with h' | rfl
    · exact (checkAtC_sound (VTree.all_sound h.2 _ ih)).2 _ h'
    · exact ih

/-! ## Search and check in one term -/

/-- The successors of `s` the constraints let in. -/
def succsC (M : Model) (s : Val) : List Val :=
  (M.evA (Model.env s) M.next).1.filter fun s' => M.inModel s s' == some true

/-- The initial states the constraints let in. -/
def initsC (M : Model) : List Val :=
  (M.evA (fun _ => none) M.init).1.filter fun s => M.stateIn s == some true

/-- The states of the model, in breadth-first order (untrusted), or why the search stopped. -/
def searchC (M : Model) (limit : Nat := 1000000) : Except String (List Val) := Id.run do
  if (M.evA (fun _ => none) M.init).2 then return .error "the initial states err"
  let mut seen : Std.TreeSet Val compare := {}
  let mut order : Array Val := #[]
  for s in initsC M do
    if !seen.contains s then
      seen := seen.insert s; order := order.push s
  let mut k := 0
  while k < order.size do
    let s := order[k]!
    k := k + 1
    if (M.evA (Model.env s) M.next).2 then return .error s!"a step errs from state {k}"
    for t in succsC M s do
      if !seen.contains t then
        if order.size ≥ limit then return .error s!"more than {limit} states"
        seen := seen.insert t; order := order.push t
  return .ok order.toList

/-- Distinct states of the model and generated transitions. A transition the constraints
exclude is generated, as spock counts it. -/
def countsC (M : Model) : Except String (Nat × Nat) := do
  let S ← searchC M
  let gen := S.foldl (fun n s => n + (M.evA (Model.env s) M.next).1.length) 0
  return (S.length, gen + (M.evA (fun _ => none) M.init).1.length)

/-- Search and check under the constraints, for the kernel. `fuel` bounds the search's depth. -/
def verifyCK (M : Model) (fuel : Nat := 1000) : Bool :=
  checkTreeC M (Tree.search Val.cmp (succsC M) (sortVals (initsC M)) fuel)

/-- Search and check under the constraints, for the compiler. -/
def verifyCN (M : Model) : Bool :=
  match searchC M with
  | .ok S =>
    let t : Std.TreeSet Val compare := S.foldl (·.insert ·) {}
    checkTreeC M (Tree.ofList t.toList)
  | .error _ => false

theorem verifyCK_sound {M : Model} {fuel : Nat} (h : verifyCK M fuel = true) : SafeC M :=
  checkTreeC_sound M _ h

theorem verifyCN_sound {M : Model} (h : verifyCN M = true) : SafeC M := by
  unfold verifyCN at h
  split at h
  · exact checkTreeC_sound _ _ h
  · cases h

/-! ## Violations -/

/-- A run of the model under its constraints, newest state first. -/
def IsTraceC (M : Model) : List Val → Prop
  | [] => False
  | [s] => M.InitC s
  | s :: t :: rest => IsTraceC M (t :: rest) ∧ M.NextC t s

def isTraceCB (M : Model) : List Val → Bool
  | [] => false
  | [s] => memB s (initsC M)
  | s :: t :: rest => isTraceCB M (t :: rest) && memB s (succsC M t)

theorem mem_initsC {M : Model} {s : Val} (h : s ∈ initsC M) : M.InitC s := by
  simp only [initsC, List.mem_filter, beq_iff_eq] at h
  exact h

theorem mem_succsC {M : Model} {s s' : Val} (h : s' ∈ succsC M s) : M.NextC s s' := by
  simp only [succsC, List.mem_filter, beq_iff_eq] at h
  exact h

theorem isTraceCB_sound {M : Model} : ∀ {tr : List Val}, isTraceCB M tr = true → IsTraceC M tr
  | [], h => by simp [isTraceCB] at h
  | [s], h => mem_initsC (memB_sound (by simpa only [isTraceCB] using h))
  | s :: t :: rest, h => by
    simp only [isTraceCB, Bool.and_eq_true] at h
    exact ⟨isTraceCB_sound h.1, mem_succsC (memB_sound h.2)⟩

theorem isTraceC_reachable {M : Model} : ∀ {tr : List Val}, IsTraceC M tr →
    ∀ s, tr.head? = some s → Reachable M.InitC M.NextC s
  | [], h => h.elim
  | [s], h => by
    intro x hx
    cases hx
    exact .init h
  | s :: t :: rest, h => by
    intro x hx
    cases hx
    exact .step (isTraceC_reachable h.1 t rfl) (Or.inl h.2)

/-- What `LocalC` asks of a successor, decided (without the tree `checkStepC` looks in). -/
def stepOkB (M : Model) (s s' : Val) : Bool :=
  (match M.inModel s s' with
    | some true => true
    | some false => M.invs.all (fun φ => isTrue (M.ev (Model.env s') φ))
    | none => false) &&
  (Val.cmp s' s == .eq || M.stepProps.all (fun φ => isTrue (M.ev (Model.env2 s s') φ)))

/-- `LocalC`, decided. -/
def localCB (M : Model) (s : Val) : Bool :=
  let r := M.evA (Model.env s) M.next
  !r.2 && M.invs.all (fun φ => isTrue (M.ev (Model.env s) φ)) &&
    (!M.deadlock || !r.1.isEmpty || match M.terminal with
      | some φ => isTrue (M.ev (Model.env s) φ)
      | none => false) &&
    r.1.all (stepOkB M s)

private theorem all_of_holds {M : Model} {s : Val} (h : M.Holds s) :
    M.invs.all (fun φ => isTrue (M.ev (Model.env s) φ)) = true :=
  List.all_eq_true.2 fun φ hφ => isTrue_iff.2 (h φ hφ)

theorem stepOkB_complete {M : Model} {s s' : Val} (h : M.StepOk s s') : stepOkB M s s' = true := by
  obtain ⟨hne, hex, hp⟩ := h
  simp only [stepOkB, Bool.and_eq_true, Bool.or_eq_true]
  constructor
  · cases hm : M.inModel s s' with
    | none => exact absurd hm hne
    | some b =>
      cases b with
      | true => rfl
      | false => exact all_of_holds (hex hm)
  · by_cases he : s' = s
    · exact Or.inl (by simp [(Val.cmp_eq_iff s' s).2 he])
    · exact Or.inr (List.all_eq_true.2 fun φ hφ => isTrue_iff.2 (hp he φ hφ))

theorem localCB_complete {M : Model} {s : Val} (h : M.LocalC s) : localCB M s = true := by
  obtain ⟨herr, hinv, hq, hstep⟩ := h
  simp only [localCB, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, List.all_eq_true]
  refine ⟨⟨⟨herr, List.all_eq_true.1 (all_of_holds hinv)⟩, ?_⟩, fun s' hs' =>
    stepOkB_complete (hstep s' hs')⟩
  cases hd : M.deadlock with
  | false => exact Or.inl (Or.inl rfl)
  | true =>
    cases he : (M.evA (Model.env s) M.next).1 with
    | cons a l => exact Or.inl (Or.inr (by simp))
    | nil =>
      obtain ⟨t, ht, hv⟩ := hq hd he
      exact Or.inr (by rw [ht]; exact isTrue_iff.2 hv)

/-- A run of the model whose last state fails a check: the step errs, an invariant, a
constraint's evaluation, a step property or an excluded successor's invariant fails, or the
state is a deadlock that is not terminal. -/
def replayC (M : Model) (tr : List Val) : Bool :=
  isTraceCB M tr && match tr.head? with
    | some s => !localCB M s
    | none => false

/-- **A run to a failing state refutes `SafeC`.** -/
theorem replayC_refutes {M : Model} {tr : List Val} (h : replayC M tr = true) : ¬ SafeC M := by
  simp only [replayC, Bool.and_eq_true] at h
  obtain ⟨ht, hs⟩ := h
  intro hsafe
  split at hs
  · next s hhead =>
    have := localCB_complete (hsafe.2 s (isTraceC_reachable (isTraceCB_sound ht) s hhead))
    rw [this] at hs; cases hs
  · cases hs

/-- Search for a failing state of the model (untrusted) and replay the run to it. -/
def refuteCB (M : Model) (fuel : Nat := 1000) : Bool :=
  replayC M (FindBad.run (initsC M) (succsC M) (fun s => !localCB M s) fuel)

theorem refuteCB_sound {M : Model} {fuel : Nat} (h : refuteCB M fuel = true) : ¬ SafeC M :=
  replayC_refutes h

end Pipeline

#print axioms Pipeline.checkTreeC_sound
#print axioms Pipeline.refuteCB_sound
#print axioms Pipeline.safeC_iff_safe
