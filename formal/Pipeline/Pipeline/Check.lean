import TypedTLA.Actions

/-!
# A proved safety checker over Typed TLA

A model is Typed TLA's own syntax: an `init` action evaluated in the empty environment, a
`next` action evaluated with the current state bound to `self`, and invariants, expressions
over `self`. Its meaning is Typed TLA's operational semantics (`evalAction`, `eval`): the
transition relation is `evalAction`'s candidate set, and an evaluation error is a failure of
the model.

`check M S` is a closure check of a state set `S`: the initial states are in `S` and there is at
least one; from every state of `S` the successors are in `S`, no evaluation errs, and every
invariant evaluates to `true`. It does not search: `S` may come from anywhere (a Lean search,
or the Rust engine), and is untrusted. `check_sound` turns a passing check into the theorem
"every reachable state satisfies every invariant, and nothing reachable errs", stated over
`evalAction` and `eval` alone.

`evalAction` is defined by well-founded recursion and does not reduce in the kernel, so the
check runs `evA`, a structural copy, and `evA_eq` proves them equal.
-/

namespace Pipeline

open TypedTLA

instance : Ord Val := ⟨Val.cmp⟩
instance : Inhabited Val := ⟨.bool false⟩

structure Model where
  init : Action
  next : Action
  invs : List Expr

namespace Model

def env (s : Val) : ValEnv := ValEnv.extend (fun _ => none) "self" s

def Init (M : Model) (s : Val) : Prop := s ∈ (evalAction (fun _ => none) M.init).1

def Next (M : Model) (s s' : Val) : Prop := s' ∈ (evalAction (env s) M.next).1

/-- No evaluation error from `s`: the step and every invariant evaluate. -/
def WellDefinedAt (M : Model) (s : Val) : Prop := (evalAction (env s) M.next).2 = false

def Holds (M : Model) (s : Val) : Prop := ∀ φ ∈ M.invs, eval (env s) φ = .ok (.bool true)

end Model

mutual
/-- `evalAction` by structural recursion, so that the kernel reduces it. -/
def evA (ρ : ValEnv) : Action → List Val × Bool
  | .ret e => match eval ρ e with
      | .ok v => ([v], false)
      | .err => ([], true)
  | .letAct x e a => match eval ρ e with
      | .ok v => evA (ρ.extend x v) a
      | .err => ([], true)
  | .req cond a => match eval ρ cond with
      | .ok (.bool true) => evA ρ a
      | .ok (.bool false) => ([], false)
      | _ => ([], true)
  | .any bs => evAs ρ bs
  | .oneOf x dom a => match eval ρ dom with
      | .ok (.set xs) => evalAction.evalOneOfList (fun v => evA (ρ.extend x v) a) (sortVals xs)
      | _ => ([], true)
def evAs (ρ : ValEnv) : List Action → List Val × Bool
  | [] => ([], false)
  | a :: rest => let r₁ := evA ρ a; let r₂ := evAs ρ rest; (r₁.1 ++ r₂.1, r₁.2 || r₂.2)
end

mutual
theorem evA_eq : ∀ (a : Action) (ρ : ValEnv), evA ρ a = evalAction ρ a
  | .ret e, ρ => by simp only [evA, evalAction]; cases eval ρ e <;> rfl
  | .letAct x e a, ρ => by
    simp only [evA, evalAction]; cases eval ρ e <;> simp [evA_eq a]
  | .req c a, ρ => by
    simp only [evA, evalAction, evA_eq a]
    cases eval ρ c with
    | err => rfl
    | ok v => cases v <;> first | rfl | (rename_i b; cases b <;> rfl)
  | .any bs, ρ => by simp only [evA]; exact evAs_eq bs ρ
  | .oneOf x d a, ρ => by
    simp only [evA, evalAction]
    have : (fun v => evA (ρ.extend x v) a) = (fun v => evalAction (ρ.extend x v) a) :=
      funext fun v => evA_eq a _
    rw [this]
    cases eval ρ d with
    | err => rfl
    | ok v => cases v <;> rfl
theorem evAs_eq : ∀ (bs : List Action) (ρ : ValEnv), evAs ρ bs = evalAction ρ (.any bs)
  | [], ρ => by simp [evAs, evalAction]
  | a :: rest, ρ => by simp only [evAs, evalAction, evA_eq a, evAs_eq rest]
end

/-- Membership by `Val.cmp`, which the kernel reduces faster than derived equality. -/
def memB (x : Val) : List Val → Bool
  | [] => false
  | y :: ys => match Val.cmp x y with
    | .eq => true
    | _ => memB x ys

theorem memB_sound {x : Val} : ∀ {ys : List Val}, memB x ys = true → x ∈ ys
  | [], h => by simp [memB] at h
  | y :: ys, h => by
    simp only [memB] at h
    split at h
    · next he => exact List.mem_cons.2 (Or.inl ((Val.cmp_eq_iff x y).1 he))
    · exact List.mem_cons_of_mem _ (memB_sound h)

/-- The check, on `evA`. -/
def checkWith (M : Model) (S : List Val) : Bool :=
  let i := evA (fun _ => none) M.init
  (!i.2 && !i.1.isEmpty && i.1.all (memB · S)) &&
  S.all fun s =>
    let r := evA (Model.env s) M.next
    (!r.2 && r.1.all (memB · S)) &&
    M.invs.all fun φ => match eval (Model.env s) φ with
      | .ok (.bool true) => true
      | _ => false

/-- The verdict "holds" on `M`: every reachable state satisfies every invariant, nothing
reachable errs, and there is an initial state. -/
def Safe (M : Model) : Prop :=
  (evalAction (fun _ => none) M.init).2 = false ∧
  (∃ s, M.Init s) ∧
  ∀ s, Reachable M.Init M.Next s → M.WellDefinedAt s ∧ M.Holds s

theorem check_sound (M : Model) (S : List Val) (h : checkWith M S = true) : Safe M := by
  simp only [checkWith, evA_eq, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
    List.isEmpty_eq_false_iff] at h
  obtain ⟨⟨⟨hi, hne⟩, hiS⟩, hS⟩ := h
  have key : ∀ s, Reachable M.Init M.Next s → s ∈ S := by
    intro s hr
    induction hr with
    | init h => exact memB_sound (hiS _ h)
    | step _ hstep ih =>
      rcases hstep with h | rfl
      · exact memB_sound ((hS _ ih).1.2 _ h)
      · exact ih
  refine ⟨hi, ?_, fun s hr => ?_⟩
  · obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil _ hne
    exact ⟨s, hs⟩
  · have hs := hS s (key s hr)
    refine ⟨hs.1.1, fun φ hφ => ?_⟩
    have := hs.2 φ hφ
    split at this
    · next heq => exact heq
    · cases this

end Pipeline
#print axioms Pipeline.check_sound
