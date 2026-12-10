import Pipeline.Verify

/-!
# Violations, errors and deadlocks

A failing verdict is a trace, newest state first, checked step by step on `evA`: `IsTrace`
says it starts at an initial state and each state is a successor of the one before. The trace
is the witness, so the theorems name a reachable state, and `replay_refutes` says each verdict
contradicts `Safe`.

`findBad` searches for such a trace (untrusted, structural, so the kernel can run it too).
-/

namespace Pipeline

open TypedTLA

/-- A run of the model, newest state first. -/
def IsTrace (M : Model) : List Val → Prop
  | [] => False
  | [s] => M.Init s
  | s :: t :: rest => IsTrace M (t :: rest) ∧ M.Next t s

def isTraceB (M : Model) : List Val → Bool
  | [] => false
  | [s] => memB s (M.evA (fun _ => none) M.init).1
  | s :: t :: rest => isTraceB M (t :: rest) && memB s (M.evA (Model.env t) M.next).1

theorem isTraceB_sound {M : Model} : ∀ {tr : List Val}, isTraceB M tr = true → IsTrace M tr
  | [], h => by simp [isTraceB] at h
  | [s], h => by
    simp only [isTraceB] at h
    exact (memB_sound h : s ∈ (M.evA (fun _ => none) M.init).1)
  | s :: t :: rest, h => by
    simp only [isTraceB, Bool.and_eq_true] at h
    exact ⟨isTraceB_sound h.1, (memB_sound h.2 : s ∈ (M.evA _ M.next).1)⟩

theorem isTrace_reachable {M : Model} : ∀ {tr : List Val}, IsTrace M tr →
    ∀ s ∈ tr, Reachable M.Init M.Next s
  | [], h => h.elim
  | [s], h => by
    intro x hx
    simp only [List.mem_singleton] at hx
    exact hx ▸ .init h
  | s :: t :: rest, h => by
    intro x hx
    have ih := isTrace_reachable h.1
    rcases List.mem_cons.1 hx with rfl | hx
    · exact .step (ih t List.mem_cons_self) (Or.inl h.2)
    · exact ih x hx

/-- The `i`-th invariant is `false` at the trace's last state. -/
def replayInv (M : Model) (tr : List Val) (i : Nat) : Bool :=
  isTraceB M tr && match tr.head?, M.invs[i]? with
    | some s, some φ => match M.ev (Model.env s) φ with
      | .ok (.bool false) => true
      | _ => false
    | _, _ => false

/-- An evaluation error: in an assumption or `init`, or at the trace's last state (the step,
or an invariant that does not evaluate to a Boolean). -/
def replayErr (M : Model) (tr : List Val) : Bool :=
  M.assumes.any (fun φ => match M.ev (fun _ => none) φ with
    | .ok (.bool _) => false
    | _ => true) ||
  (M.evA (fun _ => none) M.init).2 ||
  (isTraceB M tr && match tr.head? with
    | some s => (M.evA (Model.env s) M.next).2 ||
        M.invs.any (fun φ => match M.ev (Model.env s) φ with
          | .ok (.bool _) => false
          | _ => true)
    | none => false)

/-- A deadlock at the trace's last state, in a model that checks deadlock. -/
def replayDead (M : Model) (tr : List Val) : Bool :=
  M.deadlock && isTraceB M tr && match tr.head? with
    | some s => let r := M.evA (Model.env s) M.next; !r.2 && r.1.isEmpty
    | none => false

theorem replay_violation {M : Model} {tr : List Val} {i : Nat} (h : replayInv M tr i = true) :
    IsTrace M tr ∧ ∃ s φ, tr.head? = some s ∧ M.invs[i]? = some φ ∧
      M.ev (Model.env s) φ = .ok (.bool false) := by
  simp only [replayInv, Bool.and_eq_true] at h
  refine ⟨isTraceB_sound h.1, ?_⟩
  have h2 := h.2
  split at h2
  · next s φ hs hφ =>
    refine ⟨s, φ, hs, hφ, ?_⟩
    split at h2
    · next he => exact he
    · cases h2
  · cases h2

theorem replay_error {M : Model} {tr : List Val} (h : replayErr M tr = true) :
    (∃ φ ∈ M.assumes, ∀ b, M.ev (fun _ => none) φ ≠ .ok (.bool b)) ∨
    (M.evA (fun _ => none) M.init).2 = true ∨
    (IsTrace M tr ∧ ∃ s, tr.head? = some s ∧
      ((M.evA (Model.env s) M.next).2 = true ∨
        ∃ φ ∈ M.invs, ∀ b, M.ev (Model.env s) φ ≠ .ok (.bool b))) := by
  simp only [replayErr, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true] at h
  rcases h with (⟨φ, hφ, he⟩ | hi) | ⟨ht, hs⟩
  · left
    refine ⟨φ, hφ, fun b hb => ?_⟩
    rw [hb] at he; cases he
  · exact Or.inr (Or.inl (hi))
  · right; right
    refine ⟨isTraceB_sound ht, ?_⟩
    split at hs
    · next s hs' =>
      refine ⟨s, hs', ?_⟩
      simp only [Bool.or_eq_true, List.any_eq_true] at hs
      rcases hs with he | ⟨φ, hφ, he⟩
      · exact Or.inl (he)
      · refine Or.inr ⟨φ, hφ, fun b hb => ?_⟩
        rw [hb] at he; cases he
    · cases hs

theorem replay_deadlock {M : Model} {tr : List Val} (h : replayDead M tr = true) :
    M.deadlock = true ∧ IsTrace M tr ∧ ∃ s, tr.head? = some s ∧
      M.evA (Model.env s) M.next = ([], false) := by
  simp only [replayDead, Bool.and_eq_true] at h
  obtain ⟨⟨hd, ht⟩, hs⟩ := h
  refine ⟨hd, isTraceB_sound ht, ?_⟩
  split at hs
  · next s hs' =>
    refine ⟨s, hs', ?_⟩
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_iff] at hs
    exact Prod.ext hs.2 hs.1
  · cases hs

theorem head_reachable {M : Model} {tr : List Val} {s : Val} (ht : IsTrace M tr)
    (hs : tr.head? = some s) : Reachable M.Init M.Next s :=
  isTrace_reachable ht s (List.mem_of_mem_head? hs)

/-- **Every failing verdict refutes `Safe`.** -/
theorem replay_refutes {M : Model} {tr : List Val} :
    (∃ i, replayInv M tr i = true) ∨ replayErr M tr = true ∨ replayDead M tr = true →
    ¬ Safe M := by
  rintro (⟨i, h⟩ | h | h) ⟨⟨hA, hI, _⟩, hL⟩
  · obtain ⟨ht, s, φ, hs, hφ, he⟩ := replay_violation h
    have := (hL s (head_reachable ht hs)).2.1 φ (List.mem_of_getElem? hφ)
    rw [he] at this; cases this
  · rcases replay_error h with ⟨φ, hφ, he⟩ | hi | ⟨ht, s, hs, he | ⟨φ, hφ, he⟩⟩
    · exact he true (hA φ hφ)
    · rw [hI] at hi; cases hi
    · rw [(hL s (head_reachable ht hs)).1] at he; cases he
    · exact he true ((hL s (head_reachable ht hs)).2.1 φ hφ)
  · obtain ⟨hd, ht, s, hs, he⟩ := replay_deadlock h
    exact (hL s (head_reachable ht hs)).2.2 hd (by rw [he])

/-! ## Finding a bad trace (untrusted) -/

/-- Is `s` a bad last state: an error, a false invariant, or a deadlock? -/
def badAt (M : Model) (s : Val) : Bool :=
  let r := M.evA (Model.env s) M.next
  r.2 || M.invs.any (fun φ => !isTrue (M.ev (Model.env s) φ)) || (M.deadlock && r.1.isEmpty)

namespace FindBad

def addAll (tr : List Val) : List Val → VTree → List (List Val) → VTree × List (List Val)
  | [], t, acc => (t, acc)
  | y :: ys, t, acc => match t.ins y with
    | (t', true) => addAll tr ys t' ((y :: tr) :: acc)
    | (t', false) => addAll tr ys t' acc

def level (succ : Val → List Val) :
    List (List Val) → VTree → List (List Val) → VTree × List (List Val)
  | [], t, nxt => (t, nxt)
  | tr :: rest, t, nxt => match tr with
    | [] => level succ rest t nxt
    | s :: _ => match addAll tr (succ s) t nxt with
      | (t', nxt') => level succ rest t' nxt'

def bfs (succ : Val → List Val) (bad : Val → Bool) :
    Nat → List (List Val) → VTree → Option (List Val)
  | 0, _, _ => none
  | _, [], _ => none
  | fuel + 1, fr, t => match fr.find? (fun tr => match tr with
      | s :: _ => bad s
      | [] => false) with
    | some tr => some tr
    | none => match level succ fr t [] with
      | (t', nxt) => bfs succ bad fuel nxt t'.rebal

/-- A shortest trace from `inits` by `succ` to a state that is `bad`, newest state first, if
the search finds one within `fuel` levels; `[]` otherwise. -/
def run (inits : List Val) (succ : Val → List Val) (bad : Val → Bool) (fuel : Nat) : List Val :=
  match addAll [] inits .leaf [] with
  | (t, fr) => (bfs succ bad fuel fr t.rebal).getD []

end FindBad

/-- A shortest trace of the model to a state where `bad` holds, if the search finds one within
`fuel` levels. -/
def findWhere (M : Model) (bad : Val → Bool) (fuel : Nat := 1000) : List Val :=
  FindBad.run (M.evA (fun _ => none) M.init).1 (fun s => (M.evA (Model.env s) M.next).1) bad fuel

/-- A shortest trace to a bad state. -/
def findBad (M : Model) (fuel : Nat := 1000) : List Val := findWhere M (badAt M) fuel

/-- Some failing verdict holds on the trace `tr`, wherever it comes from. -/
def refutesB (M : Model) (tr : List Val) : Bool :=
  (List.range M.invs.length).any (replayInv M tr) || replayErr M tr || replayDead M tr

theorem refutesB_sound {M : Model} {tr : List Val} (h : refutesB M tr = true) : ¬ Safe M := by
  simp only [refutesB, Bool.or_eq_true, List.any_eq_true] at h
  apply replay_refutes (tr := tr)
  rcases h with (⟨i, _, hi⟩ | h) | h
  · exact Or.inl ⟨i, hi⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

/-- Some failing verdict holds on the trace `findBad` returns. -/
def refuteB (M : Model) (fuel : Nat := 1000) : Bool := refutesB M (findBad M fuel)

theorem refuteB_sound {M : Model} {fuel : Nat} (h : refuteB M fuel = true) : ¬ Safe M :=
  refutesB_sound h

end Pipeline

#print axioms Pipeline.replay_refutes
#print axioms Pipeline.refuteB_sound
