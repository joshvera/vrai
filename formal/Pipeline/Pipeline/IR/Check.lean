import Pipeline.IR.Model
import Pipeline.Rep
import Pipeline.Tree
import Cert.Spock

/-!
# `verifyIR`: the verdict through the IR

`verifyIR M` lowers `M`, searches the lowered program's states with the reference evaluator
(`SpockIR.Ctx.successors`), and checks closure on the tree of IR states found: the
assumptions are `true`, `init` lists states and all are in the tree; at every node the step
lists successors, all in the tree, the invariants are `true`, and (when checked) a successor
exists. An IR error anywhere fails the check: it is inconclusive, never a verdict.

`checkIR_sound` is the `Rep` instance with `X = SpockIR.Val` and `R s x := Canon s ∧ enc s = x`.
It holds of any context that `Lowers M`, and `verifyIR_sound : verifyIR M = true → Safe M`
supplies the lowered one. The search is unproved, as in `verify`.

The tree is ordered by `SpockIR.Val.cmp`. Membership also tests `Val.eqB`, because `cmp`
ignores what a well-typed program never compares (an atom's type), so its `.eq` alone is not
equality.
-/

namespace Pipeline.IR

open TypedTLA
open SpockIR (Ctx)

/-- `SpockIR.Val.cmp`, with `.eq` only on equal values. -/
def cmpS (a b : SpockIR.Val) : Ordering :=
  match SpockIR.Val.cmp a b with
  | .eq => if SpockIR.Val.eqB a b then .eq else .lt
  | o => o

theorem cmpS_eq {a b : SpockIR.Val} (h : cmpS a b = .eq) : a = b := by
  unfold cmpS at h
  split at h
  · split at h
    · next he => exact SpockIR.Val.eqB_sound a b he
    · cases h
  · next hne => exact absurd h (hne · )

/-- A tree of IR states. -/
abbrev ITree := Tree SpockIR.Val

/-- `x` is in the tree. -/
def inTree (t : ITree) (x : SpockIR.Val) : Bool := Tree.mem cmpS x t

theorem inTree_sound {t : ITree} {x : SpockIR.Val} (h : inTree t x = true) : x ∈ t.toList :=
  Tree.mem_sound (fun _ _ => cmpS_eq) h

/-- The evaluator answered `true`. -/
def isOkTrue : SpockIR.M Bool → Bool
  | .ok true => true
  | _ => false

theorem isOkTrue_iff {r : SpockIR.M Bool} : isOkTrue r = true ↔ r = .ok true := by
  unfold isOkTrue
  split <;> simp_all

/-- What `checkIR` checks at one IR state. -/
def checkAtIR (c : Ctx) (t : ITree) (x : SpockIR.Val) : Bool :=
  match c.successors x with
  | .ok l =>
    l.all (inTree t) && c.prog.model.invariants.all (fun f => isOkTrue (c.predicate f x)) &&
      (!c.prog.model.deadlock || !l.isEmpty)
  | .error _ => false

def checkGlobalIR (c : Ctx) (t : ITree) : Bool :=
  c.prog.model.assumptions.all (fun f => isOkTrue (closedPred c f)) &&
    match c.initStates with
    | .ok l => !l.isEmpty && l.all (inTree t)
    | .error _ => false

/-- The closure check on a tree of IR states. -/
def checkIR (c : Ctx) (t : ITree) : Bool := checkGlobalIR c t && t.all (checkAtIR c t)

section sound
variable {M : Model} {c : Ctx} {t : ITree}

theorem checkGlobalIR_sound (hL : Lowers M c) (h : checkGlobalIR c t = true) :
    M.Global ∧ ∀ s, M.Init s → Canon s ∧ enc s ∈ t.toList := by
  simp only [checkGlobalIR, Bool.and_eq_true, List.all_eq_true, isOkTrue_iff] at h
  obtain ⟨hA, hI⟩ := h
  split at hI
  · next l hl =>
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
      List.all_eq_true] at hI
    obtain ⟨hne, hin⟩ := hI
    obtain ⟨h1, h2, h3⟩ := hL.init hl
    refine ⟨⟨hL.assumes hA, h1, ?_⟩, fun s hs => ⟨(h2 s hs).1, inTree_sound (hin _ (h2 s hs).2)⟩⟩
    obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil _ hne
    obtain ⟨s, hs, -⟩ := h3 w hw
    exact ⟨s, hs⟩
  · cases hI

theorem checkAtIR_sound (hL : Lowers M c) {s : Val} (hs : Canon s)
    (h : checkAtIR c t (enc s) = true) :
    M.Local s ∧ ∀ s', M.Next s s' → Canon s' ∧ enc s' ∈ t.toList := by
  unfold checkAtIR at h
  split at h
  · next l hl =>
    simp only [Bool.and_eq_true, List.all_eq_true, isOkTrue_iff, Bool.or_eq_true,
      Bool.not_eq_true', List.isEmpty_eq_false_iff] at h
    obtain ⟨⟨hin, hinv⟩, hdead⟩ := h
    obtain ⟨h1, h2, h3⟩ := hL.next hs hl
    refine ⟨⟨h1, hL.invs hs hinv, fun hd => ?_⟩,
      fun s' hs' => ⟨(h2 s' hs').1, inTree_sound (hin _ (h2 s' hs').2)⟩⟩
    rw [hL.deadlock] at hdead
    rcases hdead with h | h
    · rw [hd] at h; cases h
    · obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil _ h
      obtain ⟨s', hs', -⟩ := h3 w hw
      exact List.ne_nil_of_mem hs'
  · cases h

/-- The IR closure check as a `Rep` instance: a state is represented by its encoding. -/
def checkIR.rep (hL : Lowers M c) (h : checkGlobalIR c t = true) : Rep M SpockIR.Val where
  R := fun s x => Canon s ∧ enc s = x
  T := (· ∈ t.toList)
  checks := fun x => checkAtIR c t x = true
  global := (checkGlobalIR_sound hL h).1
  init := fun s hs => ⟨enc s, ⟨((checkGlobalIR_sound hL h).2 s hs).1, rfl⟩,
    ((checkGlobalIR_sound hL h).2 s hs).2⟩
  local_ := fun _ _ hx _ hc => (checkAtIR_sound hL hx.1 (hx.2 ▸ hc)).1
  step := fun _ _ s' hx _ hc hn =>
    have h' := (checkAtIR_sound hL hx.1 (hx.2 ▸ hc)).2 s' hn
    ⟨enc s', ⟨h'.1, rfl⟩, h'.2⟩

theorem checkIR_sound (hL : Lowers M c) (h : checkIR c t = true) : Safe M := by
  simp only [checkIR, Bool.and_eq_true] at h
  exact rep_sound (checkIR.rep hL h.1) (fun x hx => Tree.all_sound h.2 x hx)

end sound

/-- The IR states reachable within `fuel` levels (untrusted; an evaluation error contributes
nothing, and the check then fails on it). -/
def searchIR (c : Ctx) (fuel : Nat) : ITree :=
  Tree.search cmpS (fun x => (c.successors x).toOption.getD [])
    (c.initStates.toOption.getD []) fuel

/-- **Lower, search and check**, in one closed term. `frame` is the number of locals of a
frame (a model with deeper binders is rejected) and `fuel` bounds the search's depth. -/
def verifyIR (M : Model) (frame : Nat := 32) (fuel : Nat := 1000) : Bool :=
  match lowerModel M frame with
  | some P => checkIR (ctxOf P) (searchIR (ctxOf P) fuel)
  | none => false

/-- **The verdict through the IR is a verdict about the Typed TLA model.** -/
theorem verifyIR_sound {M : Model} {frame fuel : Nat} (h : verifyIR M frame fuel = true) :
    Safe M := by
  unfold verifyIR at h
  split at h
  · next P hP => exact checkIR_sound (lowerModel_lowers hP) h
  · cases h

end Pipeline.IR
