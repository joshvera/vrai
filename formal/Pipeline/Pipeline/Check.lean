import Pipeline.Rep
import Pipeline.Tree

/-!
# The closure check over Typed TLA

`checkTree M t` checks a state set `t` (from any search, untrusted): the assumptions hold, the
initial states are in `t` and there is one, `init` does not err; at every node the step does not
err, its successors are in `t`, every invariant is `true`, and (when checked) a successor exists.
`checkTree_sound` is an instance of `rep_sound` with `R` equality.

Membership descends the tree by `Val.cmp`; its soundness needs nothing about the tree (a descent
that answers `true` stopped at an equal node), so an unordered or unbalanced tree only makes the
check fail or slow.
-/

namespace Pipeline

open TypedTLA

/-- What `checkTree` checks at one state. -/
def checkAt (M : Model) (t : VTree) (s : Val) : Bool :=
  let r := evA (Model.env s) M.next
  !r.2 && r.1.all (t.mem ·) && M.invs.all (fun φ => isTrue (eval (Model.env s) φ)) &&
    (!M.deadlock || !r.1.isEmpty)

def checkGlobal (M : Model) (t : VTree) : Bool :=
  let i := evA (fun _ => none) M.init
  M.assumes.all (fun φ => isTrue (eval (fun _ => none) φ)) &&
    !i.2 && !i.1.isEmpty && i.1.all (t.mem ·)

def checkTree (M : Model) (t : VTree) : Bool := checkGlobal M t && t.all (checkAt M t)

theorem checkAt_sound {M : Model} {t : VTree} {s : Val} (h : checkAt M t s = true) :
    M.Local s ∧ ∀ s', M.Next s s' → s' ∈ t.toList := by
  simp only [checkAt, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, isTrue_iff,
    Bool.or_eq_true, List.isEmpty_eq_false_iff, evA_eq] at h
  obtain ⟨⟨⟨herr, hsucc⟩, hinv⟩, hdead⟩ := h
  refine ⟨⟨herr, hinv, fun hd => ?_⟩, fun s' hs' => VTree.mem_sound (hsucc s' hs')⟩
  rcases hdead with h | h
  · simp [hd] at h
  · exact h

theorem checkGlobal_sound {M : Model} {t : VTree} (h : checkGlobal M t = true) :
    M.Global ∧ ∀ s, M.Init s → s ∈ t.toList := by
  simp only [checkGlobal, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, isTrue_iff,
    List.isEmpty_eq_false_iff, evA_eq] at h
  obtain ⟨⟨⟨hA, hi⟩, hne⟩, hiS⟩ := h
  refine ⟨⟨hA, hi, ?_⟩, fun s hs => VTree.mem_sound (hiS s hs)⟩
  obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil _ hne
  exact ⟨s, hs⟩

/-- The closure check as a `Rep` instance: `R` is equality. -/
def checkTree.rep (M : Model) (t : VTree) (h : checkGlobal M t = true) :
    Rep M Val where
  R := (· = ·)
  T := (· ∈ t.toList)
  checks := fun s => checkAt M t s = true
  global := (checkGlobal_sound h).1
  init := fun s hs => ⟨s, rfl, (checkGlobal_sound h).2 s hs⟩
  local_ := fun _ _ hx _ hc => hx ▸ (checkAt_sound hc).1
  step := fun _ _ s' hx _ hc hn => ⟨s', rfl, (checkAt_sound (hx ▸ hc)).2 s' hn⟩

theorem checkTree_sound (M : Model) (t : VTree) (h : checkTree M t = true) : Safe M := by
  simp only [checkTree, Bool.and_eq_true] at h
  exact rep_sound (checkTree.rep M t h.1) (fun x hx => VTree.all_sound h.2 x hx)

/-- A checked tree holds every reachable state. -/
theorem checkTree_reach {M : Model} {t : VTree} (h : checkTree M t = true) :
    ∀ s, Reachable M.Init M.Next s → s ∈ t.toList := by
  simp only [checkTree, Bool.and_eq_true] at h
  intro s hs
  obtain ⟨x, hx, hT⟩ := rep_reach (checkTree.rep M t h.1) (fun x hx => VTree.all_sound h.2 x hx) s hs
  exact hx ▸ hT

end Pipeline

#print axioms Pipeline.checkTree_sound
