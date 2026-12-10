import Pipeline.IR.SymParts
import Pipeline.Live

/-!
# `◇□P` and `P ~> Q` on orbit representatives

`checkStabSym` and `checkLeadsSym` are `checkStab` and `checkLeads` on a tree of orbit
representatives. `checkStabSym_sound` and `checkLeadsSym_sound` are instances of `stab_rep`
and `leadsTo_rep` with the representation relation of `checkIRSym` (`RepSym`).

**Steps are classified before renaming.** A successor `y` of a representative `x` counts as a
move when `y ≠ x`, whatever representative the tree holds for `y`. So a step `x → π x` with
`π x ≠ x`, a self-loop of the quotient, is a move: where `P` fails (or before `Q`) its rank
must be below its own, and the check fails. Such a model is rejected, not proved; the verdict
without symmetry (`verifyStabK`, `verifyLeadsK`) remains.

**The rank is read at the orbit.** The rank of a move's target is taken at every node of the
tree that a hint renames it to (`orbitAll`), so a rank that differs between two members of an
orbit in the tree is rejected where the difference matters.

The checks are sound for every tree, every rank and every list of hints. Their completeness is
not proved.
-/

namespace Pipeline.IR

open TypedTLA
open SpockIR (Ctx)

/-- The successors that are not `x` itself, before any renaming. -/
def movesOf (l : List SpockIR.Val) (x : SpockIR.Val) : List SpockIR.Val :=
  l.filter fun y => !eqI y x

theorem mem_movesOf {l : List SpockIR.Val} {x y : SpockIR.Val} :
    y ∈ movesOf l x ↔ y ∈ l ∧ y ≠ x := by
  simp [movesOf, eqI_false]

section checks
variable {M : Model} {c cP cQ : Ctx} {tbls : List Table} {t u : ITree} {rk : SpockIR.Val → Nat}
  {φ ψ : Expr}

/-! ## `checkStabSym` -/

/-- At the representative `x`: no move raises the rank; where `P` is not answered `true`, a
move exists and every move lowers it. -/
def stabAtSym (c cP : Ctx) (tbls : List Table) (t : ITree) (rk : SpockIR.Val → Nat)
    (x : SpockIR.Val) : Bool :=
  match c.successorsS x with
  | .ok l =>
    let ms := movesOf l x
    if isTrueS (valueS cP x) then ms.all (orbitAll tbls t fun x' => decide (rk x' ≤ rk x))
    else !ms.isEmpty && ms.all (orbitAll tbls t fun x' => decide (rk x' < rk x))
  | .error _ => false

/-- `checkIRSym` on `t`, and `stabAtSym` at every representative. -/
def checkStabSym (c cP : Ctx) (tbls : List Table) (t : ITree) (rk : SpockIR.Val → Nat) : Bool :=
  checkIRSym c tbls t && t.all (stabAtSym c cP tbls t rk)

/-- What `checkIRSym` gives the liveness checks: the hints, and every reachable state
represented. -/
theorem checkIRSym_reach (hL : Lowers M c) (h : checkIRSym c tbls t = true) :
    Hints c tbls ∧ (∀ s, M.Init s → ∃ x, RepSym c s x ∧ x ∈ t.toList) ∧
      (∀ s, Reachable M.Init M.Next s → ∃ x, RepSym c s x ∧ x ∈ t.toList) ∧
      ∀ s x s', RepSym c s x → x ∈ t.toList → M.Next s s' →
        ∃ x', RepSym c s' x' ∧ x' ∈ t.toList := by
  simp only [checkIRSym, Bool.and_eq_true] at h
  exact ⟨(checkGlobalSym_sound hL h.1).1, (checkGlobalSym_sound hL h.1).2.2,
    rep_reach (checkIRSym.rep hL h.1) fun x hx => Tree.all_sound h.2 x hx,
    fun s x s' hx hxt hn =>
      (checkIRSym.rep hL h.1).step s x s' hx hxt (Tree.all_sound h.2 x hxt) hn⟩

/-- **`◇□P` from a tree of representatives**: an instance of `stab_rep`. -/
theorem checkStabSym_sound (hL : Lowers M c) (hP : LowersVal M.cfg φ cP) (hA : Alike c cP)
    (h : checkStabSym c cP tbls t rk = true) : Safe M ∧ Stab M φ := by
  simp only [checkStabSym, Bool.and_eq_true] at h
  obtain ⟨hT, hS⟩ := h
  obtain ⟨hH, hInit, -, -⟩ := checkIRSym_reach hL hT
  refine ⟨checkIRSym_sound hL hT, fun σ h0 hN hF => ?_⟩
  refine stab_rep M.Init M.Next (fun s => M.ev (Model.env s) φ = .ok (.bool true)) (RepSym c)
    (· ∈ t.toList) rk hInit ?_ ?_ σ h0 hN hF
  · intro s x s' hx hxt hn hne
    obtain ⟨g, o⟩ := repSym_iff.1 hx
    have hs := Tree.all_sound hS x hxt
    unfold stabAtSym at hs
    split at hs
    · next l hl =>
      obtain ⟨hw, h1, -⟩ := o.succ hL.act hl
      obtain ⟨hc', y, hy, e⟩ := h1 s' hn
      have hm : y ∈ movesOf l x :=
        mem_movesOf.2 ⟨hy, fun h => hne (enc_inj hc' o.canon (by rw [e, h, o.eq]))⟩
      by_cases hp : isTrueS (valueS cP x) = true
      · simp only [hp, ite_true, List.all_eq_true] at hs
        obtain ⟨x', hr, hx', hrk⟩ := orbitAll_sound hH (hw y hy) (hs y hm) o.ok hc' e
        exact ⟨x', hr, hx', of_decide_eq_true hrk,
          fun hnp => absurd ((o.to hA).bool hP (isTrueS_iff.1 hp)) hnp⟩
      · simp only [hp, Bool.false_eq_true, ite_false, Bool.and_eq_true, List.all_eq_true] at hs
        obtain ⟨x', hr, hx', hrk⟩ := orbitAll_sound hH (hw y hy) (hs.2 y hm) o.ok hc' e
        have hlt := of_decide_eq_true hrk
        exact ⟨x', hr, hx', Nat.le_of_lt hlt, fun _ => hlt⟩
    · cases hs
  · intro s x hx hxt hnp
    obtain ⟨g, o⟩ := repSym_iff.1 hx
    have hs := Tree.all_sound hS x hxt
    unfold stabAtSym at hs
    split at hs
    · next l hl =>
      have hp : ¬ isTrueS (valueS cP x) = true := fun hp =>
        hnp ((o.to hA).bool hP (isTrueS_iff.1 hp))
      simp only [hp, Bool.false_eq_true, ite_false, Bool.and_eq_true, Bool.not_eq_true',
        List.isEmpty_eq_false_iff] at hs
      obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ hs.1
      exact (o.enabled_iff hL.act hl).2 ⟨y, mem_movesOf.1 hy⟩
    · cases hs

/-! ## `checkLeadsSym` -/

/-- At a representative `x` of `u` where `Q` is not answered `true`: a move exists, and every
move is answered `Q` or stays in `u` at a lower rank. -/
def leadsAtSym (c cQ : Ctx) (tbls : List Table) (u : ITree) (rk : SpockIR.Val → Nat)
    (x : SpockIR.Val) : Bool :=
  isTrueS (valueS cQ x) ||
    match c.successorsS x with
    | .ok l =>
      let ms := movesOf l x
      !ms.isEmpty && ms.all fun y =>
        isTrueS (valueS cQ y) || orbitAll tbls u (fun x' => decide (rk x' < rk x)) y
    | .error _ => false

/-- `checkIRSym` on `t`; every representative of `t` is answered `¬P` or `Q`, or is in `u`;
`leadsAtSym` at every representative of `u`. -/
def checkLeadsSym (c cP cQ : Ctx) (tbls : List Table) (t u : ITree) (rk : SpockIR.Val → Nat) :
    Bool :=
  checkIRSym c tbls t &&
    t.all (fun x => isFalseS (valueS cP x) || isTrueS (valueS cQ x) || inTree u x) &&
    u.all (leadsAtSym c cQ tbls u rk)

/-- **`P ~> Q` from a tree of representatives**: an instance of `leadsTo_rep`. -/
theorem checkLeadsSym_sound (hL : Lowers M c) (hP : LowersVal M.cfg φ cP) (hQ : LowersVal M.cfg ψ cQ)
    (hAP : Alike c cP) (hAQ : Alike c cQ) (h : checkLeadsSym c cP cQ tbls t u rk = true) :
    Safe M ∧ LeadsTo M φ ψ := by
  simp only [checkLeadsSym, Bool.and_eq_true] at h
  obtain ⟨⟨hT, hPu⟩, hU⟩ := h
  obtain ⟨hH, -, hReach, -⟩ := checkIRSym_reach hL hT
  refine ⟨checkIRSym_sound hL hT, fun σ h0 hN hF k hk => ?_⟩
  refine leadsTo_rep M.Next
    (fun s => Reachable M.Init M.Next s ∧ M.ev (Model.env s) φ = .ok (.bool true))
    (fun s => M.ev (Model.env s) ψ = .ok (.bool true)) (RepSym c) (· ∈ u.toList) rk ?_ ?_ ?_
    σ hN hF k ⟨reachable_of_behavior h0 hN k, hk⟩
  · rintro s ⟨hr, hp⟩ hnq
    obtain ⟨x, hx, hxt⟩ := hReach s hr
    obtain ⟨g, o⟩ := repSym_iff.1 hx
    have hs := Tree.all_sound hPu x hxt
    simp only [Bool.or_eq_true] at hs
    rcases hs with (hs | hs) | hs
    · have := (o.to hAP).bool hP (isFalseS_iff.1 hs)
      rw [hp] at this; cases this
    · exact absurd ((o.to hAQ).bool hQ (isTrueS_iff.1 hs)) hnq
    · exact ⟨x, hx, inTree_sound hs⟩
  · intro s x s' hx hxu hnq hn hne
    obtain ⟨g, o⟩ := repSym_iff.1 hx
    have hs := Tree.all_sound hU x hxu
    simp only [leadsAtSym, Bool.or_eq_true] at hs
    rcases hs with hs | hs
    · exact absurd ((o.to hAQ).bool hQ (isTrueS_iff.1 hs)) hnq
    · split at hs
      · next l hl =>
        obtain ⟨hw, h1, -⟩ := o.succ hL.act hl
        obtain ⟨hc', y, hy, e⟩ := h1 s' hn
        have hm : y ∈ movesOf l x :=
          mem_movesOf.2 ⟨hy, fun h => hne (enc_inj hc' o.canon (by rw [e, h, o.eq]))⟩
        simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true] at hs
        rcases hs.2 y hm with hq | ho
        · exact Or.inl ((Orb.mk hc' (hw y hy) (hAQ.ok o.ok) e).bool hQ (isTrueS_iff.1 hq))
        · obtain ⟨x', hr, hx', hrk⟩ := orbitAll_sound hH (hw y hy) ho o.ok hc' e
          exact Or.inr ⟨x', hr, hx', of_decide_eq_true hrk⟩
      · cases hs
  · intro s x hx hxu hnq
    obtain ⟨g, o⟩ := repSym_iff.1 hx
    have hs := Tree.all_sound hU x hxu
    simp only [leadsAtSym, Bool.or_eq_true] at hs
    rcases hs with hs | hs
    · exact absurd ((o.to hAQ).bool hQ (isTrueS_iff.1 hs)) hnq
    · split at hs
      · next l hl =>
        simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hs
        obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ hs.1
        exact (o.enabled_iff hL.act hl).2 ⟨y, mem_movesOf.1 hy⟩
      · cases hs

end checks

/-! ## Untrusted ranks on the quotient, and the verdicts in one closed term -/

/-- The moves of a representative, each as the representative the search keeps. A move to
another member of the representative's own orbit is an edge to itself. -/
def movesQ (c : Ctx) (tbls : List Table) (x : SpockIR.Val) : List SpockIR.Val :=
  (movesOf ((c.successorsS x).toOption.getD []) x).map (leastOf tbls)

/-- A rank for `checkStabSym`: the largest number of moves out of states that are not answered
`P` on a path of the quotient from `x`. -/
def stabRankSym (c cP : Ctx) (tbls : List Table) (t : ITree) (fuel : Nat) : RankTree SpockIR.Val :=
  (RankTree.ofTree (movesQ c tbls) (fun x => if isTrueS (valueS cP x) then 0 else 1) t).iterate
    cmpS fuel

/-- The moves of the quotient between representatives that are not answered `Q`. -/
def movesBefore (c cQ : Ctx) (tbls : List Table) (x : SpockIR.Val) : List SpockIR.Val :=
  if isTrueS (valueS cQ x) then []
  else ((movesOf ((c.successorsS x).toOption.getD []) x).filter fun y =>
    !isTrueS (valueS cQ y)).map (leastOf tbls)

/-- The representatives of `t` not answered `¬P` or `Q`, and what they reach before `Q`. -/
def leadsRegionSym (c cP cQ : Ctx) (tbls : List Table) (t : ITree) (fuel : Nat) : ITree :=
  Tree.search cmpS (movesBefore c cQ tbls)
    (t.toList.filter fun x => !isFalseS (valueS cP x) && !isTrueS (valueS cQ x)) fuel

/-- A rank for `checkLeadsSym`: the longest path of `movesBefore` from `x`. -/
def leadsRankSym (c cQ : Ctx) (tbls : List Table) (u : ITree) (fuel : Nat) :
    RankTree SpockIR.Val :=
  (RankTree.ofTree (movesBefore c cQ tbls) (fun _ => 1) u).iterate cmpS fuel

/-- **`◇□P` on representatives**: lower, search, rank and check in one closed term. -/
def verifyStabSym (S : SymModel) (P : Expr) (tbls : List Table := groupTables S.sym)
    (frame : Nat := 32) (fuel : Nat := 1000) : Bool :=
  match lowerSym S frame, lowerVal S frame P with
  | some c, some cP =>
    let t := searchSym c tbls fuel
    checkStabSym c cP tbls t ((stabRankSym c cP tbls t fuel).get cmpS)
  | _, _ => false

/-- **`P ~> Q` on representatives.** -/
def verifyLeadsSym (S : SymModel) (P Q : Expr) (tbls : List Table := groupTables S.sym)
    (frame : Nat := 32) (fuel : Nat := 1000) : Bool :=
  match lowerSym S frame, lowerVal S frame P, lowerVal S frame Q with
  | some c, some cP, some cQ =>
    let t := searchSym c tbls fuel
    let u := leadsRegionSym c cP cQ tbls t fuel
    checkLeadsSym c cP cQ tbls t u ((leadsRankSym c cQ tbls u fuel).get cmpS)
  | _, _, _ => false

theorem verifyStabSym_sound {S : SymModel} {P : Expr} {tbls : List Table} {frame fuel : Nat}
    (h : verifyStabSym S P tbls frame fuel = true) :
    Safe S.closed ∧ Stab S.closed (bindE S.consts P) := by
  unfold verifyStabSym at h
  split at h
  · next c cP hc hcP =>
    exact checkStabSym_sound (lowerSym_lowers hc) (lowerVal_lowers hcP)
      ((lowerSym_shape hc).alike (lowerVal_shape hcP) rfl rfl) h
  · cases h

theorem verifyLeadsSym_sound {S : SymModel} {P Q : Expr} {tbls : List Table} {frame fuel : Nat}
    (h : verifyLeadsSym S P Q tbls frame fuel = true) :
    Safe S.closed ∧ LeadsTo S.closed (bindE S.consts P) (bindE S.consts Q) := by
  unfold verifyLeadsSym at h
  split at h
  · next c cP cQ hc hcP hcQ =>
    exact checkLeadsSym_sound (lowerSym_lowers hc) (lowerVal_lowers hcP) (lowerVal_lowers hcQ)
      ((lowerSym_shape hc).alike (lowerVal_shape hcP) rfl rfl)
      ((lowerSym_shape hc).alike (lowerVal_shape hcQ) rfl rfl) h
  · cases h

end Pipeline.IR
