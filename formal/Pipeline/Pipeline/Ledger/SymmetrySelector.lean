import Pipeline.Ledger.SymmetryProof

/-! Experimental F0023. Validate a proposed orbit selector on the same finite
cover and generators as the preservation check. Each row gives a state, a
representative and a path of declared swaps in application order. Replaying
the path prevents merging orbits. Agreement along every generator prevents
splitting one. No assumption about the table builder or its ordering. -/

namespace Pipeline.Ledger.Symmetry
open TypedTLA

abbrev SelectorTable := Tree (Val × Val × List Swap)

def representative (t : VTree) (rows : SelectorTable) (s : Val) : Val :=
  if t.mem s then
    match rows.lookup Val.cmp s with
    | some (q, _) => q
    | none => s
  else s

def follows (gs : List Swap) (s q : Val) : List Swap → Bool
  | [] => eqBy Val.cmp s q
  | g :: rest => gs.contains g && follows gs (exchange g s) q rest

def selectorCheck (t : VTree) (gs : List Swap) (rows : SelectorTable) : Bool :=
  t.all fun s =>
    match rows.lookup Val.cmp s with
    | none => false
    | some (q, path) =>
      t.mem s && follows gs s q path &&
      gs.all fun g => eqBy Val.cmp q (representative t rows (exchange g s))

variable {M : Model} {t : VTree} {gs : List Swap} {rows : SelectorTable}

private theorem follows_orbit (h : check M t gs = true) {s q : Val} (hs : s ∈ t.toList)
    {path : List Swap} (hp : follows gs s q path = true) : OrbitEquiv (action h) s q := by
  induction path generalizing s with
  | nil =>
    have e := (eqBy_iff Val.cmp_exact).mp hp
    exact e ▸ OrbitEquiv.refl _ s
  | cons g rest ih =>
    simp only [follows, Bool.and_eq_true, List.contains_iff_mem] at hp
    let x : Gen gs := ⟨g, hp.1⟩
    have step : OrbitEquiv (action h) s (exchange g s) :=
      ⟨[x], onCover hs g⟩
    exact step.trans (ih (facts h x s hs).1 hp.2)

/-- The representative function used by the quotient is exactly the checked
lookup on the cover. Both it and the group action fix every other state. -/
theorem checkedSelector (h : check M t gs = true) (ok : selectorCheck t gs rows = true) :
    OrbitQuotient (action h) (representative t rows) := by
  have localFacts (s : Val) :
      OrbitEquiv (action h) s (representative t rows s) ∧
      ∀ g : Gen gs, representative t rows s = representative t rows (move t g.val s) := by
    by_cases hs : s ∈ t.toList
    · have test := VTree.all_sound ok s hs
      cases e : rows.lookup Val.cmp s with
      | none => simp [e] at test
      | some pair =>
        obtain ⟨q,path⟩ := pair
        simp only [e, Bool.and_eq_true, List.all_eq_true] at test
        have key : representative t rows s = q := by
          simp [representative, test.1.1, e]
        rw [key]
        refine ⟨follows_orbit h hs test.1.2, ?_⟩
        intro g
        rw [onCover hs]
        exact (eqBy_iff Val.cmp_exact).mp (test.2 g.val g.property)
    · have outside : t.mem s = false := Bool.eq_false_iff.mpr (fun ht => hs (VTree.mem_sound ht))
      simp [representative, outside, move, memB_iff, hs, OrbitEquiv.refl]
  refine ⟨fun s => (localFacts s).1, ?_⟩
  rintro s _ ⟨w,rfl⟩
  change representative t rows s = representative t rows (word t w s)
  induction w with
  | nil => rfl
  | cons g w ih => exact ih.trans ((localFacts (word t w s)).2 g)

/-- Discharge the selector premise of the safety theorem by finite checks. -/
theorem checkedQuotient (h : check M t gs = true) (ok : selectorCheck t gs rows = true) :
    SafeC M ↔ M.GlobalC ∧ ∀ q,
      QuotientReachable (system M t) (representative t rows) q → M.LocalC q :=
  quotient h (checkedSelector h ok)

end Pipeline.Ledger.Symmetry
