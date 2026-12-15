import Pipeline.Surface.Tr.FragmentFinalGuard

/-! # Experimental F0019 / #248, scoped Boolean formulas in typed initializers -/

namespace Pipeline.Surface.Tr.Fragment.Sorted
open _root_.Surface LocalTail
open Series (Info Parse)
open DualTail (Context Kind)

variable {I K L : Initializers} {ρ : Context} {e : SExpr} {a : Info} {d : Nat}

/-- A successful choice at the old equality layer survives an extension
of its numeric parser. Only the earlier Boolean fallback without scoped blocks needs
numeric independence. The newly admitted blocks need no such premise. -/
theorem pickWith_keep {intEq pair}
    (keep : Preserves (K.number d) (L.number d))
    (ok : pickWith intEq I (K.number d) ρ e = some pair) :
    pickWith intEq I (L.number d) ρ e = some pair := by
  unfold pickWith at ok ⊢
  split at ok
  · rename_i found
    rw [comparison_pick_of (J := I) (fun hit => hit) keep found]
    exact ok
  · rename_i miss
    split at ok <;> try contradiction
    obtain ⟨_,run,rfl⟩ := Option.map_eq_some_iff.mp ok
    obtain ⟨_,tree,_⟩ := logicWith_sound run
    have same := tree.numbers (I := L) (J := K) (d := d)
    have choice : choose (L.number d) ρ e = choose (K.number d) ρ e := by
      unfold choose
      split <;> first | rfl | rw [same]
    unfold pickComparison pickFormula at miss ⊢
    rw [choice,miss]
    split <;> try contradiction
    exact ok

/-- The incoming context is shared. Only a missed initializer tries
the scoped Boolean parser. A successful numeric block stays numeric. -/
def Initializers.withFlags (I J : Initializers) : Initializers where
  pick num ρ e :=
    match I.pick num ρ e with
    | some pair => some pair
    | none => (J.scopedFlag ρ e).map (Prod.mk .flag)
  sound := by
    intro num ρ e j a nums ok
    split at ok
    · cases ok
      exact I.sound nums (by assumption)
    · obtain ⟨_,run,eq⟩ := Option.map_eq_some_iff.mp ok
      cases eq
      exact Initializers.scopedFlag_sound run

/-- Decrease only when entering another scoped Boolean initializer.
Siblings share the full allowance. Numeric nesting retains its own depth. -/
def Initializers.flagLayers (I : Initializers) : Nat → Initializers
  | 0 => I
  | n+1 => I.withFlags (I.flagLayers n)

def bindings := equalities.flagLayers 16

theorem binding_pick {J : Initializers} {pair}
    (keep : Preserves (K.number d) (L.number d))
    (ok : (equalityLayer I).pick (K.number d) ρ e = some pair) :
    ((equalityLayer I).withFlags J).pick (L.number d) ρ e = some pair := by
  have stable := pickWith_keep (intEq := true) (I := I) keep ok
  change (equalityLayer I).pick (L.number d) ρ e = some pair at stable
  simp only [Initializers.withFlags,stable]

theorem binding_number (d : Nat) : Preserves (equalities.number d) (bindings.number d) :=
  number_of (I := equalityLayer (equalityLayers 15)) (J := equalities.withFlags (equalities.flagLayers 15))
    (fun keep => binding_pick (I := equalityLayers 15) (J := equalities.flagLayers 15) keep) d

/-- The tail may itself contain a block using the new initializer policy.
Keep the earlier direct result when both policies recognize a tail. -/
def bindingTail : Parse := fun ρ e =>
  match equalities.scopedFlag ρ e with
  | some a => some a
  | none => bindings.scopedFlag ρ e

theorem bindingTail_sound (ok : bindingTail ρ e = some a) : Value .flag ρ e a := by
  unfold bindingTail at ok
  split at ok
  · cases ok
    exact Initializers.scopedFlag_sound (I := equalities) (by assumption)
  · exact Initializers.scopedFlag_sound ok

def bindingScanner : Series.Scanner :=
  bindings.scanWith bindingTail (fun _ _ => bindingTail_sound)

theorem binding_inspect (ok : equalities.scopedScanner.inspect e = some a) :
    bindingScanner.inspect e = some a := by
  refine inspectWith_of (I := equalities) (J := bindings) (l := equalities.scopedFlag)
    (r := bindingTail) (binding_pick (I := equalityLayers 15) (J := equalities.flagLayers 15)
      (binding_number 16)) ?_ ok
  intro ρ e a hit
  rw [bindingTail,hit]

theorem binding_analysis {ss sp w} (ok : equalities.scopedScanner.analyze sp ss = some w) :
    bindingScanner.analyze sp ss = some w ∧ bindingScanner.budget ss = equalities.scopedScanner.budget ss :=
  analysis_of (F := equalities.scopedScanner) (G := bindingScanner) binding_inspect ok

theorem binding_coverage {g : Graph} (old : equalities.scopedScanner.family.Coverage g) :
    bindingScanner.family.Coverage g :=
  coverage_of (F := equalities.scopedScanner) (G := bindingScanner) binding_inspect old

end Pipeline.Surface.Tr.Fragment.Sorted
