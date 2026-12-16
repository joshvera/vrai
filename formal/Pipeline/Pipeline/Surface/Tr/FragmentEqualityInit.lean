import Pipeline.Surface.Tr.FragmentLogicInit

/-! # Experimental F0019 / #248, preservation when enabling integer equality -/

namespace Pipeline.Surface.Tr.Fragment.Sorted
open _root_.Surface LocalTail
open Series (Info Parse)
open DualTail (Context)

variable {I J : Initializers} {ρ : Context} {e : SExpr} {a : Info} {d : Nat}

def equalityLayer (I : Initializers) : Initializers :=
  ⟨pickWith true I,fun nums ok => pickWith_sound nums ok⟩

def equalityLayers : Nat → Initializers
  | 0 => formulas
  | n+1 => equalityLayer (equalityLayers n)

def equalities := equalityLayers 16

/-- Every previously successful equality has two Boolean children.
Preserving both means the integer fallback cannot change their order. -/
theorem logic_preserved (sub : Preserves (I.number 15) (J.number 15)) :
    Preserves (logicWith false I d) (logicWith true J d) := by
  unfold logicWith
  induction d with
  | zero => intro _ _ _ ok; contradiction
  | succ d ih =>
    intro ρ e a ok
    rw [logicAt] at ok ⊢
    dsimp only at ok ⊢
    split at ok
    · simp only [numericPair,Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at ok
      obtain ⟨_,l,_,r,rfl⟩ := ok
      simp only [numericPair,sub l,sub r,Option.bind_eq_bind,Option.bind_some,pure]
    · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at ok
      obtain ⟨_,run,rfl⟩ := ok
      simp only [ih run,Option.bind_eq_bind,Option.bind_some,pure]
    · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at ok
      obtain ⟨_,run,rfl⟩ := ok
      simp only [ih run,Option.bind_eq_bind,Option.bind_some,pure]
    · contradiction
    · split at ok <;> try contradiction
      rename_i l r
      rw [ih l,ih r]
      exact ok
    · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at ok
      obtain ⟨_,l,_,r,rfl⟩ := ok
      simp only [ih l,ih r,Option.bind_eq_bind,Option.bind_some,pure]
    · exact ok

/-- A successful Boolean fallback cannot acquire an earlier numeric
choice. Its only numeric-parser descent is through empty groups. -/
theorem Logic.numbers {w f n i} (tree : Logic ρ e w f n i) :
    I.number d ρ e = J.number d ρ e := by
  induction tree generalizing d with
  | base a => exact formula_numbers a
  | group _ _ _ ih =>
    cases d with
    | zero => rfl
    | succ d => simp only [Initializers.number,Initializers.walk,ih (d := d)]
  | scopedBlock => contradiction
  | _ => cases d <;> rfl

theorem equality_pick {pair}
    (sub : Preserves (I.number 15) (J.number 15))
    (keep : Preserves ((logicalLayer I).number d) ((equalityLayer J).number d))
    (ok : (logicalLayer I).pick ((logicalLayer I).number d) ρ e = some pair) :
    (equalityLayer J).pick ((equalityLayer J).number d) ρ e = some pair := by
  change pickWith false _ _ _ _ = _ at ok
  change pickWith true _ _ _ _ = _
  unfold pickWith at ok ⊢
  split at ok
  · rename_i found
    rw [comparison_pick_of sub keep found]
    exact ok
  · rename_i miss
    split at ok <;> try contradiction
    rename_i other
    obtain ⟨_,run,rfl⟩ := Option.map_eq_some_iff.mp ok
    obtain ⟨_,tree,_⟩ := logicWith_sound run
    have same := tree.numbers (I := equalityLayer J) (J := logicalLayer I) (d := d)
    have choice : choose ((equalityLayer J).number d) ρ e = choose ((logicalLayer I).number d) ρ e := by
      unfold choose
      split <;> first | rfl | rw [same]
    have test : comparisonInit J ρ e = comparisonInit I ρ e := by
      unfold comparisonInit
      split <;> first | rfl | exact False.elim (other _ _ _ rfl)
    unfold pickComparison pickFormula at miss ⊢
    rw [choice,test,miss]
    split <;> try contradiction
    rw [logic_preserved sub run]; rfl

theorem equality_number (n : Nat) :
    Preserves ((logicalLayers n).number d) ((equalityLayers n).number d) := by
  induction n generalizing d with
  | zero => exact fun ok => ok
  | succ n ih =>
    exact number_of (I := logicalLayer (logicalLayers n)) (J := equalityLayer (equalityLayers n))
      (fun keep => equality_pick ih keep) d

theorem equality_inspect (ok : logical.scanner.inspect e = some a) :
    equalities.scanner.inspect e = some a :=
  inspect_of (I := logicalLayer (logicalLayers 15)) (J := equalityLayer (equalityLayers 15))
    (fun keep => equality_pick (equality_number 15) keep) ok

theorem equality_analysis {ss sp w} (ok : logical.scanner.analyze sp ss = some w) :
    equalities.scanner.analyze sp ss = some w ∧ equalities.scanner.budget ss = logical.scanner.budget ss :=
  analysis_of (F := logical.scanner) (G := equalities.scanner) equality_inspect ok

theorem equality_coverage {g : Graph} (old : logical.scanner.family.Coverage g) :
    equalities.scanner.family.Coverage g :=
  coverage_of (F := logical.scanner) (G := equalities.scanner) equality_inspect old

end Pipeline.Surface.Tr.Fragment.Sorted
