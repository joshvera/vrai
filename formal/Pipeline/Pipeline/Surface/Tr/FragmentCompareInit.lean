import Pipeline.Surface.Tr.FragmentFormulaExtension

/-! # Experimental F0019 / #248, less-than initializers at any block level -/

namespace Pipeline.Surface.Tr.Fragment.Sorted
open _root_.Surface LocalTail
open Series (Info Parse test)
open DualTail (Context Kind)

variable {I J : Initializers} {ρ : Context} {e : SExpr} {a : Info} {d : Nat}

/-- A comparison starts in the initializer's incoming environment. Each
operand may itself contain blocks using the preceding policy. -/
def comparisonInit (I : Initializers) : Parse := fun ρ e => match e with
  | .mk (.binary .lt l r) sp => do
    return test sp l r (← I.number 15 ρ l) (← I.number 15 ρ r)
  | _ => none

-- The range proof in number_sound specializes a universally quantified
-- trace. These indices witness inhabitation only. Numeric quantifies
-- afresh over every actual schema and header for execution and translation.
theorem operand15 {x b} (run : I.number 15 ρ x = some b) : Numeric 15 ρ x b :=
  Initializers.number_sound (s := ⟨"",[],[]⟩) (h := (none,Witness.step "x")) (by decide) run

theorem comparisonInit_sound (ok : comparisonInit I ρ e = some a) : Value .flag ρ e a := by
  unfold comparisonInit at ok
  split at ok <;> try contradiction
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at ok
  obtain ⟨_,l,_,r,rfl⟩ := ok
  exact lessThan _ (operand15 l) (operand15 r)

def pickComparison (I : Initializers) (num : Parse) (ρ : Context) (e : SExpr) : Option (Kind × Info) :=
  match pickFormula num ρ e with
  | some u => some u
  | none => (comparisonInit I ρ e).map (Prod.mk .flag)

theorem pickComparison_sound {num : Parse} {j}
    (nums : ∀ {σ x b}, num σ x = some b → Value .num σ x b)
    (ok : pickComparison I num ρ e = some (j,a)) : Value j ρ e a := by
  unfold pickComparison at ok
  split at ok
  · rename_i run
    cases ok
    exact pickFormula_sound nums run
  · obtain ⟨_,run,eq⟩ := Option.map_eq_some_iff.mp ok
    cases eq
    exact comparisonInit_sound run

def layer (I : Initializers) : Initializers :=
  ⟨pickComparison I,fun nums ok => pickComparison_sound nums ok⟩

/-- Decrement only across a comparison initializer into its operands,
never between siblings. The source depth cap bounds such nesting. -/
def layers : Nat → Initializers
  | 0 => formulas
  | n+1 => layer (layers n)

def comparisons := layers 16

/-- A formula fallback cannot turn into a new numeric choice. Its only
possible blocks are empty, so the initializer policy is never queried. -/
theorem formula_numbers {w f n} (tree : LinkTail.Formula (ρ .flag) e w f n) :
    I.number d ρ e = J.number d ρ e := by
  induction tree generalizing d with
  | group _ _ _ ih =>
    cases d with
    | zero => rfl
    | succ d =>
      simp only [Initializers.number,Initializers.walk,ih (d := d)]
  | path | lit | neg | equal | conj => cases d <;> rfl

theorem formula_pick_of {pair}
    (keep : Preserves (I.number d) (J.number d))
    (ok : pickFormula (I.number d) ρ e = some pair) :
    pickFormula (J.number d) ρ e = some pair := by
  unfold pickFormula at ok
  split at ok
  · rename_i hit
    cases ok
    exact keep_pick keep hit
  · rename_i miss
    obtain ⟨_,run,rfl⟩ := Option.map_eq_some_iff.mp ok
    have same := formula_numbers (I := I) (J := J) (d := d) (formula_sound run).1
    have eq : choose (J.number d) ρ e = choose (I.number d) ρ e := by
      unfold choose
      split <;> first | rfl | rw [same]
    rw [pickFormula,eq,miss,run]
    rfl

theorem formula_pick_kept {pair}
    (keep : Preserves (formulas.number d) (J.number d))
    (ok : formulas.pick (formulas.number d) ρ e = some pair) :
    pickFormula (J.number d) ρ e = some pair :=
  formula_pick_of (I := formulas) keep ok

theorem layer_pick_kept {pair}
    (keep : Preserves (formulas.number d) ((layer I).number d))
    (ok : formulas.pick (formulas.number d) ρ e = some pair) :
    (layer I).pick ((layer I).number d) ρ e = some pair := by
  change pickComparison _ _ _ _ = _
  rw [pickComparison,formula_pick_kept keep ok]

theorem comparison_inspect (ok : formulas.scanner.inspect e = some a) :
    comparisons.scanner.inspect e = some a :=
  inspect_of (I := formulas) (J := layer (layers 15)) (fun keep => layer_pick_kept keep) ok

theorem comparison_analysis {ss sp w} (ok : formulas.scanner.analyze sp ss = some w) :
    comparisons.scanner.analyze sp ss = some w ∧ comparisons.scanner.budget ss = formulas.scanner.budget ss :=
  analysis_of (F := formulas.scanner) (G := comparisons.scanner) comparison_inspect ok

theorem comparison_coverage {g : Graph} (old : formulas.scanner.family.Coverage g) :
    comparisons.scanner.family.Coverage g :=
  coverage_of (F := formulas.scanner) (G := comparisons.scanner) comparison_inspect old

end Pipeline.Surface.Tr.Fragment.Sorted
