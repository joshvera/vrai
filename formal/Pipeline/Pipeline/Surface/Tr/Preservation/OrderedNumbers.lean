import Pipeline.Surface.Tr.Preservation.Actions
import Pipeline.IR.Model

/-! # Experimental #249, lowering closed arithmetic in a return

A label in range is the returned integer. An out-of-range label is the
first overflowing intermediate, in evaluation order. Compute these labels
from syntax before looking at the checker, translator or IR.
-/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Ordered
open _root_.Surface TypedTLA
open Pipeline.IR (lowerE RecTable selfScope)

def combineInt (add : Bool) (x y : Int) : Int :=
  if i64 x then
    if i64 y then (if add then x + y else x - y) else y
  else x

def arithmetic : SExpr → Option Int
  | .mk (.int n) _ => some n
  | .mk (.binary op l r) _ => do
    let add ← match op with
      | .add => some true
      | .sub => some false
      | _ => none
    return combineInt add (← arithmetic l) (← arithmetic r)
  | _ => none

def overflow (i : Int) : SpockIR.Err := .undefined s!"integer overflow: {i}"

theorem checked_ir (i : Int) :
    SpockIR.chk i = if i64 i then .ok (.int i) else .error (overflow i) := by
  have outside : (decide (i < SpockIR.i64min) || decide (i > SpockIR.i64max)) = !(i64 i) := by
    apply Bool.eq_iff_iff.mpr
    simp [i64, SpockIR.i64min, SpockIR.i64max]
    exact or_congr decide_eq_true_iff Iff.rfl
  unfold SpockIR.chk
  rw [outside]
  cases i64 i <;> rfl

private theorem checked_bin (add : Bool) (x y : Int) :
    (do SpockIR.binaryVals (if add then .add else .sub) (← SpockIR.chk x) (← SpockIR.chk y)) =
      SpockIR.chk (combineInt add x y) := by
  cases add <;> cases ex : i64 x <;> cases ey : i64 y <;>
    simp only [combineInt,checked_ir x,checked_ir y,ex,ey,Bool.false_eq_true,↓reduceIte] <;> rfl

private theorem checked_typed (i : Int) :
    elabCfg.ints.chk i = if i64 i then .ok (.int i) else .err := rfl

/-- The source fuel already bounds the IR expression depth. No successful
IR evaluation or absence of overflow is assumed. -/
theorem lower_number {id cx key Δ d k e t i} (num : Number id cx key Δ d k e t)
    (shape : arithmetic e = some i) (N : Nat) (T : RecTable) :
    (∀ η, evalM elabCfg .empty η t.e = elabCfg.ints.chk i) ∧
    ∃ x, lowerE N T [] selfScope t.e = some x ∧ ∀ n, d ≤ n → ∀ c fuel env,
      SpockIR.evalF n c fuel env x = SpockIR.chk i := by
  induction num generalizing i with
  | lit j =>
    simp only [arithmetic, Option.some.injEq] at shape
    subst i
    refine ⟨fun _ => rfl, Pipeline.IR.mk (.int j), rfl, ?_⟩
    rintro (_|n) h c fuel env
    · omega
    · rw [Pipeline.IR.mk, SpockIR.evalF]
  | negative | read | field => simp [arithmetic] at shape
  | @op d k l r a b sp add _ _ _ _ left right =>
    have parts : ∃ x y, arithmetic l = some x ∧ arithmetic r = some y ∧ combineInt add x y = i := by
      cases add <;> simp [arithmetic,Option.bind_eq_some_iff] at shape <;>
        obtain ⟨x,hx,y,hy,eq⟩ := shape <;> exact ⟨x,y,hx,hy,eq⟩
    obtain ⟨x,y,hx,hy,rfl⟩ := parts
    obtain ⟨tx,u,lu,eu⟩ := left hx
    obtain ⟨ty,v,lv,ev⟩ := right hy
    constructor
    · intro η
      cases add <;> cases ex : i64 x <;> cases ey : i64 y <;>
        simp [Tm.add,Tm.sub,evalM,tx,ty,combineInt,checked_typed,ex,ey]
    · refine ⟨Pipeline.IR.mk (.binary (if add then .add else .sub) u v), ?_, ?_⟩
      · cases add <;> simp only [Bool.false_eq_true, ↓reduceIte,Tm.add,Tm.sub,lowerE,lu,lv] <;> rfl
      rintro (_|n) h c fuel env
      · omega
      have bound : d ≤ n := Nat.le_of_succ_le_succ h
      cases add <;> simp only [Bool.false_eq_true, ↓reduceIte, Pipeline.IR.mk, SpockIR.evalF,
        eu n bound, ev n bound]
      · exact checked_bin false x y
      · exact checked_bin true x y

end Pipeline.Surface.Tr.Fragment.Preservation.Ordered
