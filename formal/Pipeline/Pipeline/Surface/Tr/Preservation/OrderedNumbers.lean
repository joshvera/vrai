import Pipeline.Surface.Tr.Preservation.OrderFrame

/-! # Experimental #249, lowering integer expressions with local reads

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

def compute (xs : Store) : SExpr → Option Int
  | .mk (.int n) _ => some n
  | .mk (.binary op l r) _ => do
    let add ← match op with
      | .add => some true
      | .sub => some false
      | _ => none
    return combineInt add (← compute xs l) (← compute xs r)
  | .mk (.path ⟨[x],_⟩) _ => xs.lookup x.text
  | _ => none

/-- A bare name still reads the lexical stack. Only an explicit
projection with the declared field name can use the receiver. -/
def computeAt (key : String) (input : Option Int) (xs : Store) : SExpr → Option Int
  | .mk (.int n) _ => some n
  | .mk (.binary op l r) _ => do
    let add ← match op with
      | .add => some true
      | .sub => some false
      | _ => none
    return combineInt add (← computeAt key input xs l) (← computeAt key input xs r)
  | .mk (.path ⟨[x],_⟩) _ => xs.lookup x.text
  | .mk (.field (.mk .selfValue _) x) _ => if x.text = key then input else none
  | _ => none

theorem compute_none (key : String) (xs : Store) (e : SExpr) :
    computeAt key none xs e = compute xs e := by
  fun_induction computeAt key none xs e <;> simp_all +zetaDelta [compute]

theorem compute_empty (e : SExpr) : compute [] e = arithmetic e := by
  fun_induction compute [] e <;> simp_all +zetaDelta [arithmetic]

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
theorem lower_at {id cx key Δ d k e t i} (num : Number id cx key Δ d k e t)
    {xs σ input} (slots : Slots cx xs σ) (slot : SelfSlot input σ)
    (shape : computeAt key input xs e = some i) (N : Nat) (T : RecTable) :
    (∀ η, Values cx xs η → SelfValue input η → evalM elabCfg .empty η t.e = elabCfg.ints.chk i) ∧
    ∃ x, lowerE N T [] σ t.e = some x ∧ ∀ n, d ≤ n → ∀ c fuel env,
      Stored cx xs σ env → SelfStored input env →
      SpockIR.evalF n c fuel env x = SpockIR.chk i := by
  induction d using Nat.strongRecOn generalizing k e i t with
  | ind depth ih =>
    cases num with
    | group | bindFlag | bindInt => contradiction
    | lit j =>
      simp only [computeAt, Option.some.injEq] at shape
      subst i
      refine ⟨fun _ _ _ => rfl, Pipeline.IR.mk (.int j), rfl, ?_⟩
      rintro (_|n) h c fuel env stored recv
      · omega
      · rw [Pipeline.IR.mk, SpockIR.evalF]
    | @read _ _ _ d k p sp x _ _ typed =>
      simp only [computeAt] at shape
      obtain ⟨l,hit⟩ := slots _ _ shape
      refine ⟨?_, Pipeline.IR.mk (.local_ l), ?_, ?_⟩
      · intro η values recv
        obtain ⟨ok,bound⟩ := values _ _ shape
        simp [varTerm,evalM,bound,checked_typed,ok]
      · simp [varTerm,lowerE,hit]
      · rintro (_|n) h c fuel env stored recv
        · omega
        obtain ⟨ok,bound⟩ := stored _ _ _ shape hit
        simp [Pipeline.IR.mk,SpockIR.evalF,bound,checked_ir,ok]
        rfl
    | field x name =>
      simp only [computeAt,name,↓reduceIte] at shape
      have hit := slot i shape
      refine ⟨?_, Pipeline.IR.mk (.local_ 0), ?_, ?_⟩
      · intro η _ recv
        obtain ⟨ok,bound⟩ := recv i shape
        simp [varTerm,evalM,bound,checked_typed,ok]
      · simp [varTerm,lowerE,hit]
      · rintro (_|n) h c fuel env _ recv
        · omega
        obtain ⟨ok,bound⟩ := recv i shape
        simp [Pipeline.IR.mk,SpockIR.evalF,bound,checked_ir,ok]
        rfl
    | negative => simp [computeAt] at shape
    | @op _ _ _ d k l r a b sp add left right _ _ =>
      have parts : ∃ x y, computeAt key input xs l = some x ∧
          computeAt key input xs r = some y ∧ combineInt add x y = i := by
        cases add <;> simp [computeAt,Option.bind_eq_some_iff] at shape <;>
          obtain ⟨x,hx,y,hy,eq⟩ := shape <;> exact ⟨x,y,hx,hy,eq⟩
      obtain ⟨x,y,hx,hy,rfl⟩ := parts
      obtain ⟨tx,u,lu,eu⟩ := ih d (by omega) left hx
      obtain ⟨ty,v,lv,ev⟩ := ih d (by omega) right hy
      constructor
      · intro η values recv
        cases add <;> cases ex : i64 x <;> cases ey : i64 y <;>
          simp [Tm.add,Tm.sub,evalM,tx _ values recv,ty _ values recv,combineInt,checked_typed,ex,ey]
      · refine ⟨Pipeline.IR.mk (.binary (if add then .add else .sub) u v), ?_, ?_⟩
        · cases add <;> simp only [Bool.false_eq_true, ↓reduceIte,Tm.add,Tm.sub,lowerE,lu,lv] <;> rfl
        rintro (_|n) h c fuel env stored recv
        · omega
        have bound : d ≤ n := Nat.le_of_succ_le_succ h
        cases add <;> simp only [Bool.false_eq_true, ↓reduceIte, Pipeline.IR.mk, SpockIR.evalF,
          eu n bound _ _ _ stored recv, ev n bound _ _ _ stored recv]
        · exact checked_bin false x y
        · exact checked_bin true x y

theorem lower_in {id cx key Δ d k e t i} (num : Number id cx key Δ d k e t)
    {xs σ} (slots : Slots cx xs σ)
    (shape : compute xs e = some i) (N : Nat) (T : RecTable) :
    (∀ η, Values cx xs η → evalM elabCfg .empty η t.e = elabCfg.ints.chk i) ∧
    ∃ x, lowerE N T [] σ t.e = some x ∧ ∀ n, d ≤ n → ∀ c fuel env,
      Stored cx xs σ env →
      SpockIR.evalF n c fuel env x = SpockIR.chk i := by
  rw [← compute_none key] at shape
  obtain ⟨ev,u,lower,run⟩ := lower_at num slots (by simp [SelfSlot]) shape N T
  exact ⟨fun η v => ev η v (by simp [SelfValue]),u,lower,
    fun n h c f env st => run n h c f env st (by simp [SelfStored])⟩

theorem lower_number {id cx key Δ d k e t i} (num : Number id cx key Δ d k e t)
    (shape : arithmetic e = some i) (N : Nat) (T : RecTable) :
    (∀ η, evalM elabCfg .empty η t.e = elabCfg.ints.chk i) ∧
    ∃ x, lowerE N T [] selfScope t.e = some x ∧ ∀ n, d ≤ n → ∀ c fuel env,
      SpockIR.evalF n c fuel env x = SpockIR.chk i := by
  rw [← compute_empty] at shape
  obtain ⟨ev,u,lower,run⟩ := lower_in num (σ := selfScope) (by simp [Slots]) shape N T
  exact ⟨fun η => ev η (by simp [Values]),u,lower,
    fun n h c f env => run n h c f env (by simp [Stored])⟩

end Pipeline.Surface.Tr.Fragment.Preservation.Ordered
