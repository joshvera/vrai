import Pipeline.Surface.Tr.Preservation.OrderedNumbers

/-! # Experimental #249, strict comparisons before ordered returns

Classify only Boolean literals and strict comparisons of lexical integer
trees. Refuse unsupported syntax even when a prior guard would disable it.
-/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Ordered
open _root_.Surface TypedTLA
open Pipeline.IR (lowerE recsE RecTable selfScope)

/-- Record the first overflowing operand of the comparison. -/
def compareInt (x y : Int) : Except Int Bool :=
  if i64 x then
    if i64 y then .ok (decide (x < y)) else .error y
  else .error x

def test : SExpr → Option (Except Int Bool)
  | .mk (.bool b) _ => some (.ok b)
  | .mk (.binary .lt l r) _ => do
    return compareInt (← arithmetic l) (← arithmetic r)
  | _ => none

def testIn (xs : Store) : SExpr → Option (Except Int Bool)
  | .mk (.bool b) _ => some (.ok b)
  | .mk (.binary .lt l r) _ => do
    return compareInt (← compute xs l) (← compute xs r)
  | _ => none

def testAt (key : String) (input : Option Int) (xs : Store) : SExpr → Option (Except Int Bool)
  | .mk (.bool b) _ => some (.ok b)
  | .mk (.binary .lt l r) _ => do
    return compareInt (← computeAt key input xs l) (← computeAt key input xs r)
  | _ => none

theorem test_none (key : String) (xs : Store) (e : SExpr) :
    testAt key none xs e = testIn xs e := by
  unfold testAt testIn
  split <;> simp_all [compute_none]

theorem test_empty (e : SExpr) : testIn [] e = test e := by
  unfold testIn test
  split <;> simp_all [compute_empty]

def typedTest : Except Int Bool → EvalRes
  | .ok b => .ok (.bool b)
  | .error _ => .err

def irTest : Except Int Bool → SpockIR.M SpockIR.Val
  | .ok b => .ok (.bool b)
  | .error i => .error (overflow i)

private theorem scalar_no_recs {id cx key Δ flags ty d k e t} (num : ScalarAt id key cx Δ flags ty d k e t) :
    recsE t.e = [] := by
  induction num with
  | negative => unfold negIntLit; split <;> rfl
  | op _ add _ _ _ _ l r =>
    cases add <;> simp [Tm.add,Tm.sub,recsE,l,r]
  | group _ _ _ ih => exact ih
  | bindFlag _ _ _ _ _ _ l r | bindInt _ _ _ _ _ _ l r =>
    simp [Tm.letIn,recsE,l,r]
  | lt _ _ _ _ _ l r => simp [Tm.lt,recsE,l,r]
  | conj _ _ _ _ _ l r => simp [Tm.and,recsE,l,r]
  | equal _ _ _ _ _ l r | intEq _ _ _ _ _ l r => simp [Tm.eq,recsE,l,r]
  | neg _ _ ih => simp [Tm.not,recsE,ih]
  | _ => rfl

theorem no_recs {id cx key Δ d k e t} (num : Number id cx key Δ d k e t) :
    recsE t.e = [] := scalar_no_recs num

private theorem checked_lt (x y : Int) :
    (do SpockIR.binaryVals .lt (← SpockIR.chk x) (← SpockIR.chk y)) = irTest (compareInt x y) := by
  cases ex : i64 x <;> cases ey : i64 y <;>
    simp only [compareInt,checked_ir x,checked_ir y,ex,ey,Bool.false_eq_true,↓reduceIte] <;> rfl

/-- In particular a false comparison returns a Boolean. An error on
either side carries the exact failing integer to the IR evaluator. -/
theorem lower_test_at {id cx key Δ d k e t g} (guard : Guard id cx key Δ d k e t)
    {xs σ input} (slots : Slots cx xs σ) (slot : SelfSlot input σ)
    (shape : testAt key input xs e = some g) (N : Nat) (T : RecTable) :
    (∀ i, g = .error i → i64 i = false) ∧ recsE t.e = [] ∧
    (∀ η, Values cx xs η → SelfValue input η → evalM elabCfg .empty η t.e = typedTest g) ∧
    ∃ x, lowerE N T [] σ t.e = some x ∧ ∀ n, d ≤ n → ∀ c fuel env,
      Stored cx xs σ env → SelfStored input env →
      SpockIR.evalF n c fuel env x = irTest g := by
  cases guard with
  | conj | group | neg | equal | intEq | flagRead | bindFlag | bindInt => contradiction
  | flag sp b =>
    simp only [testAt,Option.some.injEq] at shape
    subst g
    refine ⟨fun _ eq => (by cases eq), rfl, fun _ _ _ => rfl, Pipeline.IR.mk (.bool b), rfl, ?_⟩
    rintro (_|n) h c fuel env stored recv
    · omega
    · rw [Pipeline.IR.mk, SpockIR.evalF]; rfl
  | @lt _ _ _ d k l r a b sp left right _ _ =>
    simp [testAt,Option.bind_eq_some_iff] at shape
    obtain ⟨x,hx,y,hy,rfl⟩ := shape
    obtain ⟨tx,u,lu,eu⟩ := lower_at left slots slot hx N T
    obtain ⟨ty,v,lv,ev⟩ := lower_at right slots slot hy N T
    refine ⟨?_, ?_, ?_, Pipeline.IR.mk (.binary .lt u v), ?_, ?_⟩
    · intro i eq
      cases ex : i64 x <;> cases ey : i64 y <;>
        simp [compareInt,ex,ey] at eq <;> subst i <;> assumption
    · simp [Tm.lt,recsE,no_recs left,no_recs right]
    · intro η values recv
      have checked (i : Int) : elabCfg.ints.chk i = if i64 i then .ok (.int i) else .err := rfl
      cases ex : i64 x <;> cases ey : i64 y <;>
        simp [Tm.lt,evalM,tx _ values recv,ty _ values recv,checked,compareInt,typedTest,ex,ey]
    · simp only [Tm.lt,lowerE,lu,lv]; rfl
    · rintro (_|n) h c fuel env stored recv
      · omega
      have bound : d ≤ n := Nat.le_of_succ_le_succ h
      simp only [Pipeline.IR.mk, SpockIR.evalF,eu n bound _ _ _ stored recv,ev n bound _ _ _ stored recv]
      exact checked_lt x y

theorem lower_test {id cx key Δ d k e t g} (guard : Guard id cx key Δ d k e t)
    {xs σ} (slots : Slots cx xs σ)
    (shape : testIn xs e = some g) (N : Nat) (T : RecTable) :
    (∀ i, g = .error i → i64 i = false) ∧ recsE t.e = [] ∧
    (∀ η, Values cx xs η → evalM elabCfg .empty η t.e = typedTest g) ∧
    ∃ x, lowerE N T [] σ t.e = some x ∧ ∀ n, d ≤ n → ∀ c fuel env,
      Stored cx xs σ env →
      SpockIR.evalF n c fuel env x = irTest g := by
  rw [← test_none key] at shape
  obtain ⟨bad,closed,ev,u,lower,run⟩ := lower_test_at guard slots (by simp [SelfSlot]) shape N T
  exact ⟨bad,closed,fun η v => ev η v (by simp [SelfValue]),u,lower,
    fun n h c f env st => run n h c f env st (by simp [SelfStored])⟩

theorem lower_guard {id cx key Δ d k e t g} (guard : Guard id cx key Δ d k e t)
    (shape : test e = some g) (N : Nat) (T : RecTable) :
    (∀ i, g = .error i → i64 i = false) ∧ recsE t.e = [] ∧
    (∀ η, evalM elabCfg .empty η t.e = typedTest g) ∧
    ∃ x, lowerE N T [] selfScope t.e = some x ∧ ∀ n, d ≤ n → ∀ c fuel env,
      SpockIR.evalF n c fuel env x = irTest g := by
  rw [← test_empty] at shape
  obtain ⟨bad,closed,ev,u,lower,run⟩ := lower_test guard (σ := selfScope) (by simp [Slots]) shape N T
  exact ⟨bad,closed,fun η => ev η (by simp [Values]),u,lower,
    fun n h c f env => run n h c f env (by simp [Stored])⟩

end Pipeline.Surface.Tr.Fragment.Preservation.Ordered
