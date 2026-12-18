import Pipeline.Surface.Tr.Whole.Records.BodyLayoutBuild
import Pipeline.Surface.Tr.Whole.Records.BodyRecords
import Pipeline.Surface.Tr.Whole.Records.BodyExpr

/-! F0019, #440. The expression family supplies the two reached
children of a range. The type induction constructs and applies the
generated state predicate, including under collection binders. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface TypedTLA
open Front (CTy lay layDepth)
open BodyLimits (ScanCx RequestRoots boundVisit stateScope bounds)

variable {c : ScanCx} {s : Span} {depth n : Nat} {root : CTy} {lo hi : String}
  {st : Check.St} {rs : RequestRoots st}

/-- The scanner restores the saved annotation context. The expression
itself runs without source locals or a receiver. Its target environment
may already contain the keys or payloads of enclosing types. -/
def ForEndpoints (c : ScanCx) (depth : Nat) (root : CTy) (P : ScanCx → SExpr → Prop) : Prop :=
  ∀ {n lo hi key e u adjust}, Path c depth root (n+1) (.range lo hi) →
    key ∈ [lo,hi] → c.st.boundExprs.get? key = some (e,u,adjust) →
    boundVisit (endpoint c key u) (1000-2) e = .ok () →
    P (endpoint c key u) e

def IntLiteral (a : ScanCx) (e : SExpr) : Prop :=
  ∃ i sp, e = .mk (.int i) sp ∧ a.wantAtRec a.unit sp = none ∧ a.tyAtRec a.unit sp = some .int

def Value (a : ScanCx) (e : SExpr) : Prop :=
  ∀ Γ, BodyExpr.Ready (1000-2) .empty Γ { a.toCx with locals := [], self := none } e .int

theorem IntLiteral.value {a : ScanCx} {e : SExpr} (h : IntLiteral a e) : Value a e := by
  obtain ⟨i,sp,rfl,plain,typed⟩ := h
  let cx := { a.toCx with locals := [], self := none }
  have bits : bvAt cx sp = none := by
    change cx.tyAtRec cx.unit sp = some .int at typed
    rw [bvAt,typed]
    rfl
  intro Γ
  have lit := BodyExpr.intValue (Φ := .empty) (Γ := Γ) (cx := cx) (k := 997) i plain bits
  exact ⟨⟨_,lit⟩,⟨_,BodyExpr.intAt lit⟩⟩

/-- Only endpoint expressions beyond the proved literal case need an
expression-family result. A range-free state has no such obligations. -/
def Remaining (c : ScanCx) (depth : Nat) (root : CTy) : Prop :=
  ForEndpoints c depth root fun a e => ¬ IntLiteral a e → Value a e

theorem Remaining.values (h : Remaining c depth root) : ForEndpoints c depth root Value := by
  intro n lo hi key e u adjust path side found seen
  by_cases lit : IntLiteral (endpoint c key u) e
  · exact lit.value
  · exact h path side found seen lit

theorem literals (h : ForEndpoints c depth root IntLiteral) : Remaining c depth root :=
  fun path side found seen other => False.elim (other (h path side found seen))

theorem Path.term (path : Path c depth root (n+1) (.range lo hi))
    (scan : bounds boundVisit c s depth root = .ok ())
    (values : ForEndpoints c depth root Value) {key : String} (side : key ∈ [lo,hi]) (Γ : TyEnv) :
    ∃ a adjust, trBound 1000 .empty Γ c key = .ok (a,adjust) := by
  obtain ⟨e,u,adjust,recorded,visited⟩ := path.bound scan side
  obtain ⟨a,child⟩ := (values path side recorded visited Γ).2
  exact ⟨a,adjust,BodyRecords.boundChild (k := 999) recorded child⟩

theorem Path.range (path : Path c depth root (n+1) (.range lo hi))
    (scan : bounds boundVisit c s depth root = .ok ())
    (values : ForEndpoints c depth root Value) : Builds c (n+1) (.range lo hi) := by
  intro τ layout v
  cases layout
  let p : Test := fun Γ => do
    let (l,_) ← trBound 1000 .empty Γ c lo
    let (h,excl) ← trBound 1000 .empty Γ c hi
    let (l,h) := if excl then exclBounds l h else (l,h)
    return Tm.mem (← (← v Γ).at .int "an integer") (Tm.rangeSet l h)
  refine ⟨some p,by rw [tyOk]; rfl,?_⟩
  intro q eq Γ stable
  cases eq
  obtain ⟨l,_,left⟩ := path.term scan values (key := lo) (by simp) Γ
  obtain ⟨h,excl,right⟩ := path.term scan values (key := hi) (by simp) Γ
  obtain ⟨a,read⟩ := stable.here
  unfold Runs p
  rw [left,right,read]
  simp only [Bind.bind,Except.bind]
  cases (if excl then exclBounds l h else (l,h)) <;> exact ⟨_,rfl⟩

/-- The generated-check budget is fixed only at the scanner and translator
entry points. Both read the state and home unit from the selected roots. -/
theorem construct {g m} (hc : Check.checkModel g m true = .ok st)
    (selected : BodyLimits.roots st = .ok rs) (scan : BodyLimits.scan st = .ok ())
    (remaining : Remaining (stateScope st rs.initial.unit) 400 rs.state) :
    ∃ S gen, stateOf st = .ok (rs.state,S) ∧
      typeOkOf st rs.state S rs.initial.unit = .ok gen := by
  obtain ⟨w⟩ := BodyHistory.checkedHistory hc
  obtain ⟨⟨S,layout⟩,seen⟩ := BodyLimits.scanLayout selected scan
  have build : Builds (stateScope st rs.initial.unit) 400 rs.state :=
    Path.builds w seen (fun path => path.range seen remaining.values) .here
  obtain ⟨gen,ok⟩ := generatedCheck layout build
  exact ⟨S,gen,by simp only [stateOf,BodyLimits.roots_state selected,layout]; rfl,ok⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
