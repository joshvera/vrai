import Pipeline.Surface.Tr.Whole.Records.BodyEndpointTerm

/-! F0019, #440. Integer descent at a computed bound. An immediate
negative literal consumes no child visit. Other integer operands pass
through the expected-type wrapper before their recursive translation. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface TypedTLA BodyHistory
open BodyLimits (ScanCx site typed)
open BodyLimits.Failure (visit valueSite charge expected immediate)
variable {c : ScanCx} {x : SExpr} {s : Span} {cut : Check.St} {d n : Nat}
  {g : Graph} {m : String}

theorem IntegerVisit.noSuffix (h : IntegerVisit c cut x) : ∀ text, x.k ≠ .bitVec text := by
  obtain ⟨_,_,_,_,_,_,_,_,_,body,integer⟩ := h
  obtain ⟨k,sp⟩ := x
  intro text eq
  change k = .bitVec text at eq
  subst k
  obtain ⟨_,_,ty⟩ := BodyExpr.bitRun body
  rw [ty] at integer
  contradiction

theorem IntegerVisit.operand (h : IntegerVisit c cut (.mk (.unary .neg x) s))
    (other : ∀ i sp, x ≠ .mk (.int i) sp) : IntegerVisit c cut x := by
  obtain ⟨d,b,_,v,_,_,whole,_,region,body,integer⟩ := h
  have form : Operand.Single (.unary .neg x) x := .unary
  obtain ⟨a,child⟩ := form.visit (by intro i eq; exact other i _ (ExprKind.unary.inj eq).2) body
  have childInt : Check.isInt a.ty = true := by
    rcases BodyExpr.negativeRun body with ⟨_,_,_,_,bits⟩ | ⟨_,_,run,checked⟩
    · rw [bits] at integer; contradiction
    rw [child] at run
    cases run
    rcases checked with ⟨_,ok⟩ | ⟨same,wrong⟩
    · exact ok
    rw [same] at integer
    cases eq : a.ty <;> rw [eq] at integer wrong <;> contradiction
  obtain ⟨i,raw,_,rfl,trace⟩ := BodyExpr.traceExpr child
  have inside := trace.body
  rw [trace.resultEq] at childInt
  cases i with
  | zero => rw [Check.exprBodyAt] at inside; contradiction
  | succ i =>
    exact ⟨i,b,none,raw,_,_,⟨_,.inl child⟩,Index.Good.none,region.body whole body,inside,childInt⟩

theorem IntegerVisit.expectedChild (h : IntegerVisit c cut x)
    (hc : Check.checkModel g m true = .ok c.st) (ok : expected d c n x = .ok ()) :
    ∃ j, n = j+1 ∧ visit d c j (.value x) = .ok () := by
  cases n with
  | zero =>
    obtain ⟨_,bad⟩ := BodyLimits.Failure.expectedZero (d := d) (c := c) (e := x)
    rw [bad] at ok; contradiction
  | succ j =>
    rw [BodyLimits.Failure.expectedSucc] at ok
    split at ok
    · rename_i direct
      unfold BodyLimits.immediateCheck at ok
      obtain ⟨_,clean,_⟩ := BodyLimits.splitRun ok
      obtain ⟨ty,read,scalar⟩ := h.recorded hc clean
      unfold immediate at direct
      rw [read] at direct
      cases ty <;> contradiction
    exact ⟨_,rfl,ok⟩

theorem IntegerVisit.minusScan (h : IntegerVisit c cut (.mk (.unary .neg x) s))
    (hc : Check.checkModel g m true = .ok c.st)
    (ok : visit (d+1) c n (.value (.mk (.unary .neg x) s)) = .ok ())
    (other : ∀ i sp, x ≠ .mk (.int i) sp) :
    ∃ j, valueBudget c n s = j+1 ∧ IntegerVisit c cut x ∧ visit d c j (.value x) = .ok () := by
  have child := h.operand other
  have notInt : ∀ i, x.k ≠ .int i := by
    obtain ⟨k,sp⟩ := x
    intro i eq
    change k = .int i at eq
    exact other i sp (by rw [eq])
  obtain ⟨clean,room⟩ := valueSite ok
  rw [ValueOperands.Form.run (s := s) .unary clean room] at ok
  simp only [ValueOperands.plan] at ok
  split at ok
  · rename_i i eq; exact False.elim (notInt i eq)
  · rename_i text eq; exact False.elim (child.noSuffix text eq)
  obtain ⟨j,paid,seen⟩ := child.expectedChild hc (d := d) (n := valueBudget c n s) ok
  exact ⟨j,paid,child,seen⟩

/-- The enclosing generated predicate may extend Γ, and a parent
conversion may have installed a guard. The scanner supplies a lower
bound on the fuel available to either translation entry point. -/
def IntegerTerm (c : ScanCx) (n : Nat) (x : SExpr) : Prop :=
  ∀ Γ met k, n ≤ k → BodyExpr.Ready k .empty Γ
    {c.toCx with locals := [], self := none, met} x .int

theorem IntegerTerm.value (term : IntegerTerm c 998 x) : Value c x :=
  fun Γ => term Γ c.met 998 (Nat.le_refl _)

theorem IntegerSite.term {i : Int} (typed : IntegerSite c s)
    (room : charge c s < n) : IntegerTerm c n (.mk (.int i) s) := by
  intro Γ met k le
  exact IntegerSite.literal typed (Nat.lt_of_lt_of_le room le)

theorem IntegerVisit.literal {i : Int} (h : IntegerVisit c cut (.mk (.int i) s))
    (hc : Check.checkModel g m true = .ok c.st)
    (ok : visit d c n (.value (.mk (.int i) s)) = .ok ()) :
    IntegerTerm c n (.mk (.int i) s) := by
  cases d with
  | zero => contradiction
  | succ d =>
    obtain ⟨clean,room⟩ := valueSite ok
    exact (h.recorded hc clean).term room

theorem IntegerVisit.minus (h : IntegerVisit c cut (.mk (.unary .neg x) s))
    (hc : Check.checkModel g m true = .ok c.st)
    (ok : visit (d+1) c n (.value (.mk (.unary .neg x) s)) = .ok ())
    (child : ∀ j, IntegerVisit c cut x → visit d c j (.value x) = .ok () → IntegerTerm c j x) :
    IntegerTerm c n (.mk (.unary .neg x) s) := by
  obtain ⟨clean,room⟩ := valueSite ok
  have slot := h.recorded hc clean
  intro Γ met fuel enough
  refine IntegerSite.ready (cx := {c.toCx with locals := [], self := none, met}) slot
    (Nat.lt_of_lt_of_le room enough) ?_
  intro k mark le skip
  refine IntegerSite.minus (cx := {c.toCx with locals := [], self := none, met := mark}) slot skip ?_
  intro other
  obtain ⟨j,paid,inside,scanned⟩ := h.minusScan hc ok other
  change fuel - charge c s ≤ k+1 at le
  unfold valueBudget at paid
  cases k with
  | zero => omega
  | succ k => exact (child j inside scanned Γ mark k (by omega)).2

/-- Reduce the existing layout obligation at the saved owner. Only a
nonliteral needs further descent. Its checker interval is the writer's,
and its callable history extends to the selected final state. -/
theorem remainingOfComputed {depth root rs}
    (hc : Check.checkModel g m true = .ok c.st) (selected : BodyLimits.roots c.st = .ok rs)
    (compute : ∀ {i lo hi key e u adj d b z v},
      Path c depth root (i+1) (.range lo hi) → key ∈ [lo,hi] →
      c.st.boundExprs.get? key = some (e,u,adj) →
      (∀ a sp, e ≠ .mk (.int a) sp) → EndpointRun (endpoint c key u) key e d b z v →
      IntegerVisit (endpoint c key u) c.st e →
      visit 1001 (endpoint c key u) 998 (.value e) = .ok () →
      IntegerTerm (endpoint c key u) 998 e) : Remaining c depth root := by
  intro i lo hi key e u adj path side hit seen _
  rw [BodyLimits.Failure.boundRun] at seen
  by_cases lit : ∃ a sp, e = .mk (.int a) sp
  · obtain ⟨a,sp,rfl⟩ := lit
    have read := endpointInteger hc hit seen
    exact (IntegerSite.term (i := a) (s := sp) (c := endpoint c key u)
      read (valueSite seen).2).value
  have computed : ∀ a sp, e ≠ .mk (.int a) sp := fun a sp eq => lit ⟨a,sp,eq⟩
  obtain ⟨_,_,_,_,run⟩ := endpointRun hc hit computed
  exact (compute path side hit computed run (run.integerVisit (run.calls selected)) seen).value

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
