import Pipeline.Surface.Tr.Whole.Records.BodyStmtProjectionRead

/-! F0019, #440. The projection of an unhinted comprehension has no
expected destination. Its domain checks can reuse literal pivots. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Quantified
open _root_.Surface
open BodyHistory BodyHistory.RecordingFrame
open BodyQuant (wantPolicy wantPassive wantValues)

variable {k : Slots.Focus} {d : Nat} {bs : List SBinder} {sp value : Span}
  {p : _root_.Surface.Path}

/-- An unhinted check cannot add a conversion at its own wrapper. -/
private theorem unhinted {e : SExpr}
    (body : Walks (wantPolicy k.key) k (Check.exprBodyAt d e none)) :
    Walks (wantPolicy k.key) k (Check.exprAt (d+2) e none) := by
  apply body.exprAtBy
  intro _ _ _ _ _ _ visit inner meet _ _ pre
  exact .seq pre (.finish visit inner meet (by intro _ _ eq; cases eq))

/-- A literal domain does not record conversions. The induction over
the actual binder loop retains its active registry at every step. -/
theorem projectionBinders
    (each : ∀ ⦃q dom site⦄, _root_.Surface.Binder.mk q dom site ∈ bs →
      ∃ e, dom = .in_ e ∧ BodyQuant.LiteralTree (fun _ => True) e) :
    Walks (wantPolicy k.key) k (Check.bindersAt (d+1) bs false) := by
  have ok := wantPassive k.key
  refine Walks.bindersAtBy ok ?_ ?_ (fun q t => Walks.letPatternAt ok d q t .none)
  · intro q e pos mem
    obtain ⟨_,eq,tree⟩ := each mem
    cases eq
    cases d with
    | zero => rw [Check.valueDomainAt.eq_def]; exact Walks.failure _
    | succ d => exact Walks.valueDomainAt tree.walks
  · intro q t pos mem
    obtain ⟨_,eq,_⟩ := each mem
    cases eq

/-- Preserve the destination through the complete initializer. Both
the outer set and its path projection are checked without a hint. -/
theorem projectionWalk
    (each : ∀ ⦃q dom site⦄, _root_.Surface.Binder.mk q dom site ∈ bs →
      ∃ e, dom = .in_ e ∧ BodyQuant.LiteralTree (fun _ => True) e)
    (le : d+4 ≤ checkDepth) :
    Walks (wantPolicy k.key) k (Check.exprAt (d+4)
      (.mk (.setOf (.mk (.path p) value) bs none) sp) none) := by
  have ok := wantPassive k.key
  apply unhinted
  refine Walks.comprehension false (filter := none) (value := .mk (.path p) value)
    ok (projectionBinders each) (fun _ h => nomatch h) ?_
  change Walks _ k (Check.exprAt (d+1) (.mk (.path p) value) none)
  cases d with
  | zero =>
    intro _ _ _ run
    obtain ⟨_,_,_,eq,_⟩ := BodyExpr.traceExpr run
    omega
  | succ d =>
    apply unhinted
    cases d with
    | zero => rw [Check.exprBodyAt.eq_def]; exact Walks.failure _
    | succ d =>
      exact BodyExpr.Ordinary.pathReference (Want.below _ (by omega)) ok (wantValues _)

open BodyLayout BodyLayout.NamedDispatch

/-- Recover the projection occurrence in checker order and protect
its destination through both wrappers of the enclosing first let. -/
theorem projectionInterior {st b mid z : Check.St} {rs : BodyLimits.RequestRoots st}
    {raw v : Check.V} {n Φ Γ c τ}
    (here : BodyExpr.ExprReached rs (d+2) b
      (.mk (.setOf (.mk (.path p) value) bs none) sp) none raw mid v z n Φ Γ c τ)
    (each : ∀ ⦃q dom site⦄, _root_.Surface.Binder.mk q dom site ∈ bs →
      ∃ e, dom = .in_ e ∧ BodyQuant.LiteralTree (fun _ => True) e) :
    ∃ u, InsideValue b z (.mk (.setOf (.mk (.path p) value) bs none) sp)
      (.mk (.path p) value) u ∧ ∀ k, Want.Across k b z := by
  have pos : ChildVisit (.mk (.setOf (.mk (.path p) value) bs none) sp)
      (.mk (.path p) value) := ChildVisit.binder (BinderVisit.collection (seq := false) (g := none)
    (e := .mk (.path p) value) (bs := bs) (s := sp)).2.1
  obtain ⟨_,_,_,run⟩ := here.continuation
  obtain ⟨valid,good⟩ := here.path.indices here.selected
  obtain ⟨_,u,_,_,part,_,_,hit⟩ := pos.value (d := d+2) ⟨v,.inl run⟩ valid good
  refine ⟨u,part.inside ?_,fun k =>
    projectionWalk (k := k) each (Nat.le_of_lt here.path.depth.1) run⟩
  exact hit.elim (fun checked => .here checked) (fun checked => .intrinsic checked)

/-- Resume the shared recording walk after the projection, including
the let pattern and all later statements in the same predicate. -/
theorem projectionPlain {st b mid z : Check.St} {rs : BodyLimits.RequestRoots st}
    {raw v : Check.V} {n Φ Γ c τ}
    (here : BodyExpr.ExprReached rs (checkDepth-5+2) b
      (.mk (.setOf (.mk (.path p) value) bs none) sp) none raw mid v z n Φ Γ c τ)
    (each : LiteralBinders bs) :
    c.wantAtRec c.unit value = none := by
  obtain ⟨_,inside,keep⟩ := projectionInterior here (by
    intro q dom site mem
    obtain ⟨_,_,_,_,_,_,rfl,tree⟩ := each mem
    exact ⟨_,rfl,tree⟩)
  have reads : BodyQuant.ResumingReads c b z _ := BodyQuant.firstLetReads here rfl
  apply reads inside
  intro mode key _
  exact keep key

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Quantified
