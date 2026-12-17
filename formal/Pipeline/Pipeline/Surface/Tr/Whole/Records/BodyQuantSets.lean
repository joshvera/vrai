import Pipeline.Surface.Tr.Whole.Records.BodyQuantBinders

/-! F0019, #440. The last set binder builds a comprehension. There is
no outer enumeration here. A filter runs before the projection in the
checker, and both translated terms see the same pattern lets. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyQuant
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V)

variable {Φ : FnTyEnv} {Γ : TyEnv} {cx : Cx} {k d : Nat} {sp : Span}
  {kt vt τ : Ty} {st before after : St} {rs : BodyLimits.RequestRoots st}


variable {value : SExpr} {filter : Option SExpr} {want : Option Check.Ty}
  {bs : List SBinder} {raw : V} {pos : Span} {p : _root_.Surface.Pattern}
  {dom : _root_.Surface.Domain}

def elementWant (want : Option Check.Ty) : Option Check.Ty :=
  match want with | some (.set t) => some t | _ => none

def FilterRun (d : Nat) (b m : St) : Option SExpr → Prop
  | none => m = b
  | some f => ∃ a, (Check.exprAt d f (some .bool)).run b = .ok (a,m)

/-- Extract both calls from one scoped run, including the expected
element type and the post-filter state of the projection. -/
theorem setRun
    (run : (Check.exprBodyAt (d+1) (.mk (.setOf value bs filter) sp) want).run before =
      .ok (raw,after)) :
    ∃ s r m u v z, Check.enter.run before = .ok ((),s) ∧
      (Check.bindersAt d bs false).run s = .ok (r,m) ∧ FilterRun d m u filter ∧
      (Check.exprAt d value (elementWant want)).run u = .ok (v,z) ∧
      raw.ty = .set v.ty ∧ Check.leave.run z = .ok ((),after) := by
  let project : Check.M V := do
    let v ← Check.exprAt d value (elementWant want)
    return { ty := .set v.ty }
  have eq : Check.exprBodyAt (d+1) (.mk (.setOf value bs filter) sp) want =
      Check.scope (do
        let _ ← Check.bindersAt d bs false
        match filter with
        | none => project
        | some f => Check.exprAt d f (some .bool) >>= fun _ => project) := by
    rw [Check.exprBodyAt.eq_def]
    cases filter <;> simp only [bind_assoc,pure_bind,project,elementWant] <;> rfl
  rw [eq] at run
  obtain ⟨s,z,enter,inside,leave⟩ := BodyHistory.scopeRun run
  obtain ⟨r,m,binders,tail⟩ := BodyHistory.bindRun inside
  cases filter with
  | none =>
    change project.run m = .ok (raw,z) at tail
    unfold project at tail
    obtain ⟨v,u,checked,ret⟩ := BodyHistory.bindRun tail
    cases ret
    exact ⟨s,r,m,m,v,_,enter,binders,rfl,checked,rfl,leave⟩
  | some f =>
    change (Check.exprAt d f (some .bool) >>= fun _ => project).run m = .ok (raw,z) at tail
    obtain ⟨a,b,guard,more⟩ := BodyHistory.bindRun tail
    unfold project at more
    obtain ⟨v,u,checked,ret⟩ := BodyHistory.bindRun more
    cases ret
    exact ⟨s,r,m,b,v,_,enter,binders,⟨a,guard⟩,checked,rfl,leave⟩

theorem setLayout {t : Check.Ty}
    (layout : Front.lay st Front.layDepth (.set t) = some τ) :
    ∃ σ, τ = .set σ ∧ Front.lay st Front.layDepth t = some σ := by
  rw [show Front.layDepth = (Front.layDepth-1)+1 from rfl,Front.lay] at layout
  cases read : Front.lay st (Front.layDepth-1) t with
  | none => rw [read] at layout; contradiction
  | some σ =>
    rw [read] at layout
    cases layout
    exact ⟨σ,rfl,BodyExpr.layoutMore (Nat.sub_le ..) read⟩

def Projection (n : Nat) (Φ : FnTyEnv) (Γ : TyEnv) (c : Cx) (τ : Ty)
    (value : SExpr) (filter : Option SExpr) : Prop :=
  (∀ f, filter = some f → ∃ u, trAt n Φ Γ c .bool f = .ok u) ∧
  ∃ a, trAt n Φ Γ c τ value = .ok a

theorem finalBinder {t : Check.Ty} {σ : Ty}
    (domain : DomainChild k Φ Γ cx p.sp dom t σ)
    (binding : Binding (k+1) Φ Γ cx p t σ after)
    (child : ∀ Δ next, BodyStmt.Frame after Δ next →
      next.st = cx.st → next.key = cx.key → next.recs = cx.recs →
      Projection (k+1) Φ Δ next τ value filter) :
    ∃ u, trUnion (k+2) Φ Γ cx τ [.mk p dom pos] value filter = .ok u := by
  obtain ⟨_,_,read⟩ := domain.term
  obtain ⟨x,ls,next,bind,ready,frame,same,key,recs⟩ := binding
  obtain ⟨guard,project⟩ := child _ _ frame same key recs
  obtain ⟨_,body⟩ := BodyStmt.wrapValue (body := fun Δ => trAt (k+1) Φ Δ next τ value)
    ready project
  rw [trUnion.eq_def]
  simp only [read,Bind.bind,Except.bind,pure,Except.pure,setElem,bind]
  cases filter with
  | none =>
    obtain ⟨_,test⟩ := BodyStmt.wrapValue
      (body := fun _ => pure (Tm.boolLit true)) ready ⟨_,rfl⟩
    simp only [test,body,Bind.bind,Except.bind,STm.at,Tm.at?,↓reduceDIte,Tm.cast,pure,Except.pure]
    exact ⟨_,rfl⟩
  | some f =>
    obtain ⟨_,test⟩ := BodyStmt.wrapValue
      (body := fun Δ => trAt (k+1) Φ Δ next .bool f) ready (guard f rfl)
    simp only [test,body,Bind.bind,Except.bind,STm.at,Tm.at?,↓reduceDIte,Tm.cast,pure,Except.pure]
    exact ⟨_,rfl⟩

/-- At a single binder the last child is reached by one checked write.
The selected occurrence fixes the projected type, including when it
comes from the expected set type. -/
theorem singleSet {v : V} {z : St}
    (here : BodyExpr.ExprReached rs (d+2) before
      (.mk (.setOf value [.mk p dom pos] filter) sp) want raw after v z (k+3) Φ Γ cx τ)
    (plain : cx.wantAtRec cx.unit sp = none) (read : cx.tyAt sp = .ok τ)
    (active : cx.active = [cx.key])
    (recursive : ∀ x a r, (x,a,r) ∈ cx.recs → Φ x = some (a,r))
    (binder : ∀ s r m, Check.enter.run before = .ok ((),s) →
      (Check.bindersAt (d+1) [.mk p dom pos] false).run s = .ok (r,m) →
      ∃ t σ, DomainChild k Φ Γ cx p.sp dom t σ ∧ Binding (k+1) Φ Γ cx p t σ m)
    (children : ∀ s r m u a b σ Δ next,
      Check.enter.run before = .ok ((),s) →
      LocalBinders rs d s [.mk p dom pos] (k+1) Δ cx m r [] k Φ Δ next →
      FilterRun (d+1) m u filter →
      (Check.exprAt (d+1) value (elementWant want)).run u = .ok (a,b) →
      Front.lay st Front.layDepth a.ty = some σ → Check.leave.run b = .ok ((),after) →
      Projection (k+1) Φ Δ next σ value filter) :
    BodyExpr.Ready (k+3) Φ Γ cx (.mk (.setOf value [.mk p dom pos] filter) sp) τ := by
  obtain ⟨s,r,m,u,a,b,enter,run,test,project,result,leave⟩ := setRun here.body
  have layout := here.toTrace.intrinsicLayout.trans here.layout
  rw [result] at layout
  obtain ⟨σ,rfl,element⟩ := setLayout layout
  have frame : BodyStmt.Frame before Γ cx := ⟨here.unit,here.owner,active,here.recording,here.scope⟩
  have initial := LocalBinders.enter (whole := [.mk p dom pos]) (budget := k+1) (d := d)
    here.selected here.scan frame here.finalState recursive (by simp) enter
  obtain ⟨t,ξ,domain,binding⟩ := binder s r m enter run
  rw [bindersRun] at run
  obtain ⟨v,term⟩ := finalBinder (τ := σ) (pos := pos) (value := value) (filter := filter)
    domain binding (fun Δ next ready same key recs =>
      children s r m u a b σ Δ next enter (initial.advance run ready same key recs)
        test project element leave)
  apply BodyExpr.readyOfValue (by rintro ⟨_,h⟩; cases h)
  refine ⟨v,?_⟩
  rw [tr,plain]
  simp only [read,Bind.bind,Except.bind,term] <;> rfl

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyQuant
