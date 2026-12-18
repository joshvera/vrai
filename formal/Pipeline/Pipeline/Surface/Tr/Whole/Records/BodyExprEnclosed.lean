import Pipeline.Surface.Tr.Whole.Records.BodyExprReach

/-! F0019, #440. Connect full child checks to the actual enclosing
statement. No final type lookup is assumed along a descent. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
open _root_.Surface
open _root_.Surface.Check (St V)

variable {st b a u : St} {rs : BodyLimits.RequestRoots st} {c : Cx}
  {d : Nat} {e l r : SExpr} {w t : Option Check.Ty} {sp : Span} {v : V}

/-- A successful value check together with a way to lift an arbitrary
descendant's occurrence proof back to one fixed statement boundary. -/
structure Enclosed (rs : BodyLimits.RequestRoots st) (c : Cx) (d : Nat)
    (b : St) (e : SExpr) (w : Option Check.Ty) : Prop where
  checked : ∃ v z, (Check.exprAt d e w).run b = .ok (v,z)
  lift : ∃ i s parent hint, Boundary rs c i s parent hint ∧
    ∀ {x u}, Nested d b e w x u → Nested i s parent hint x u

theorem Boundary.enclosed (root : Boundary rs c d b e w) : Enclosed rs c d b e w :=
  ⟨root.checked,_,_,_,_,root,fun p => p⟩

private theorem descend {i j x}
    (parent : Enclosed rs c (i+2) b e w)
    (run : ∀ {v z}, (Check.exprBodyAt i e w).run b = .ok (v,z) →
      ∃ y s, (Check.exprAt j x t).run a = .ok (y,s))
    (step : ∀ {f u}, Nested j a x t f u → Nested (i+2) b e w f u) :
    Enclosed rs c j a x t := by
  obtain ⟨⟨_,_,full⟩,_,_,_,_,root,lift⟩ := parent
  rw [Check.exprAt] at full
  obtain ⟨_,_,inner,_⟩ := BodyHistory.bindRun full
  obtain ⟨_,body⟩ := innerRun inner
  exact ⟨run body,_,_,_,_,root,fun p => lift (step p)⟩

theorem Enclosed.component {i isp}
    (parent : Enclosed rs c (d+3) b (.mk (.component e i isp) sp) w) :
    Enclosed rs c d b e none := by
  refine descend parent ?_ (fun p => p.component)
  intro v z body
  obtain ⟨_,_,run,_⟩ := componentRun body
  exact ⟨_,_,run⟩

theorem Enclosed.field {f} (parent : Enclosed rs c (d+3) b (.mk (.field e f) sp) w) :
    Enclosed rs c d b e none := by
  refine descend parent ?_ (fun p => p.field)
  intro v z body
  obtain ⟨_,_,_,_,run,_⟩ := fieldRun body
  exact ⟨_,_,run⟩

theorem Enclosed.unary {op} (parent : Enclosed rs c (d+3) b (.mk (.unary op e) sp) w)
    (visit : op = UnaryOp.neg → ∀ i, e.k ≠ .int i) : Enclosed rs c d b e none := by
  refine descend parent ?_ (fun p => p.unary visit)
  intro v z body
  obtain ⟨_,run⟩ := unaryEnd visit body
  exact ⟨_,_,run⟩

theorem Enclosed.indexed (parent : Enclosed rs c (d+3) b (.mk (.index l r) sp) w) :
    Enclosed rs c d b l none := by
  refine descend parent ?_ (fun p => p.indexed)
  intro v z body
  obtain ⟨_,_,_,_,run,_⟩ := indexRun body
  exact ⟨_,_,run⟩

theorem Enclosed.indexKey {k ty} (parent : Enclosed rs c (d+3) b (.mk (.index l r) sp) w)
    (base : (Check.exprAt d l none).run b = .ok (v,a)) (dom : Domain ty v.ty k) :
    Enclosed rs c d a r (some k) := by
  refine descend parent ?_ (fun p => p.indexKey base dom)
  intro y z body
  obtain ⟨_,_,_,_,first,domain,last⟩ := indexRun body
  rw [base] at first
  cases first
  generalize v.ty = baseTy at dom domain
  cases dom <;> cases domain <;> exact ⟨_,_,last⟩

theorem Enclosed.endpoint {incl} (parent : Enclosed rs c (d+3) b (.mk (.range l r incl) sp) w)
    (pos : (e = l ∧ a = b) ∨
      (e = r ∧ ∃ y, (Check.exprAt d l (some .int)).run b = .ok (y,a))) :
    Enclosed rs c d a e (some .int) := by
  refine descend parent ?_ (fun p => p.endpoint pos)
  intro v z body
  obtain ⟨_,_,_,_,first,last⟩ := intervalRun body
  rcases pos with ⟨rfl,rfl⟩ | ⟨rfl,_,base⟩
  · exact ⟨_,_,first⟩
  · rw [base] at first
    cases first
    exact ⟨_,_,last⟩

private theorem elementRun {xs ws i j vs z} (pos : Element d b xs ws i a e t j)
    (items : Items d b xs ws z vs) : ∃ y s, (Check.exprAt d e t).run a = .ok (y,s) := by
  induction pos generalizing vs with
  | here => cases items with | cons run _ => exact ⟨_,_,run⟩
  | later run _ ih =>
    cases items with
    | cons first rest =>
      rw [run] at first
      cases first
      exact ih rest

theorem Enclosed.item {xs i j} (parent : Enclosed rs c (d+3) b (.mk (.tuple xs) sp) w)
    (pos : Element d b xs (tupleWants xs w) i a e t j) : Enclosed rs c d a e t := by
  refine descend parent ?_ (fun p => p.item pos)
  intro v z body
  obtain ⟨_,items,_⟩ := tupleRun body
  exact elementRun pos items

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
