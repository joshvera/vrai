import Pipeline.Surface.Tr.Whole.Records.BodyExprReach

/-! F0019, #440. Connect full child checks to the actual enclosing
statement. No final type lookup is assumed along a descent. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
open _root_.Surface
open _root_.Surface.Check (St V)

variable {st b a u : St} {rs : BodyLimits.RequestRoots st} {c : Cx}
  {d : Nat} {e l r : SExpr} {w t : Option Check.Ty} {sp : Span} {v : V}

/-- A statement boundary belongs to the enclosing scope. Expression
children can bind names and allocate temporaries, but must retain the
same recording state, owner, unit and receiver. -/
def CallerBoundary (rs : BodyLimits.RequestRoots st) (c : Cx) (d : Nat)
    (b : St) (e : SExpr) (w : Option Check.Ty) : Prop :=
  ∃ outer, BodyStmt.caller c = BodyStmt.caller outer ∧ Boundary rs outer d b e w

theorem CallerBoundary.committed {g model x} (h : BodyHistory.History g model st)
    (selected : BodyLimits.roots st = .ok rs) (root : CallerBoundary rs c d b e w)
    (p : Nested d b e w x u) :
    c.st = st ∧ ∃ i q, BodyHistory.At h i q ∧ SavedAddress q x u st := by
  obtain ⟨_,same,outer⟩ := root
  obtain ⟨state,rest⟩ := outer.committed h selected p
  exact ⟨(congrArg Cx.st same).trans state,rest⟩

theorem CallerBoundary.scope {child : Cx}
    (root : CallerBoundary rs c d b e w) (same : BodyStmt.caller child = BodyStmt.caller c) :
    CallerBoundary rs child d b e w := by
  obtain ⟨outer,eq,boundary⟩ := root
  exact ⟨outer,same.trans eq,boundary⟩

/-- A successful value check together with a way to lift an arbitrary
descendant's occurrence proof back to one fixed statement boundary. -/
structure Enclosed (rs : BodyLimits.RequestRoots st) (c : Cx) (d : Nat)
    (b : St) (e : SExpr) (w : Option Check.Ty) : Prop where
  checked : ∃ v z, (Check.exprAt d e w).run b = .ok (v,z)
  lift : ∃ i s parent hint, CallerBoundary rs c i s parent hint ∧
    ∀ {x u}, Nested d b e w x u → Nested i s parent hint x u

/-- Keep the successful run and the common root together until descent
is complete. An inner exit need not satisfy the outer expected type. -/
def Anchored (rs : BodyLimits.RequestRoots st) (c : Cx) (d : Nat)
    (b : St) (e : SExpr) (w : Option Check.Ty) : Prop :=
  ∃ full : Bool,
    let check := if full then Check.exprAt d e w else Check.exprInnerAt (d-1) e w
    (∃ v z, check.run b = .ok (v,z)) ∧
    ∃ i s parent hint, CallerBoundary rs c i s parent hint ∧
      ∀ {x u}, During b e check x u → Nested i s parent hint x u

theorem Enclosed.anchored (site : Enclosed rs c d b e w) :
    Anchored rs c d b e w :=
  ⟨true,site.checked,site.lift⟩

theorem Anchored.descend {j t x} (parent : Anchored rs c (d+2) b e w)
    (child : ∀ {v z}, (Check.exprBodyAt d e w).run b = .ok (v,z) →
      ∃ y s, (Check.exprAt j x t).run a = .ok (y,s))
    (keep : ∀ (full : Bool) {f u}, Nested j a x t f u →
      During b e (if full then Check.exprAt (d+2) e w else Check.exprInnerAt (d+1) e w) f u) :
    Enclosed rs c j a x t := by
  obtain ⟨full,⟨_,_,run⟩,i,s,p,hint,root,lift⟩ := parent
  refine ⟨?_,i,s,p,hint,root,fun slot => lift (keep full slot)⟩
  cases full with
  | false =>
    obtain ⟨_,body⟩ := innerRun (d := d) run
    exact child body
  | true =>
    change (Check.exprAt (d+2) e w).run b = _ at run
    rw [Check.exprAt] at run
    obtain ⟨_,_,inner,_⟩ := BodyHistory.bindRun run
    obtain ⟨_,body⟩ := innerRun inner
    exact child body

theorem Boundary.enclosed (root : Boundary rs c d b e w) : Enclosed rs c d b e w :=
  ⟨root.checked,_,_,_,_,⟨c,rfl,root⟩,fun p => p⟩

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

theorem Enclosed.scope {child : Cx} (site : Enclosed rs c d b e w)
    (same : BodyStmt.caller child = BodyStmt.caller c) : Enclosed rs child d b e w := by
  obtain ⟨checked,_,_,_,_,root,lift⟩ := site
  exact ⟨checked,_,_,_,_,root.scope same,lift⟩

/-- The binding changes the tail's lexical context. Its recording is
still committed by the boundary of the enclosing block. -/
theorem Enclosed.letTail {p q name ann rhs site block tail}
    (parent : Enclosed rs c (d+4) b (.mk (.block
      (.mk [.let_ (.mk (.path ⟨[name],q⟩) p) ann rhs site] tail block)) sp) w)
    (enter : Check.enter.run b = .ok ((),u))
    (head : (BodyStmt.binding d (.let_ (.mk (.path ⟨[name],q⟩) p) ann rhs site)).run u =
      .ok ((),a)) : Enclosed rs (c.bind name.text) d a tail w := by
  refine Enclosed.scope (c := c) ?_ rfl
  refine descend parent ?_ (fun slot => slot.letTail enter head)
  intro v z body
  obtain ⟨_,_,checked,_⟩ := letTailRun enter head body
  exact ⟨_,_,checked⟩

theorem Enclosed.component {i isp}
    (parent : Enclosed rs c (d+3) b (.mk (.component e i isp) sp) w) :
    Enclosed rs c d b e none := by
  refine descend parent ?_ (fun p => p.component)
  intro v z body
  obtain ⟨_,_,run,_⟩ := componentRun body
  exact ⟨_,_,run⟩

theorem Anchored.field {f} (parent : Anchored rs c (d+3) b (.mk (.field e f) sp) w) :
    Enclosed rs c d b e none := by
  refine parent.descend ?_ (fun full {_ _} p => During.field full p)
  intro v z body
  obtain ⟨_,_,_,_,run,_⟩ := fieldRun body
  exact ⟨_,_,run⟩

theorem Enclosed.field {f} (parent : Enclosed rs c (d+3) b (.mk (.field e f) sp) w) :
    Enclosed rs c d b e none :=
  parent.anchored.field

theorem Enclosed.unary {op} (parent : Enclosed rs c (d+3) b (.mk (.unary op e) sp) w)
    (visit : op = UnaryOp.neg → ∀ i, e.k ≠ .int i) : Enclosed rs c d b e none := by
  refine descend parent ?_ (fun p => p.unary visit)
  intro v z body
  obtain ⟨_,run⟩ := unaryEnd visit body
  exact ⟨_,_,run⟩

theorem Anchored.indexed (parent : Anchored rs c (d+3) b (.mk (.index l r) sp) w) :
    Enclosed rs c d b l none := by
  refine parent.descend ?_ (fun full {_ _} p => During.indexed full p)
  intro v z body
  obtain ⟨_,_,_,_,run,_⟩ := indexRun body
  exact ⟨_,_,run⟩

theorem Enclosed.indexed (parent : Enclosed rs c (d+3) b (.mk (.index l r) sp) w) :
    Enclosed rs c d b l none :=
  parent.anchored.indexed

theorem Anchored.indexKey {k ty} (parent : Anchored rs c (d+3) b (.mk (.index l r) sp) w)
    (base : (Check.exprAt d l none).run b = .ok (v,a)) (dom : Domain ty v.ty k) :
    Enclosed rs c d a r (some k) := by
  refine parent.descend ?_ (fun full {_ _} p => During.indexKey full p base dom)
  intro y z body
  obtain ⟨_,_,_,_,first,domain,last⟩ := indexRun body
  rw [base] at first
  cases first
  generalize v.ty = baseTy at dom domain
  cases dom <;> cases domain <;> exact ⟨_,_,last⟩

theorem Enclosed.indexKey {k ty} (parent : Enclosed rs c (d+3) b (.mk (.index l r) sp) w)
    (base : (Check.exprAt d l none).run b = .ok (v,a)) (dom : Domain ty v.ty k) :
    Enclosed rs c d a r (some k) :=
  parent.anchored.indexKey base dom

theorem Anchored.endpoint {incl} (parent : Anchored rs c (d+3) b (.mk (.range l r incl) sp) w)
    (pos : (e = l ∧ a = b) ∨
      (e = r ∧ ∃ y, (Check.exprAt d l (some .int)).run b = .ok (y,a))) :
    Enclosed rs c d a e (some .int) := by
  refine parent.descend ?_ (fun full {_ _} p => During.endpoint full p pos)
  intro v z body
  obtain ⟨_,_,_,_,first,last⟩ := intervalRun body
  rcases pos with ⟨rfl,rfl⟩ | ⟨rfl,_,base⟩
  · exact ⟨_,_,first⟩
  · rw [base] at first
    cases first
    exact ⟨_,_,last⟩

theorem Enclosed.endpoint {incl} (parent : Enclosed rs c (d+3) b (.mk (.range l r incl) sp) w)
    (pos : (e = l ∧ a = b) ∨
      (e = r ∧ ∃ y, (Check.exprAt d l (some .int)).run b = .ok (y,a))) :
    Enclosed rs c d a e (some .int) :=
  parent.anchored.endpoint pos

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

theorem Anchored.item {xs i j} (parent : Anchored rs c (d+3) b (.mk (.tuple xs) sp) w)
    (pos : Element d b xs (tupleWants xs w) i a e t j) : Enclosed rs c d a e t := by
  refine parent.descend ?_ (fun full {_ _} p => During.item full p pos)
  intro v z body
  obtain ⟨_,items,_⟩ := tupleRun body
  exact elementRun pos items

theorem Enclosed.item {xs i j} (parent : Enclosed rs c (d+3) b (.mk (.tuple xs) sp) w)
    (pos : Element d b xs (tupleWants xs w) i a e t j) : Enclosed rs c d a e t :=
  parent.anchored.item pos

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
