import Pipeline.Surface.Tr.Whole.Records.BodyEndpointReuse

/-! F0019, #440. Locate the particular ordinary registration that
introduced a shared bound. Keep the source slot and the surrounding
checker visits together with the first writer. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.NamedDispatch.HeaderName
open _root_.Surface
open _root_.Surface.Check (St BoundPayload)
open BodyHistory
open Pass (Slot Registrations Registration Unique)

variable {s t st a b z : St} {key : String} {payload : BoundPayload} {P : Slot → Prop}

theorem cut (walk : Registrations P s t) (nd : Unique t)
    (absent : s.boundExprs.get? key = none) (hit : t.boundExprs.get? key = some payload) :
    ∃ a b j, Registrations P s a ∧ P j ∧ Registration a b j ∧ Registrations P b t ∧
      a.boundExprs.get? key = none ∧ b.boundExprs.get? key = some payload := by
  induction walk with
  | metadata same =>
    unfold Pass.HeaderMeta at same
    rw [same] at hit
    cases absent.symm.trans hit
  | @one s t j allowed reg => exact ⟨s,t,j,.metadata rfl,allowed,reg,.metadata rfl,absent,hit⟩
  | @append s m t left right ih next =>
    cases old : m.boundExprs.get? key with
    | none =>
      obtain ⟨a,b,j,l,p,reg,r,pre,post⟩ := next nd old hit
      exact ⟨a,b,j,left.append l,p,reg,r,pre,post⟩
    | some value =>
      have kept := ((Segment.walk right.walk nd).during.bounds _ _ old).1
      cases Option.some.inj (kept.symm.trans hit)
      obtain ⟨a,b,j,l,p,reg,r,pre,post⟩ := ih ((trail right).unique nd) absent old
      exact ⟨a,b,j,l,p,reg,r.append right,pre,post⟩

theorem indexedCut (walk : Registrations P s t) (nd : Unique t)
    (env : Index.HeaderEnv s) (valid : Index.State (Index.extent s) s)
    (absent : s.boundExprs.get? key = none) (hit : t.boundExprs.get? key = some payload) :
    ∃ a b j, Registrations P s a ∧ P j ∧ Registration a b j ∧ Registrations P b t ∧
      a.boundExprs.get? key = none ∧ b.boundExprs.get? key = some payload ∧
      Index.FirstWrite b key payload (t.boundNames.get? key) ∧
      Index.TypeTrail b t ∧ Pass.CallFrame b t := by
  obtain ⟨a,b,j,left,p,reg,right,pre,post⟩ := cut walk nd absent hit
  have through := left.append (.one p reg)
  have mid := Index.headerInterval through.walk env valid
  have later := Index.headerInterval right.walk (env.later mid.trail.env) mid.valid
  have names := (later.bounds _ _ post).2
  exact ⟨a,b,j,left,p,reg,right,pre,post,by rw [names]; exact mid.valid.entries _ _ post,
    Index.Extent.trail later.growth,later.calls nd⟩

variable {u : Nat} {sp : Span} {h : Header}

/-- Once the writing slot has been located, neither side of its
interval can include the same source occurrence. -/
theorem sides (left : Registrations P s a) (reg : Registration a b (u,h))
    (right : Registrations P b t) (used : Uses sp h.2.2)
    (inj : BodyLimits.SpanInjective t) (nd : Unique t) :
    Registrations (Away u sp) s a ∧ Registrations (Away u sp) b t := by
  have after := (trail right).unique nd
  have here : BodyLimits.SpanInjective b := by
    unfold BodyLimits.SpanInjective at *
    rwa [← (trail right).env.units]
  have single : Registrations (fun _ => True) a b := .one trivial reg
  have before : BodyLimits.SpanInjective a := by
    unfold BodyLimits.SpanInjective at *
    rwa [← (trail single).env.units]
  constructor
  · rcases splitAt (sp := sp) (u := u) left before ((trail single).unique after)
      with clean | ⟨_,_,_,_,prev,paid,mid⟩
    · exact clean
    exact (noSecond prev paid mid reg used here after).elim
  · rcases splitAt (sp := sp) (u := u) right inj nd
      with clean | ⟨_,_,_,mid,next,paid,post⟩
    · exact clean
    have there := inj
    unfold BodyLimits.SpanInjective at there
    rw [(trail post).env.units] at there
    exact (noSecond reg used mid next paid there ((trail post).unique nd)).elim

theorem writer {g m} {rs : BodyLimits.RequestRoots st}
    (hist : History g m st) (selected : BodyLimits.roots st = .ok rs)
    (valid : Index.State (Index.extent s) s)
    (run : Check.declareCallables.run s = .ok ((),t)) (later : Pass.Trail t st)
    (absent : s.boundExprs.get? key = none) (hit : t.boundExprs.get? key = some payload) :
    ∃ a b v j, Registration a b (v,j) ∧ a.boundExprs.get? key = none ∧
      b.boundExprs.get? key = some payload ∧
      Index.FirstWrite b key payload (t.boundNames.get? key) ∧
      Pass.During s a ∧ Pass.During b t ∧ Index.TypeTrail b t ∧
      ∀ pos, Uses pos j.2.2 → Owner st v pos j ∧
        Registrations (Away v pos) s a ∧ Registrations (Away v pos) b t := by
  have nd := later.unique (Pass.unique (BodyLimits.roots_distinctDeclarations selected))
  have env := (Index.headerEnv hist).earlier ((Pass.declare run).trail.env.trans later.env)
  have inj := BodyLimits.roots_spanInjective selected
  unfold BodyLimits.SpanInjective at inj
  rw [later.env.units] at inj
  obtain ⟨a,b,⟨v,j⟩,left,_,reg,right,pre,post,first,types,_⟩ :=
    indexedCut (Pass.registrations run).2 nd env valid absent hit
  have suffix := trail right
  have single : Registrations (fun _ => True) a b := .one trivial reg
  have prior := (trail single).unique (suffix.unique nd)
  refine ⟨a,b,v,j,reg,pre,post,first,(Segment.walk left.walk prior).during,
    (Segment.walk right.walk nd).during,types,?_⟩
  intro pos used
  exact ⟨Owner.ofRegistration selected reg used (suffix.trans later),
    sides left reg right used inj nd⟩

def Registered (s t st : St) (key : String) (payload : BoundPayload) : Prop :=
    st.boundExprs.get? key = some payload ∧
    ∃ a b v j, Registration a b (v,j) ∧ a.boundExprs.get? key = none ∧
      b.boundExprs.get? key = some payload ∧ Index.FirstWrite b key payload (st.boundNames.get? key) ∧
      Pass.During s a ∧ Pass.During b t ∧ Pass.CallFrame b st ∧
      ∀ pos, Uses pos j.2.2 → Owner st v pos j ∧
        Registrations (Away v pos) s a ∧ Registrations (Away v pos) b t

theorem Registered.interval (src : Registered s t st key payload) :
    s.boundExprs.get? key = none ∧ t.boundExprs.get? key = some payload ∧
      st.boundExprs.get? key = some payload := by
  obtain ⟨final,_,_,_,_,_,miss,hit,_,left,right,_⟩ := src
  refine ⟨?_,(right.bounds _ _ hit).1,final⟩
  cases old : s.boundExprs.get? key with
  | none => rfl
  | some val => cases miss.symm.trans (left.bounds _ _ old).1

/-- Carry the exact first write up to the final reader, across
constant definitions, ordinary bodies, lowering and both queues. The
payload unit can differ from the unit of the registering signature. -/
theorem committed {g m js} {hist : History g m st} {rs : BodyLimits.RequestRoots st}
    (phase : Phases hist) (selected : BodyLimits.roots st = .ok rs)
    (valid : Index.State (Index.extent s) s)
    (run : Check.declareCallables.run s = .ok ((),t)) (suffix : Pass.Stage t phase.declared js)
    (absent : s.boundExprs.get? key = none) (hit : t.boundExprs.get? key = some payload) :
    Registered s t st key payload := by
  have later := suffix.trail.trans
    ((Pass.direct phase.calls).effect.toEffect.trail.trans (Pass.logs phase).1)
  obtain ⟨a,b,v,j,reg,pre,post,first,left,right,_,split⟩ :=
    writer hist selected valid run later absent hit
  obtain ⟨declared,names⟩ := suffix.bounds _ _ hit
  obtain ⟨final,info⟩ := (Pass.intervals phase).total.bounds _ _ declared
  have calls := headerCalls phase suffix (BodyLimits.roots_distinctDeclarations selected)
  exact ⟨final,a,b,v,j,reg,pre,post,by rw [info,names]; exact first,
    left,right,right.calls.trans calls,split⟩

/-- Classify a retained bound at the two actual cuts of the checker.
A hit before registration rules out attribution to a later header,
even if that signature spells exactly the same range. -/
theorem registrationCases {g m} {hist : History g m st} {rs : BodyLimits.RequestRoots st}
    (phase : Phases hist) (selected : BodyLimits.roots st = .ok rs)
    (hit : st.boundExprs.get? key = some payload) :
    ∃ s t, Index.beforeHeaders.run (BodyEntry.recordingStart st) = .ok ((),s) ∧
      Check.declareCallables.run s = .ok ((),t) ∧ Pass.Stage t phase.declared [] ∧
      (s.boundExprs.get? key = some payload ∨
        Registered s t st key payload ∨ t.boundExprs.get? key = none) := by
  have setup := phase.setup
  rw [recordingStartOfStable (w := hist) (resolvedInputStability hist)] at setup
  unfold declarations at setup
  obtain ⟨⟨⟩,_,types,rest⟩ := bindRun setup
  obtain ⟨⟨⟩,_,consts,rest⟩ := bindRun rest
  obtain ⟨⟨⟩,_,givens,rest⟩ := bindRun rest
  obtain ⟨⟨⟩,s,defs,rest⟩ := bindRun rest
  obtain ⟨⟨⟩,t,calls,rest⟩ := bindRun rest
  obtain ⟨_,_,derived,rest⟩ := bindRun rest
  obtain ⟨_,_,specs,finish⟩ := bindRun rest
  have post : Pass.Progress true t phase.declared :=
    ((Pass.Safe.declareDerived.progress derived).trans
      (Pass.Safe.declareSpecs.progress specs)).trans (Pass.Safe.defineConsts.progress finish)
  refine ⟨s,t,?_,calls,post.stage,?_⟩
  · unfold Index.beforeHeaders
    rw [StateT.run_bind,types,okBind,StateT.run_bind,consts,okBind,StateT.run_bind,givens,okBind]
    exact defs
  have after := post.bounds.trans (Pass.intervals phase).total.bounds
  cases first : s.boundExprs.get? key with
  | some old =>
    have kept := ((Pass.declare calls).bounds.trans after _ _ first).1
    exact .inl (kept.symm.trans hit)
  | none =>
    right
    cases mid : t.boundExprs.get? key with
    | none => exact .inr rfl
    | some old =>
      cases Option.some.inj ((after _ _ mid).1.symm.trans hit)
      exact .inl (committed phase selected (Index.registrationInput types consts givens defs)
        calls post.stage first mid)

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.NamedDispatch.HeaderName
