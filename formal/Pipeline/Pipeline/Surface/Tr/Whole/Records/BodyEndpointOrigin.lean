import Pipeline.Surface.Tr.Whole.Records.BodyEndpointPrefix

/-! F0019, #440. A field or method failure cannot come from a
constructor lookup. Trace its ordinary function name back to the
first declaration interval or to a later committed visit. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.NamedDispatch.HeaderName
open _root_.Surface
open _root_.Surface.Check (St Res)
open BodyHistory
open BodyLimits (ScanCx roots resolved)
open BodyLimits.Failure (resolutionClash)

variable {g : Graph} {m : String} {st s t : St} {hist : History g m st}
  {p : Pass.NameSite} {r : Res} {c : ScanCx} {u : Nat} {sp loc : Span}

namespace Prefix

/-- The first interval with an ordinary name, independently of the
first interval with the bound. In particular a repeated check can keep
the bound without writing a name. -/
def Origin (s t declared st : St) (p : Pass.NameSite) (r : Res) : Prop :=
  (∃ b, Clear b ∧ Check.defineTypes.run b = .ok ((),s) ∧ s.resAt.get? p = some r) ∨
  First s t p r ∨
  (∃ x y ds, Check.declareDerived.run t = .ok ((),x) ∧ Check.declareSpecs.run x = .ok ((),y) ∧
    Check.defineConsts.run y = .ok (ds,declared) ∧ y.resAt.get? p = none ∧
    declared.resAt.get? p = some r) ∨
  (declared.resAt.get? p = none ∧ st.resAt.get? p = some r)

theorem origin {rs : BodyLimits.RequestRoots st}
    (phase : Phases hist) (selected : roots st = .ok rs)
    (front : Index.beforeHeaders.run (BodyEntry.recordingStart st) = .ok ((),s))
    (calls : Check.declareCallables.run s = .ok ((),t))
    (clean : Pass.Uncontested st none p) (hit : st.resAt.get? p = some r) :
    Origin s t phase.declared st p r := by
  obtain ⟨b,x,y,ds,empty,defs,derived,specs,_,same,finish⟩ := intervals phase front calls
  have post : Pass.Progress true t phase.declared :=
    ((Pass.Safe.declareDerived.progress derived).trans
      (Pass.Safe.declareSpecs.progress specs)).trans (Pass.Safe.defineConsts.progress finish)
  have later := post.toEffect.trail.trans
    ((Pass.direct phase.calls).effect.toEffect.trail.trans (Pass.logs phase).1)
  have distinct := later.unique (Pass.unique (BodyLimits.roots_distinctDeclarations selected))
  obtain ⟨prior,keep⟩ := (Pass.intervals phase).total.resolutions none p clean
  cases found : phase.declared.resAt.get? p with
  | none => exact .inr (.inr (.inr ⟨found,hit⟩))
  | some old =>
    have eq : some r = some old := hit.symm.trans (keep old found)
    cases Option.some.inj eq
    obtain ⟨earlier,save⟩ := post.resolutions none p prior
    cases name : t.resAt.get? p with
    | none =>
      exact .inr (.inr (.inl ⟨x,y,ds,derived,specs,finish,
        (sameResolution same none p).trans name,found⟩))
    | some value =>
      have eq : some r = some value := found.symm.trans (save value name)
      cases Option.some.inj eq
      rcases (Segment.register calls distinct).origin earlier name with pre | first
      · exact .inl ⟨b,empty,defs,pre⟩
      exact .inr (.inl first)

end Prefix


variable {rs : BodyLimits.RequestRoots c.st} {hist' : History g m c.st} {key : String}
  {x : Expr} {f : Ident} {adj : Bool} {n : Nat} {outer : Span}

/-- A missing member record on a declared endpoint would have to
name a function with no final signature. Keep the origin of the name
and the bound on the very same checker intervals. -/
def MissingMember (phase : Phases hist') (key : String) (payload : Check.BoundPayload)
    (site : Span) (loc : Span) : Prop :=
  loc = site ∧ ∃ s t name,
    Index.beforeHeaders.run (BodyEntry.recordingStart c.st) = .ok ((),s) ∧
    Check.declareCallables.run s = .ok ((),t) ∧ Pass.Stage t phase.declared [] ∧
    (s.boundExprs.get? key = some payload ∨
      Registered s t c.st key payload ∨ t.boundExprs.get? key = none) ∧
    c.st.resAt.get? (payload.2.1,site.lo,site.hi) = some (.fn name) ∧
    signature (c.st.callables.get? name) = none ∧
    Prefix.Origin s t phase.declared c.st (payload.2.1,site.lo,site.hi) (.fn name)

theorem receiverOrigin (phase : Phases hist')
    (hc : Check.checkModel g m true = .ok c.st) (selected : roots c.st = .ok rs)
    (hit : phase.declared.boundExprs.get? key = some (x,u,adj))
    (clean : resolutionClash (endpoint c key u) sp = false)
    (gap : Requirements.ReceiverGap (endpoint c key u) sp loc) :
    MissingMember (c := c) phase key (x,u,adj) sp loc := by
  obtain ⟨same,name,read,missing⟩ := gap
  subst loc
  obtain ⟨owner,ordinary⟩ := declarationRead (c := c) phase hit sp
  rw [ordinary] at read
  have empty := (Slots.emptyKey hist' u sp).2.owner (u,sp.lo,sp.hi)
  have clear : Pass.Uncontested c.st none (u,sp.lo,sp.hi) := by
    left
    simpa only [resolutionClash,endpoint,owner,Std.HashMap.contains_eq_isSome_getElem?,
      ← Std.HashMap.get?_eq_getElem?,empty,Option.isSome_none,Bool.false_eq_true,↓reduceIte] using clean
  have final := ((Pass.intervals phase).total.bounds _ _ hit).1
  obtain ⟨s,t,front,calls,post,writer⟩ := registrationCases phase selected final
  refine ⟨rfl,s,t,name,front,calls,post,writer,read,?_,Prefix.origin phase selected front calls clear read⟩
  cases found : signature (c.st.callables.get? name) with
  | none => rfl
  | some => exact (missing.noSignature hc selected found).elim

theorem fieldOrigin {base : Expr} (phase : Phases hist')
    (hc : Check.checkModel g m true = .ok c.st) (selected : roots c.st = .ok rs)
    (hit : phase.declared.boundExprs.get? key = some (x,u,adj))
    (bad : (Requirements.forValue (endpoint c key u) n outer (.field base f)).issue loc .missingRecord) :
    MissingMember (c := c) phase key (x,u,adj) f.span loc :=
  receiverOrigin phase hc selected hit (Requirements.fieldReady bad).1 (Requirements.fieldInvocation bad)

theorem methodOrigin {base : Expr} {args : List Arg} (phase : Phases hist')
    (hc : Check.checkModel g m true = .ok c.st) (selected : roots c.st = .ok rs)
    (hit : phase.declared.boundExprs.get? key = some (x,u,adj))
    (bad : (Requirements.forValue (endpoint c key u) n outer (.method base f args)).issue loc .missingRecord) :
    MissingMember (c := c) phase key (x,u,adj) f.span loc :=
  receiverOrigin phase hc selected hit (Requirements.methodReady bad).1 (Requirements.methodInvocation bad)

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.NamedDispatch.HeaderName
