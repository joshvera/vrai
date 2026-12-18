import Pipeline.Surface.Tr.Whole.Records.BodyEndpointOrigin
import Pipeline.Surface.Tr.Whole.Records.BodyEndpointSigned

/-! F0019, #440. A signature lookup performed in an endpoint can
precede ordinary registration. Carry the available function names
through type definitions, ordinary headers and constant checking. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.NamedDispatch.HeaderName.Lookup
open _root_.Surface
open _root_.Surface.Check (St M)
open BodyHistory
open BodyExpr.Lexical (Keeps)

variable {r s t st : St} {g : Graph} {m : String} {hist : History g m st}
local notation "Tracks" => Keeps (Frame r)

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

theorem Safe.ty a : Tracks (Check.ty a) := by
  exact (step checkDepth).tyAt a

theorem Safe.namedType a : Tracks (Check.namedType a) := by
  exact (step checkDepth).namedTypeAt a

theorem Safe.expr a b : Tracks (Check.expr a b) := by
  exact (step checkDepth).exprAt a b

theorem Safe.constTy a b : Tracks (Check.constTy a b) := by
  exact (step checkDepth).constTyAt a b

theorem Safe.collect {f : M Unit} (h : Tracks f) : Tracks (Check.collect f) := by
  unfold Check.collect; signature_effect

theorem Safe.pushType a : Tracks (Check.pushType a) := by
  unfold Check.pushType; signature_effect

theorem Safe.modelHasInductive : Tracks (Check.modelHasInductive) := by
  unfold Check.modelHasInductive; signature_effect

theorem Safe.declareTypeName a b : Tracks (Check.declareTypeName a b) := by
  unfold Check.declareTypeName; signature_effect

theorem Safe.givenType a : Tracks (Check.givenType a) := by
  unfold Check.givenType; signature_effect

theorem Safe.givenConst a : Tracks (Check.givenConst a) := by
  unfold Check.givenConst; signature_effect

theorem Safe.declareGeneric a b : Tracks (Check.declareGeneric a b) := by
  unfold Check.declareGeneric; signature_effect

theorem Safe.declareTypes : Tracks (Check.declareTypes) := by
  unfold Check.declareTypes; signature_effect

theorem Safe.declareConsts a : Tracks (Check.declareConsts a) := by
  unfold Check.declareConsts; signature_effect

theorem Safe.checkGivens : Tracks (Check.checkGivens) := by
  unfold Check.checkGivens; signature_effect

theorem Safe.fields a : Tracks (Check.fields a) := by
  unfold Check.fields; signature_effect

theorem Safe.setKind a b : Tracks (Check.setKind a b) := by
  unfold Check.setKind; signature_effect

theorem Safe.defineTypes : Tracks (Check.defineTypes) := by
  unfold Check.defineTypes; signature_effect

theorem Safe.callableKey a b c : Tracks (Check.callableKey a b c) := by
  unfold Check.callableKey; signature_effect

theorem Safe.defineConsts : Tracks (Check.defineConsts) := by
  unfold Check.defineConsts; signature_effect

theorem Safe.params o xs init :
    Tracks (Pass.paramTypes (fun te => Check.withSelfTy o (Check.ty te)) xs init) := by
  unfold Pass.paramTypes
  signature_effect

/-- A formula has no signature. It can only occupy a fresh key,
without any type visits between the freshness test and installation. -/
theorem header {row} (types : Pass.HeaderTypes s t row) (start : Frame r s) :
    Frame r t ∧ (signature (some row) ≠ none ∨ t.callables = s.callables) := by
  induction types with
  | formula => exact ⟨start,.inr rfl⟩
  | typed own _ params result shape =>
    have a := BodyExpr.Lexical.optMap (fun n => Safe.namedType n) start own
    have b := Safe.params _ _ _ a params
    exact ⟨Safe.withSelfTy (Safe.ty _) b result,.inl (by rcases shape with rfl | rfl <;> simp [signature])⟩
  | @fields z t row ty fs _ query ih =>
    have eq : t = z := by
      cases ty <;> simp [Check.structFields,Check.defOf,StateT.run_bind,StateT.run_get,
        pure_bind,StateT.run_pure] at query <;> try (cases query; rfl)
      split at query <;> cases query <;> rfl
    subst t
    exact ih

theorem register (walk : Pass.HeaderWalk s t) (start : Frame r s) : Frame r t := by
  induction walk with
  | metadata same =>
    unfold Pass.HeaderMeta at same
    rw [same]
    exact start
  | append _ _ left right => exact right (left start)
  | install _ _ fresh types _ _ =>
    obtain ⟨pre,ok⟩ := header types (r := r) start
    apply pre.put
    exact ok.imp_right fun eq => by rw [eq]; exact fresh

theorem initial (st : St) : Sound (BodyEntry.recordingStart st) := by
  simp [Sound,SignedGetters,BodyEntry.recordingStart]

theorem definitionFrame (front : Index.beforeHeaders.run (BodyEntry.recordingStart st) = .ok ((),s)) :
    Frame (BodyEntry.recordingStart st) s := by
  obtain ⟨a,b,c,types,consts,givens,_,_,_,defs⟩ := Prefix.before front
  have one := Safe.declareTypes (.refl (initial st)) types
  have two := Safe.declareConsts false one consts
  exact Safe.defineTypes (Safe.checkGivens two givens) defs

theorem defined (front : Index.beforeHeaders.run (BodyEntry.recordingStart st) = .ok ((),s)) :
    Sound s := (definitionFrame front).sound (initial st)

theorem registered (front : Index.beforeHeaders.run (BodyEntry.recordingStart st) = .ok ((),s))
    (calls : Check.declareCallables.run s = .ok ((),t)) : Frame s t :=
  register (Pass.declareWalk calls).2 (.refl (defined front))

theorem Signed.later {key} (h : Signed s key) (calls : Pass.CallFrame s t)
    (nd : t.callableOrder.Nodup) : Signed t key := by
  unfold Signed at *
  cases hit : s.callables.get? key with
  | none => rw [hit] at h; exact (h rfl).elim
  | some row => rwa [calls.read nd hit,← hit]

theorem getters (front : Index.beforeHeaders.run (BodyEntry.recordingStart st) = .ok ((),s))
    (nd : s.callableOrder.Nodup) : Pass.Getters s := by
  obtain ⟨a,b,c,types,consts,givens,_,_,_,defs⟩ := Prefix.before front
  have init := Pass.Safe.declareTypes _ (.refl _) types
  have install : Pass.GetterFrame a b := by
    rw [(ConstantRows.install consts).1]
    exact .same rfl rfl
  have post := (Pass.Safe.checkGivens.progress givens).trans (Pass.Safe.defineTypes _ (.refl _) defs)
  apply ((init.getters.trans install (Pass.installConstants consts).1.order).trans
    post.getters post.order).valid nd
  simp [Pass.Getters,BodyEntry.recordingStart]

theorem Specs.derived : Keeps (fun s => s.specs = r.specs) Check.declareDerived := by
  unfold Check.declareDerived Check.inUnit Check.callableKey Check.qualify Check.scopedPath Check.q Check.unit
  prefix_effect

/-- The metadata passes install derived getters but do not change
the resolution table. Use their checked signatures for constant RHSs. -/
theorem declarationHistory {rs : BodyLimits.RequestRoots st} (p : Phases hist)
    (selected : BodyLimits.roots st = .ok rs) :
    Sound p.declared ∧ ∃ x y : St, x.units = st.units ∧ x.specs = ∅ ∧
      Check.declareSpecs.run x = .ok ((),y) ∧ p.declared.specs = y.specs := by
  have setup := p.setup
  rw [recordingStartOfStable (w := hist) (resolvedInputStability hist)] at setup
  unfold BodyHistory.declarations at setup
  obtain ⟨⟨⟩,_,types,rest⟩ := bindRun setup
  obtain ⟨⟨⟩,_,consts,rest⟩ := bindRun rest
  obtain ⟨⟨⟩,_,givens,rest⟩ := bindRun rest
  obtain ⟨⟨⟩,s,defs,rest⟩ := bindRun rest
  obtain ⟨⟨⟩,t,calls,rest⟩ := bindRun rest
  obtain ⟨⟨⟩,x,derived,rest⟩ := bindRun rest
  obtain ⟨⟨⟩,y,specs,finish⟩ := bindRun rest
  have front : Index.beforeHeaders.run (BodyEntry.recordingStart st) = .ok ((),s) := by
    unfold Index.beforeHeaders
    rw [StateT.run_bind,types,okBind,StateT.run_bind,consts,okBind,StateT.run_bind,givens,okBind]
    exact defs
  have metadata : Pass.Progress true t y :=
    (Pass.Safe.declareDerived.progress derived).trans (Pass.Safe.declareSpecs.progress specs)
  have before := (Pass.declare calls).after metadata
  have suffix := (Pass.Safe.defineConsts.progress (b := true) finish).toEffect.trail.trans
    ((Pass.direct p.calls).effect.toEffect.trail.trans (Pass.logs p).1)
  have nd := suffix.unique (Pass.unique (BodyLimits.roots_distinctDeclarations selected))
  have rows : Pass.Getters y := before.getters nd (getters front (before.trail.unique nd).order)
  have ready : Sound y := by
    constructor
    · intro site k hit
      have eq := Prefix.sameResolution (Prefix.after derived specs).2 none site
      have safe := (registered front calls).sound (defined front)
      exact (safe.1 site k (eq.symm.trans hit)).later metadata.toEffect.calls nd.order
    · intro o name k ty mem
      obtain ⟨_,fn⟩ := rows mem
      exact Signed.fn fn
  have checked := Safe.defineConsts (.refl ready) finish
  have env := (Pass.Safe.declareSpecs.progress (b := true) specs).toEffect.trail.trans suffix
  refine ⟨checked.sound ready,x,y,env.env.units.symm,?_,specs,checked.specs⟩
  rw [Specs.derived (r := t) rfl derived,(registered front calls).specs,(definitionFrame front).specs]
  rfl

theorem declared {rs : BodyLimits.RequestRoots st} (p : Phases hist)
    (selected : BodyLimits.roots st = .ok rs) : Sound p.declared :=
  (declarationHistory p selected).1

/-- No declaration pass can supply a function name whose signature
is missing in the selected final state. This also covers a second
visit to a shared bound that leaves the ordinary name untouched. -/
theorem excludes {rs : BodyLimits.RequestRoots st} {name : String}
    (p : Phases hist) (selected : BodyLimits.roots st = .ok rs)
    (missing : signature (st.callables.get? name) = none) (site : Pass.NameSite) :
    p.declared.resAt.get? site ≠ some (.fn name) := by
  intro hit
  have later := (Pass.intervals p).total.calls
  have nd := (Pass.unique (BodyLimits.roots_distinctDeclarations selected)).order
  exact ((declared p selected).1 site name hit).later later nd missing

/-- If the slot is uncontested, the whole slot was empty
when the declarations finished. -/
theorem empty {rs : BodyLimits.RequestRoots st} {name : String} {site : Pass.NameSite}
    (p : Phases hist) (selected : BodyLimits.roots st = .ok rs)
    (missing : signature (st.callables.get? name) = none)
    (clean : Pass.Uncontested st none site) (hit : st.resAt.get? site = some (.fn name)) :
    p.declared.resAt.get? site = none := by
  cases old : p.declared.resAt.get? site with
  | none => rfl
  | some r =>
    have keep := ((Pass.intervals p).total.resolutions none site clean).2 r old
    exact (excludes p selected missing site (old.trans (keep.symm.trans hit))).elim

theorem declarationClean {c : BodyLimits.ScanCx}
    {w : History g m c.st} {key x u adj sp}
    (p : Phases w)
    (bound : p.declared.boundExprs.get? key = some (x,u,adj))
    (clean : BodyLimits.Failure.resolutionClash (endpoint c key u) sp = false) :
    Pass.Uncontested c.st none (u,sp.lo,sp.hi) := by
  have owner := (declarationRead (c := c) p bound sp).1
  have off := (Slots.emptyKey w u sp).2.owner (u,sp.lo,sp.hi)
  left
  simpa only [BodyLimits.Failure.resolutionClash,endpoint,owner,Std.HashMap.contains_eq_isSome_getElem?,
    ← Std.HashMap.get?_eq_getElem?,off,Option.isSome_none,Bool.false_eq_true,↓reduceIte] using clean

theorem memberAfter {c : BodyLimits.ScanCx} {rs : BodyLimits.RequestRoots c.st}
    {w : History g m c.st} {key x u adj sp loc}
    (p : Phases w) (selected : BodyLimits.roots c.st = .ok rs)
    (bound : p.declared.boundExprs.get? key = some (x,u,adj))
    (clean : BodyLimits.Failure.resolutionClash (endpoint c key u) sp = false)
    (gap : MissingMember (c := c) p key (x,u,adj) sp loc) :
    loc = sp ∧ p.declared.resAt.get? (u,sp.lo,sp.hi) = none ∧
      ∃ name, c.st.resAt.get? (u,sp.lo,sp.hi) = some (.fn name) ∧
        signature (c.st.callables.get? name) = none := by
  obtain ⟨same,_,_,name,_,_,_,_,hit,missing,_⟩ := gap
  refine ⟨same,empty p selected missing ?_ hit,name,hit,missing⟩
  exact declarationClean (c := c) p bound clean

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.NamedDispatch.HeaderName.Lookup
