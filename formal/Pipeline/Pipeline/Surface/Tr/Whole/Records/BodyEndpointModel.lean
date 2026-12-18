import Pipeline.Surface.Tr.Whole.Records.BodyRecordModel
import Pipeline.Surface.Tr.Whole.Records.BodyEndpointJobs

/-! F0019, #440. Separate declaration endpoints from model
settings, spec entries and formula bodies. Follow spec installation
in the declaring unit, including specs imported by the model. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.NamedDispatch.HeaderName.Lookup
open _root_.Surface
open _root_.Surface.Check (St M)
open BodyHistory BodyHistory.Slots
open BodyExpr.Lexical (Keeps seq ret)

variable {st : St} {g : Graph} {m : String} {hist : History g m st}
  {u : Nat} {sp : Span} {h : Header} {rs : BodyLimits.RequestRoots st}

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

namespace Specs

def Listed (st s : St) : Prop :=
  s.units = st.units ∧ ∀ key item j, s.specs.get? key = some (item,j) →
    Item.spec item ∈ st.units[j]!.file.items

theorem install : Keeps (Listed st) Check.declareSpecs := by
  unfold Check.declareSpecs
  apply BodyExpr.Lexical.read
  intro outside _
  refine seq ?_ (fun _ => ret)
  apply BodyExpr.Lexical.loop
  intro j _
  apply BodyExpr.Lexical.read
  intro atUnit current
  refine seq ?_ (fun _ => ret)
  apply BodyExpr.Registry.members
  intro item mem _
  cases item <;> dsimp only <;> try exact ret
  intro s pre v t run
  simp only [StateT.run_bind,StateT.run_get,pure_bind] at run
  split at run
  · cases run
  cases run
  refine ⟨pre.1,?_⟩
  intro name item i hit
  simp only [Std.HashMap.get?_eq_getElem?,Std.HashMap.getElem?_insert] at hit
  split at hit
  · cases hit; rwa [← current.1]
  exact pre.2 name item i hit

end Specs

structure Separate (st : St) (u : Nat) (sp : Span) : Prop where
  model : Good (ordinaryName u sp) st.model
  specs : ∀ {i : Nat} {item : SpecItem}, Item.spec item ∈ st.units[i]!.file.items →
    Good ((ordinaryName u sp).home i) item
  bodies : ∀ {f}, f ∈ sourceFns st u → ByRole.Apart sp (bodySites f) .resolution

theorem Separate.header (hist : History g m st) (own : Owner st u sp h) : Separate st u sp := by
  have src : Source st u h.2.2 sp :=
    ⟨List.mem_range.mp own.slot.1,(fromFile st u).subset
      (List.mem_map.mpr ⟨h,own.slot.2,rfl⟩),own.paid⟩
  exact ⟨(own.inputs hist).1,fun mem => own.declaration mem rfl,fun mem => src.bodies own.inj mem⟩

/-- Only the spec pass inserts settings, and each insertion records
the very unit whose file supplied the spec. -/
theorem specsAtModel (p : Phases hist) (selected : BodyLimits.roots st = .ok rs)
    (own : Separate st u sp) : Good (ordinaryName u sp) p.defined.specs := by
  obtain ⟨_,x,y,units,empty,run,same⟩ := declarationHistory p selected
  have listed := Specs.install (st := st) ⟨units,by simp [empty]⟩ run
  rw [(beforeModel p selected).specs,same]
  rintro key ⟨item,i⟩ hit
  exact own.specs (listed.2 key item i hit)

/-- A registered formula may be the very declaration containing the
endpoint. Its body still spends a different resolution occurrence. -/
theorem formulasAtModel (p : Phases hist) (own : Separate st u sp)
    {name f b i} (found : p.defined.callables.get? name = some (.formula f b i)) :
    Good ((ordinaryName u sp).home i) f.body := by
  have listed := (BodyExpr.Registry.firstDrain p (BodyExpr.Registry.registered p)).1.2.2.2
    name f b i found
  refine .inl fun live => ⟨checkDepth-1,?_⟩
  have eq : i = u := live.1
  subst i
  exact own.bodies ((fromFile st _).subset listed)

private theorem guardedModel (p : Phases hist) (selected : BodyLimits.roots st = .ok rs)
    (settings : Good (ordinaryName u sp) st.model)
    (specs : Good (ordinaryName u sp) p.defined.specs)
    (formulas : ∀ name f b j, p.defined.callables.get? name = some (.formula f b j) →
      Good ((ordinaryName u sp).home j) f.body) :
    BodyRecords.ModelInputs .header u sp p.defined p.defined.cur := by
  have log := BodyRecords.formulaLogAtModel p selected
  have env := ((Pass.model p).trail.trans (Pass.logs p).2.1).env
  have ready := (beforeModel p selected).sound (declared p selected)
  refine ⟨⟨rfl,?_,specs,ready.2,ready.1 _⟩,
    ⟨log.ledger,log.signatures,fun _ _ _ _ => id⟩,formulas⟩
  rw [← show st.model = p.defined.model from congrArg BodyLimits.Cache.Source.model env.input]
  exact settings

theorem atModel (p : Phases hist) (selected : BodyLimits.roots st = .ok rs)
    (own : Separate st u sp) :
    BodyRecords.ModelInputs .header u sp p.defined p.defined.cur :=
  guardedModel p selected own.model (specsAtModel p selected own)
    (fun _ _ _ _ => formulasAtModel p own)

/-- A checked body may already have written this ordinary slot. Its
source occurrence separates it from settings and formulas, so model
lowering can only leave a callable signature at that address. -/
theorem bodyAtModel {v q} (p : Phases hist) (selected : BodyLimits.roots st = .ok rs)
    (mem : v ∈ hist.visits) (hit : blockAt v = some q)
    (cost : ByRole.Cost sp (bodySites q.item) 1 .resolution) :
    BodyRecords.ModelInputs .header (home v.job) sp p.defined p.defined.cur := by
  have setup := BodyRecords.resolutionSetup p selected mem hit cost
  refine guardedModel p selected ?_ ?_ ?_
  · have env := (Pass.direct p.calls).effect.toEffect.env.trans (Pass.logs p).1.env
    rw [show st.model = p.declared.model from congrArg BodyLimits.Cache.Source.model env.input]
    exact setup.model
  · rw [(beforeModel p selected).specs]
    exact setup.specs
  intro name f b j found
  rw [p.visits,List.append_assoc] at mem
  rcases List.mem_append.mp mem with direct | queued
  · exact BodyRecords.directFormulas p selected direct hit cost found
  exact BodyRecords.queuedFormulas p selected queued hit cost found

/-- Model lowering always enters unit zero. Recursive formula checks
temporarily change the active unit, never the address of the endpoint. -/
theorem lowered (p : Phases hist) (selected : BodyLimits.roots st = .ok rs)
    (own : Separate st u sp) : Guard u sp p.defined.cur p.lowered :=
  BodyRecords.modelExit p selected (atModel p selected own)

/-- The last queue may install more methods or inherit an earlier name.
Either way the actual final table contains an executable signature.
No assumption about absence of resolution clashes is needed here. -/
theorem siteSignature {name : String} (p : Phases hist)
    (selected : BodyLimits.roots st = .ok rs) (own : Separate st u sp)
    (hit : st.resAt.get? (u,sp.lo,sp.hi) = some (.fn name)) : Signed st name := by
  have late := lateBodies p selected
  rcases late.1.1 _ name hit with valid | inherited
  · exact valid
  exact late.2.1 name ((lowered p selected own).2.2.2.2 name inherited)

theorem headerSignature {name : String} (p : Phases hist)
    (selected : BodyLimits.roots st = .ok rs) (own : Owner st u sp h)
    (hit : st.resAt.get? (u,sp.lo,sp.hi) = some (.fn name)) : Signed st name :=
  siteSignature p selected (.header hist own) hit

variable {c : BodyLimits.ScanCx} {roots : BodyLimits.RequestRoots c.st}
  {w : History g m c.st} {key : String} {x base : Expr} {adj : Bool} {f : Ident}
  {n : Nat} {loc outer : Span}

theorem noMember (p : Phases w) (selected : BodyLimits.roots c.st = .ok roots)
    (own : Separate c.st u sp) : ¬MissingMember (c := c) p key (x,u,adj) sp loc := by
  rintro ⟨_,_,_,_,_,_,_,_,hit,missing,_⟩
  exact siteSignature p selected own hit missing

theorem noField (p : Phases w) (hc : Check.checkModel g m true = .ok c.st)
    (selected : BodyLimits.roots c.st = .ok roots) (own : Separate c.st u f.span)
    (hit : p.declared.boundExprs.get? key = some (x,u,adj)) :
    ¬(Requirements.forValue (endpoint c key u) n outer (.field base f)).issue loc .missingRecord :=
  fun bad => noMember (c := c) p selected own (fieldOrigin p hc selected hit bad)

theorem noMethod {args : List Arg} (p : Phases w) (hc : Check.checkModel g m true = .ok c.st)
    (selected : BodyLimits.roots c.st = .ok roots) (own : Separate c.st u f.span)
    (hit : p.declared.boundExprs.get? key = some (x,u,adj)) :
    ¬(Requirements.forValue (endpoint c key u) n outer (.method base f args)).issue loc .missingRecord :=
  fun bad => noMember (c := c) p selected own (methodOrigin p hc selected hit bad)

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.NamedDispatch.HeaderName.Lookup
