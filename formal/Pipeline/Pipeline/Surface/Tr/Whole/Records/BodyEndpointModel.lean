import Pipeline.Surface.Tr.Whole.Records.BodyModelGuard
import Pipeline.Surface.Tr.Whole.Records.BodyEndpointJobs

/-! F0019, #440. A resolution in a callable header cannot also be a
model setting, spec entry or formula body. Follow spec installation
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

/-- Only the spec pass inserts settings, and each insertion records
the very unit whose file supplied the spec. -/
theorem specsAtModel (p : Phases hist) (selected : BodyLimits.roots st = .ok rs)
    (own : Owner st u sp h) : Good (ordinaryName u sp) p.defined.specs := by
  obtain ⟨_,x,y,units,empty,run,same⟩ := declarationHistory p selected
  have listed := Specs.install (st := st) ⟨units,by simp [empty]⟩ run
  rw [(beforeModel p selected).specs,same]
  rintro key ⟨item,i⟩ hit
  exact own.declaration (listed.2 key item i hit) rfl

/-- A registered formula may be the very declaration containing the
endpoint. Its body still spends a different resolution occurrence. -/
theorem formulasAtModel (p : Phases hist) (own : Owner st u sp h)
    {name f b i} (found : p.defined.callables.get? name = some (.formula f b i)) :
    Good ((ordinaryName u sp).home i) f.body := by
  have src : Source st u h.2.2 sp :=
    ⟨List.mem_range.mp own.slot.1,(fromFile st u).subset
      (List.mem_map.mpr ⟨h,own.slot.2,rfl⟩),own.paid⟩
  have listed := (BodyExpr.Registry.firstDrain p (BodyExpr.Registry.registered p)).1.2.2.2
    name f b i found
  refine .inl fun live => ⟨checkDepth-1,?_⟩
  have eq : i = u := live.1
  subst i
  exact src.bodies own.inj ((fromFile st _).subset listed)

theorem atModel (p : Phases hist) (selected : BodyLimits.roots st = .ok rs)
    (own : Owner st u sp h) :
    Guard u sp p.defined.cur p.defined ∧ BodyRecords.FormulaLog p.defined p.defined ∧
    ∀ name f b i, p.defined.callables.get? name = some (.formula f b i) →
      Good ((ordinaryName u sp).home i) f.body := by
  have log := BodyRecords.formulaLogAtModel p selected
  have env := ((Pass.model p).trail.trans (Pass.logs p).2.1).env
  have ready := (beforeModel p selected).sound (declared p selected)
  refine ⟨⟨rfl,?_,specsAtModel p selected own,ready.2,ready.1 _⟩,
    ⟨log.ledger,log.signatures,fun _ _ _ _ => id⟩,fun _ _ _ _ => formulasAtModel p own⟩
  · rw [← show st.model = p.defined.model from congrArg BodyLimits.Cache.Source.model env.input]
    exact (own.inputs hist).1

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.NamedDispatch.HeaderName.Lookup
