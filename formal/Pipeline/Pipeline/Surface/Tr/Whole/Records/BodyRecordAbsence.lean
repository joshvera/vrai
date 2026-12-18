import Pipeline.Surface.Tr.Whole.Records.BodyRecordBuiltin
import Pipeline.Surface.Tr.Whole.Records.BodyResolutionHeaders

/-! F0019, #440. The direct path of an inferred option consumes a
resolution occurrence even though the checker writes no resolution.
Use that occurrence to protect absence through the recorded run. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
open _root_.Surface
open _root_.Surface.Check (St)
open BodyHistory BodyHistory.Slots BodyLimits.Occurrence
open BodyLayout.ConstantRows (separateAt setupAway assignmentItem)

variable {g : Graph} {model : String} {st : St} {w : History g model st}
  {rs : BodyLimits.RequestRoots st} {v : BodyHistory.Visit} {q : BodyHistory.Block}
  {sp : Span} {u : Nat} {f : FnItem}

private theorem otherItem {i : Item} (inj : BodyLimits.SpanInjective st)
    (lt : u < st.units.size) (source : f ∈ sourceFns st u)
    (cost : ByRole.Cost sp (bodySites f) 1 .resolution)
    (mem : i ∈ st.units[u]!.file.items) (away : f ∉ functions i) :
    ByRole.Room sp (itemSites i) 0 .resolution := by
  obtain ⟨j,decl,owns⟩ := List.mem_flatMap.mp source
  refine separateAt (fun _ => ByRole.growsItem) (ByRole.fileRoom inj lt sp)
    decl ?_ mem (fun eq => away (eq ▸ owns))
  intro zero
  exact Nat.not_succ_le_zero 0 ((ByRole.itemRoom zero _ owns).bound cost)

/-- Start at the file containing the recorded body. Its resolution
occurrence excludes competing occurrences in every header, including
headers of other members of the same impl. -/
private theorem nameHeaders (inj : BodyLimits.SpanInjective st)
    (lt : u < st.units.size) (source : f ∈ sourceFns st u)
    (cost : ByRole.Cost sp (bodySites f) 1 .resolution) :
    State ((ordinaryName u sp).home 0) w.source := by
  apply BodyHistory.Slots.start w.input rfl
  intro j bound i mem
  rw [recordingStartOfStable (w := w) (resolvedInputStability w)] at mem bound
  apply HeaderSites.Budget.item (owner := f)
  constructor
  · exact fun _ zero => Nat.not_succ_le_zero 0 (zero.bound cost)
  · intro live
    have same : j = u := live.1
    subst j
    exact (ByRole.fileRoom inj lt sp).each (fun _ => ByRole.growsItem) _ mem
  · intro live away
    have same : j = u := live.1
    subst j
    exact otherItem inj lt source cost mem away

/-- The ordinary name is absent after declaration checking. No
specialized write is required to justify protecting the ordinary
fallback, and constant values are charged at their assignment units. -/
theorem resolutionSetup (p : Phases w) (selected : BodyLimits.roots st = .ok rs)
    (mem : v ∈ w.visits) (hit : blockAt v = some q)
    (cost : ByRole.Cost sp (bodySites q.item) 1 .resolution) :
    State ((ordinaryName (home v.job) sp).home 0) p.declared := by
  have inj := BodyLimits.roots_spanInjective selected
  have line := lines p (Pass.unique (BodyLimits.roots_distinctDeclarations selected)) mem
  rw [(line.block _ hit).2.1] at cost
  refine setupAway p (nameHeaders inj line.unit line.source cost) ?_
  intro key row x found value
  obtain ⟨_,i,decl,src⟩ := assignmentItem p found value
  apply child.expr (d := checkDepth)
  intro live
  have same : row.valueUnit = home v.job := live.1
  rw [same] at decl
  have room := otherItem inj line.unit line.source cost decl (by cases src <;> simp [functions])
  exact (src.roomAt room).none ByRole.growsVisit

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
