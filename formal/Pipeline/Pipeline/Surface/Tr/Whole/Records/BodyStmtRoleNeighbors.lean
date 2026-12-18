import Pipeline.Surface.Tr.Whole.Records.BodyStmtRoleTables
import Pipeline.Surface.Tr.Whole.Records.BodyStmtRegistration
import Pipeline.Surface.Tr.Whole.Records.BodyStmtLogOwner
import Pipeline.Surface.Tr.Whole.Records.BodyRecordingSchedule

/-! F0019, #440. Separate the two pattern keys at every other job
on both sides of the selected visit, including generated instances. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Guard.Observed
open _root_.Surface
open _root_.Surface.Check (St)
open BodyHistory BodyHistory.Slots BodyHistory.RecordingFrame

variable {st : St} {g : Graph} {m : String} {w : History g m st}
  {rs : BodyLimits.RequestRoots st} {v : Visit} {q : BodyHistory.Block} {sp : Span} {i : Nat}

/-- A generated sibling can repeat the syntax under a different key.
A sibling that records ordinary roles must be disjoint at this unit. -/
def Neighbor (unit : Nat) (key : String) (sp : Span) (j : Visit) : Prop :=
  ∀ r, blockAt j = some r → r.key ≠ key ∧
    ((localMode j.job r.key).owner = none → home j.job = unit →
      ByRole.Apart sp (bodySites r.item) .pattern)

theorem neighbors (ph : Phases w) (selected : BodyLimits.roots st = .ok rs)
    (atQ : At w i q) (pos : w.visits[i]? = some v)
    (cost : ByRole.Cost sp (bodySites q.item) 1 .pattern) :
    w.visits = w.visits.take i ++ v :: w.visits.drop (i+1) ∧
      ∀ j ∈ w.visits.take i ++ w.visits.drop (i+1), Neighbor (home v.job) q.key sp j := by
  obtain ⟨u,seen,hit,cut,direct⟩ :=
    Sites.neighbors (k := ByRole.pin sp .pattern) selected ph atQ cost
  cases Option.some.inj (seen.symm.trans pos)
  have mem := List.mem_of_getElem? seen
  have uniq := Pass.unique (BodyLimits.roots_distinctDeclarations selected)
  refine ⟨cut,?_⟩
  intro j other r block
  have visit : j ∈ w.visits := by
    rw [cut]
    exact List.mem_append.mpr ((List.mem_append.mp other).imp_right fun h => .tail _ h)
  constructor
  · intro eq
    obtain ⟨_,diff⟩ := Sites.distinctCharge selected cut hit other
    exact diff (by rw [Log.sameVisit selected visit mem block hit eq])
  · intro plain unit
    have gen : Slots.generated j.job = false := by
      apply Bool.eq_false_iff.mpr
      intro on
      rw [monoOwner on] at plain
      contradiction
    rw [((lines ph uniq visit).block _ block).2.1]
    have zero : ByRole.Room sp (bodySites j.job.item) 0 .pattern := direct j other gen unit
    exact zero.none ByRole.growsVisit

/-- Cut the shared schedule at the actual job position. The two job
lists use the same separation proof. Queue pops and the final effects
update preserve roles without any assumptions on checker calls. -/
theorem aroundJobs {c : Cx} (ph : Phases w) (selected : BodyLimits.roots st = .ok rs)
    (atQ : At w i q) (pos : w.visits[i]? = some v)
    (cost : ByRole.Cost sp (bodySites q.item) 1 .pattern)
    (setup : Interval c sp w.source ph.declared)
    (model : Interval c sp ph.defined ph.lowered)
    (jobs : ∀ j ∈ w.visits, Neighbor (home v.job) q.key sp j →
      Interval c sp j.before j.after) :
    Interval c sp (BodyEntry.recordingStart st) v.before ∧ Interval c sp v.after st := by
  have gaps : Gaps (policy c sp) (fun _ => True) ph := by
    refine ⟨⟨trivial,setup⟩,?_,fun _ => ⟨trivial,model⟩⟩
    intro b _ ms _ _
    exact ⟨trivial,unchanged (b := b) (c := c) (sp := sp)
      (f := modify fun a => { a with pending := ms }) (y := ()) rfl rfl⟩
  obtain ⟨cut,apart⟩ := neighbors ph selected atQ pos cost
  have sides := gaps.outside cut (by
    intro j other _
    have mem : j ∈ w.visits := by
      rw [cut]
      exact List.mem_append.mpr ((List.mem_append.mp other).imp_right fun h => .tail _ h)
    exact ⟨trivial,jobs j mem (apart j other)⟩)
  have out : Interval c sp w.final {w.final with effects := st.effects} :=
    unchanged (f := modify fun a => { a with effects := st.effects }) (y := ()) rfl rfl
  rw [← w.output,ph.finished] at out
  rw [← recordingStartOfStable (w := w) (resolvedInputStability w)]
  exact ⟨sides.1.2,.seq (sides.2 trivial) out⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Guard.Observed
