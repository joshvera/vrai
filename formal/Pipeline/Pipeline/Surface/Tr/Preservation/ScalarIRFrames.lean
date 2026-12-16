import Pipeline.Surface.Tr.Preservation.ScalarIRDual

/-! # Experimental #249, instantiate the same replay proofs on distinct files

The owner token, model name location and surrounding method extent move
independently of the operand. No graph equality is assumed for reuse.
-/
namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases.LexicalGuard.ThreeArm.File
open TypedTLA (Val)
open Pipeline (replayC SafeC)
open Pipeline.Witness (clean replayNamedInvC)
open Pipeline.Lowering (checkLowering IRSafe)
open Dump Scan

/-- The signed-literal input has its own original layout. Moving the
owner keeps the strict lowering and rejects the non-strict one. -/
theorem signed_control :
    let g := inputAt {FileSites.wide with owner := 41}
    g ≠ input ∧ ∃ src t, Valid g "demo" src ∧ accept g "demo" = .ok t ∧
      checkLowering (run true) t.model.M = true ∧
      checkLowering (run false) t.model.M = false ∧ SourceSafe src := by
  have base : ∃ src, Valid (inputAt {FileSites.wide with owner := 41}) "demo" src := by
    simp only [← bounded_iff,← Option.isSome_iff_exists]
    decide +kernel
  obtain ⟨src,v⟩ := base
  obtain ⟨t,a,_,_,pass,fail,_,_,safe⟩ := ThreeArm.checked_at v
  refine ⟨?_,src,t,v,a,pass,fail,safe⟩
  intro eq
  cases eq

def moved : FileSites :=
  { captured with owner := 41, exterior.demo := 426, methods.extent.lo := 36 }

theorem moved_valid : requestAt moved 1 ≠ graph ∧
    (∃ src, Valid (requestAt moved 1) "demo" src) ∧
    ¬ ∃ src, Valid (requestAt {moved with owner := 0} 1) "demo" src := by
  refine ⟨fun h => ?_, ?_⟩
  · cases h
  · simp only [← bounded_iff,← Option.isSome_iff_exists]
    decide +kernel

/-- Exercise cover and refutation on the same surrounding file. The
second operand changes the graph and must be read and accepted afresh.
The unary IR comparison is semantic. It uses the fixed reference IR
and does not identify the source token with a captured IR name. -/
def Outcomes (f : FileSites) : Prop :=
  (∃ src t, Valid (requestAt f 1) f.exterior.selection.key src ∧ accept (requestAt f 1) f.exterior.selection.key = .ok t ∧
    checkLowering (Unary.run 1) t.model.M = true ∧
    checkCover src t.model.M 1 [[.int 0],[.int 1,.int 0]] = true ∧
    SourceSafe src ∧ SafeC t.model.M ∧ IRSafe (Unary.run 1)) ∧
  (∃ src t, Valid (requestAt f 0) f.exterior.selection.key src ∧ accept (requestAt f 0) f.exterior.selection.key = .ok t ∧
    checkLowering (Unary.run 0) t.model.M = true ∧
    let tr := [Val.int 2,.int 1,.int 0]
    clean t.model.M tr = true ∧ replayC t.model.M tr = true ∧
    replayNamedInvC t.model.M tr 0 = true ∧ ¬ SourceSafe src)

theorem outcomes {f : FileSites} (base : ∃ src, Valid (requestAt f 1) f.exterior.selection.key src) :
    Outcomes f := by
  obtain ⟨s,v⟩ := (window_at base 0).mpr (by decide)
  obtain ⟨src,good⟩ := base
  constructor
  · obtain ⟨t,a,_,pass,_,safe,_⟩ := Scan.alternatives good
    have cert := cycle good a
    exact ⟨src,t,good,a,pass,cert,safe.mp ⟨_,cert⟩⟩
  · obtain ⟨t,a,_,pass,_,_,_⟩ := Scan.alternatives v
    have found : counterPath 0 2 = some [Val.int 2,.int 1,.int 0] := rfl
    obtain ⟨_,_,hc,bad,test⟩ := counter_sound v a found
    obtain ⟨_,_,_,iff,_⟩ := classified v
    rcases test with ⟨_,_,named,_⟩ | ⟨large,_⟩
    · exact ⟨s,t,v,a,pass,hc,bad,named,fun h => (by decide : (0 : Int) ≠ 1) (iff.mp h)⟩
    · omega

theorem both_files : Outcomes captured ∧ Outcomes moved :=
  ⟨outcomes valid, outcomes moved_valid.2.1⟩

end Pipeline.Surface.Tr.Fragment.Preservation.Cases.LexicalGuard.ThreeArm.File
