import Pipeline.Surface.Tr.Whole.Records.BodyStmtRoleArms

/-! F0019, #440. Project the outer recording intervals onto each
child of a checked payload in the order its bindings are introduced. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.MatchRhs
open _root_.Surface
open _root_.Surface.Check (St)
open BodyHistory

/-- The source walk starts three steps below the replay scan. Each
alternative consumes one step in both, even through nested groups. -/
structure ReplayAt (cx : Cx) (u : St) (p : _root_.Surface.Pattern) (t : Check.Ty)
    (level : Nat) : Prop where
  room : ∀ sp, BodyHistory.Slots.ByRole.Room sp
    (BodyLimits.Occurrence.visit (level+1) (.pat p)) 1 .pattern
  replayed : BodyLimits.replayPattern cx (level+4) t p = none
  valid : cx.unit < cx.st.units.size
  clear : cx.st.opaqueTys = []
  active : u.record = true
  unit : u.cur = cx.unit
  owner : u.within = some cx.key

open Guard.Observed RecordingFrame in
/-- The remaining recording inputs live at the outer arm. For each
charged role, account for the surrounding calls and the resolver. -/
structure ArmIntervals (cx : Cx) (d : Nat) (u z : St) (p : _root_.Surface.Pattern) : Prop where
  walk : WalksPatternRoles
  outside : ∀ sp, Charged sp p →
    Interval cx sp (BodyEntry.recordingStart cx.st) u ∧ Interval cx sp z cx.st
  active : ∃ f : Slots.Focus, Active f u ∧ ∀ sp, Charged sp p →
    ∀ i, i < d → ∀ path w, Walks (policy cx sp) f (Check.resolveCtorAt i path w)

open Guard.Observed RecordingFrame Slots BodyLimits.Occurrence

variable {cx : Cx} {d n : Nat} {b z : St} {sp : Span} {f : Focus}
  {qs : List (_root_.Surface.Pattern × Check.Ty)} {pats : List Check.IPat}

private theorem apartChecks (walk : WalksPatternRoles)
    (resolve : ∀ i, i < d → ∀ path w, Walks (policy cx sp) f (Check.resolveCtorAt i path w))
    (away : ∀ r ∈ qs, ByRole.Apart sp (visit n (.pat r.1)) .pattern)
    (checks : (Guard.checkList d qs).run b = .ok (pats,z)) (start : Active f b) :
    Interval cx sp b z := by
  unfold Guard.checkList at checks
  induction qs generalizing b pats with
  | nil => cases checks; exact .empty
  | cons pair qs ih =>
    obtain ⟨q,t⟩ := pair
    rw [List.mapM_cons] at checks
    obtain ⟨pat,m,head,rest⟩ := bindRun checks
    obtain ⟨_,_,tail,last⟩ := bindRun rest
    cases last
    dsimp only at head
    obtain ⟨active,left⟩ := apartPattern walk resolve (away _ (.head _)) head start
    exact .seq left (ih (fun r mem => away r (.tail _ mem)) tail active)

def AtChild (cx : Cx) (d : Nat) (b : St) (q : _root_.Surface.Pattern) (t : Check.Ty) : Prop :=
  ∀ {pat z}, (Check.patternAt d q t none).run b = .ok (pat,z) → ArmIntervals cx d b z q

/-- For the head, frame the remaining children. For any later child,
frame the head and transfer the extended prefix to the tail. -/
theorem childIntervals (walk : WalksPatternRoles)
    (checks : (Guard.checkList d qs).run b = .ok (pats,z))
    (room : ∀ sp, ByRole.Room sp (alternatives n (qs.map Prod.fst)) 1 .pattern)
    (start : Active f b)
    (resolve : ∀ row ∈ qs, ∀ sp, Charged sp row.1 →
      ∀ i, i < d → ∀ path w, Walks (policy cx sp) f (Check.resolveCtorAt i path w))
    (outside : ∀ row ∈ qs, ∀ sp, Charged sp row.1 →
      Interval cx sp (BodyEntry.recordingStart cx.st) b ∧ Interval cx sp z cx.st) :
    Guard.Each d (AtChild cx d) b qs := by
  unfold Guard.checkList at checks
  induction qs generalizing b pats with
  | nil => exact True.intro
  | cons pair qs ih =>
    obtain ⟨q,t⟩ := pair
    rw [List.mapM_cons] at checks
    obtain ⟨pat,m,head,rest⟩ := bindRun checks
    obtain ⟨_,_,tail,last⟩ := bindRun rest
    cases last
    dsimp only at head
    have res := resolve (q,t) (.head _)
    have active := selectedActive walk (res q.sp (fun _ => Guard.Observed.patternCost q)) head start
    rw [Guard.Each]
    constructor
    · intro pat' z' actual
      rw [head] at actual
      cases actual
      refine ⟨walk,?_,f,start,res⟩
      intro sp cost
      obtain ⟨left,right⟩ := outside (q,t) (.head _) sp cost
      have sides := separate (pre := []) (post := qs.map Prod.fst) (room sp) (cost n)
      exact ⟨left,.seq (apartChecks walk (res sp cost)
        (fun r mem => sides.2 r.1 (List.mem_map_of_mem mem)) tail active) right⟩
    · intro pat' z' actual
      rw [head] at actual
      cases actual
      refine ih tail ?_ active (fun r mem => resolve r (.tail _ mem)) ?_
      · intro sp
        have h := room sp
        change ByRole.Room sp (visit n (.pat q) >>= fun _ =>
          alternatives n (qs.map Prod.fst)) 1 .pattern at h
        exact (h.split ByRole.growsVisit (ByRole.growsList (fun _ => ByRole.growsVisit))).2
      · intro r mem sp cost
        have h := room sp
        change ByRole.Room sp (visit n (.pat q) >>= fun _ =>
          alternatives n (qs.map Prod.fst)) 1 .pattern at h
        have later := charged (ps := qs.map Prod.fst) (List.mem_map_of_mem mem) (cost n)
        have away := (h.split ByRole.growsVisit later).1.none ByRole.growsVisit
        have left := apartPattern walk (resolve r (.tail _ mem) sp cost) away head start
        obtain ⟨before,after⟩ := outside r (.tail _ mem) sp cost
        exact ⟨.seq before left.2,after⟩

variable {ps : List _root_.Surface.Pattern} {us : List Check.Ty} {pos : Span}
  {level : Nat} {pat : Check.IPat}

private theorem tupleCharge {q : _root_.Surface.Pattern}
    (mem : q ∈ ps) (cost : Charged sp q) :
    Charged sp (.mk (.tuple ps) pos) := by
  intro n
  cases n with
  | zero => intro x y run; rw [BodyLimits.Occurrence.visit] at run; contradiction
  | succ n =>
    rw [BodyLimits.Occurrence.visit.eq_def]
    exact ByRole.Cost.seq (i := 0) (j := 1) ByRole.growsAdd (charged mem (cost n))

theorem ReplayAt.tupleRoom (facts : ReplayAt cx b (.mk (.tuple ps) pos) (.tuple us) level)
    (sp : Span) : ByRole.Room sp (alternatives level ps) 1 .pattern := by
  have h := facts.room sp
  rw [BodyLimits.Occurrence.visit.eq_def] at h
  change ByRole.Room sp (add .pattern pos >>= fun _ => alternatives level ps) 1 .pattern at h
  exact (h.split ByRole.growsAdd (ByRole.growsList (fun _ => ByRole.growsVisit))).2

/-- Tuple checks perform no role write of their own. The length test
identifies the full source walk with the checker's zipped list. -/
theorem ArmIntervals.tupleChildren
    (outer : ArmIntervals cx (d+1) b z (.mk (.tuple ps) pos))
    (run : (Check.patternAt (d+1) (.mk (.tuple ps) pos) (.tuple us) none).run b = .ok (pat,z))
    (facts : ReplayAt cx b (.mk (.tuple ps) pos) (.tuple us) level) :
    Guard.Each d (AtChild cx d) b (ps.zip us) := by
  rw [Check.patternAt.eq_def] at run
  simp only [Check.tupleTys?] at run
  split at run
  · contradiction
  rename_i len
  simp at len
  obtain ⟨subs,m,checks,last⟩ := bindRun run
  cases last
  obtain ⟨f,start,resolve⟩ := outer.active
  refine childIntervals (n := level) (pats := subs) outer.walk checks ?_ start ?_ ?_
  · intro sp
    rw [List.map_fst_zip (Nat.le_of_eq len.symm)]
    exact facts.tupleRoom sp
  · intro r mem sp cost i lt
    exact resolve sp (tupleCharge (List.of_mem_zip mem).1 cost) i (Nat.lt_succ_of_lt lt)
  · intro r mem sp cost
    exact outer.outside sp (tupleCharge (List.of_mem_zip mem).1 cost)

/-- Recursive lookup is requested only at an actual child visit, with
the recording intervals and replay facts derived at that input. -/
def ChildStep (cx : Cx) (d : Nat) (b : St) (q : _root_.Surface.Pattern) (t : Check.Ty) : Prop :=
  ∀ {ip m level}, (Check.patternAt d q t none).run b = .ok (ip,m) →
    ReplayAt cx b q t level → ArmIntervals cx d b m q → Guard.Lookups cx d b q t

theorem childCases
    (valid : cx.unit < cx.st.units.size) (clear : cx.st.opaqueTys = [])
    (active : b.record = true) (unit : b.cur = cx.unit) (owner : b.within = some cx.key)
    (room : ∀ r ∈ qs, ∀ sp, ByRole.Room sp (visit level (.pat r.1)) 1 .pattern)
    (windows : Guard.Each d (AtChild cx d) b qs)
    (step : Guard.Each d (ChildStep cx d) b qs) :
    Guard.Each d (ChildCase cx d (level+3)) b qs := by
  induction qs generalizing b with
  | nil => exact True.intro
  | cons pair qs ih =>
    obtain ⟨q,t⟩ := pair
    rw [Guard.Each] at windows step ⊢
    constructor
    · intro ip m run replay
      have sub := room (q,t) (.head _)
      cases level with
      | zero =>
        obtain ⟨_,_,bad,_⟩ := sub q.sp
        rw [BodyLimits.Occurrence.visit] at bad
        contradiction
      | succ l =>
        exact step.1 run (level := l) ⟨sub,replay,valid,clear,active,unit,owner⟩ (windows.1 run)
    · intro ip m run
      have eff := ((Pass.step d).patternAt q t none).run (b := true) run
      have keep := (BodyExpr.Lexical.step d).patternAt q t none b ⟨rfl,rfl⟩ run
      exact ih (eff.record.trans active) (eff.cur.trans unit) (keep.owner.trans owner)
        (fun r mem => room r (.tail _ mem)) (windows.2 ip m run) (step.2 ip m run)

theorem ArmIntervals.tupleLookups
    (outer : ArmIntervals cx (d+1) b z (.mk (.tuple ps) pos))
    (run : (Check.patternAt (d+1) (.mk (.tuple ps) pos) (.tuple us) none).run b = .ok (pat,z))
    (facts : ReplayAt cx b (.mk (.tuple ps) pos) (.tuple us) level)
    (step : Guard.Each d (ChildStep cx d) b (ps.zip us)) :
    Guard.Lookups cx (d+1) b (.mk (.tuple ps) pos) (.tuple us) := by
  apply Guard.Observed.tupleLookups run facts.replayed
  refine childCases facts.valid facts.clear facts.active facts.unit facts.owner ?_
    (outer.tupleChildren run facts) step
  intro r mem sp
  exact (facts.tupleRoom sp).each (fun _ => ByRole.growsVisit) r.1 (List.of_mem_zip mem).1

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.MatchRhs
