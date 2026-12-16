import Pipeline.Surface.Tr.Preservation.ScalarIRScan

/-! # Experimental #249, replaying the prefix returned by the unary scan

The named and ordinary constrained checks have different endpoint tests.
A scanned name failure is also the first ordinary replay on the same supplied
visits. An expansion fault can instead trigger ordinary replay alone.
-/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases.LexicalGuard.ThreeArm.File
open TypedTLA (Val)
open Pipeline (Model replayC localCB IsTraceC SafeC)
open Pipeline.Witness (clean replayNamedInvC replayNamedInvC_sound)
open Pipeline.Lowering (IRLocal IRSafe)
open ScalarDemo.Export (state)
open Dump

variable {f : FileSites} {k : Int} {src : Source} {t : TFull} {tr pre : List Val}

namespace Scan

/-- At a clean visit, the only other reason for ordinary replay is a
failed expansion. Successful empty expansion was ruled out by the first arm. -/
theorem replay_reason (v : Valid (requestAt f k) f.exterior.selection.key src)
    (ok : accept (requestAt f k) f.exterior.selection.key = .ok t) (hc : clean t.model.M tr = true) :
    replayC t.model.M tr = true ↔ replayNamedInvC t.model.M tr 0 = true ∨
      IREnd (Unary.run k) tr (faultAt (Unary.run k)) := by
  obtain ⟨u,a,_,_,ends,_⟩ := end_replay v
  obtain rfl : t = u := Except.ok.inj (ok.symm.trans a)
  obtain ⟨w,b,_,_,_,_,_,_,check⟩ := named_iff v
  obtain rfl : t = w := Except.ok.inj (ok.symm.trans b)
  obtain ⟨_,_,_,_,_,_,_,_,noDead⟩ := end_expansion v ok tr
  rw [(check tr 0).1,and_iff_right rfl,(failed_end v ok tr).1]
  constructor
  · intro h
    obtain ⟨init,ls,r,rev,path,bad⟩ := (ends.replay tr).mpr ⟨hc,h⟩
    rcases bad with bad | bad | bad
    · exact .inl ⟨init,ls,r,rev,path,bad⟩
    · exact .inr ⟨init,ls,r,rev,path,bad⟩
    · exact (noDead ⟨init,ls,r,rev,path,bad⟩).elim
  · intro bad
    apply (and_iff_right hc).mp
    apply (ends.replay tr).mp
    rcases bad with ⟨init,ls,r,rev,path,h⟩ | ⟨init,ls,r,rev,path,h⟩
    · exact ⟨init,ls,r,rev,path,.inl h⟩
    · exact ⟨init,ls,r,rev,path,.inr (.inl h)⟩

/-- Earlier visits satisfy the full local checks, including the actual
deadlock and successor obligations. Each occurrence is retained. -/
theorem earlier_local (v : Valid (requestAt f k) f.exterior.selection.key src)
    (ok : accept (requestAt f k) f.exterior.selection.key = .ok t) (before : typedPrefixes t.model.M tr) :
    BeforeEnd tr (fun p =>
      SourceEnd src p (fun r => predicate src.layout src.invariant r = some true ∧
        ∃ rs, expansion (successors src r) = some rs ∧ rs ≠ []) ∧
      CheckedEnd t.model.M p (fun s => localCB t.model.M s = true) ∧
      replayC t.model.M p = false ∧
      IREnd (Unary.run k) p (fun s => ∃ xs,
        (Unary.run k).successors s = .ok xs ∧ IRLocal (Unary.run k) s xs)) := by
  intro newer p eq more ne
  obtain ⟨typed,ir⟩ := prefix_iff v ok tr
  have source := typed.mpr before
  obtain ⟨init,ls,r,rev,path,holds,rs,done⟩ := source newer p eq more ne
  obtain ⟨_,_,_,_,_,_,_,_,noDead⟩ := end_expansion v ok p
  have live : rs ≠ [] := by
    rintro rfl
    exact noDead ⟨init,ls,r,rev,path,done⟩
  obtain ⟨hc,valid,s,head,⟨φ,inv,yes⟩,success⟩ := before newer p eq more ne
  have quiet : replayC t.model.M p = false := by
    apply Bool.eq_false_iff.mpr
    intro bad
    rcases (replay_reason v ok hc).mp bad with named | failed
    · simp [replayNamedInvC,head,inv,yes] at named
    · obtain ⟨_,_,d,last,err⟩ := (failed_end v ok p).2.1.mp failed
      obtain rfl := Option.some.inj (last.symm.trans head)
      simp [success] at err
  have check := quiet
  simp [replayC,valid,head] at check
  obtain ⟨start,labels,d,revIR,steps,good,xs,complete⟩ := ir.mp source newer p eq more ne
  have hit := (finite_ir v d).mpr ⟨p,start,labels,d,revIR,steps,rfl⟩
  obtain ⟨n,rfl,_⟩ := ir_reflect v hit
  obtain ⟨ys,rfl,_⟩ := first_return v n complete
  exact ⟨⟨init,ls,r,rev,path,holds,rs,done,live⟩,⟨hc,valid,s,head,check⟩,quiet,
    start,labels,_,revIR,steps,_,complete,(local_ir k n _).mpr ⟨good,by simp⟩⟩

/-- On an admitted path the first ordinary failure agrees with the named
scan whenever the latter hits. A miss leaves only a possible expansion
fault at the supplied endpoint, never an earlier failed expansion. -/
theorem ordinary_first (v : Valid (requestAt f k) f.exterior.selection.key src)
    (ok : accept (requestAt f k) f.exterior.selection.key = .ok t) (path : SourceEnd src tr (fun _ => True)) :
    scan tr (replayC t.model.M) =
      match scan tr (fun p => replayNamedInvC t.model.M p 0) with
      | some p => some p
      | none => if replayC t.model.M tr then some tr else none := by
  cases e : scan tr (fun p => replayNamedInvC t.model.M p 0) with
  | some p =>
    obtain ⟨visit,before,named⟩ := (typed_first v ok).mp e
    have hc := (replayNamedInvC_sound named).1
    refine (scan_some _).mpr ⟨visit,(replay_reason v ok hc).mpr (.inl named),?_⟩
    intro a b eq more ne
    exact Bool.eq_false_iff.mp (earlier_local v ok before a b eq more ne).2.2.1
  | none =>
    obtain ⟨_,before,_,_,_,_⟩ := (none_on_path v ok path).mp e
    have prior : BeforeEnd tr (fun p => replayC t.model.M p ≠ true) :=
      fun a b eq more ne => Bool.eq_false_iff.mp (earlier_local v ok before a b eq more ne).2.2.1
    have ne : tr ≠ [] := by
      obtain ⟨_,_,_,rev,_⟩ := path
      rintro rfl
      cases rev
    simp only
    split
    · exact (scan_some _).mpr ⟨⟨ne,[],rfl⟩,by assumption,prior⟩
    · rename_i last
      apply (scan_none _).mpr
      rintro p ⟨np,a,eq⟩
      by_cases empty : a = []
      · subst a
        obtain rfl : tr = p := eq
        exact last
      · exact prior a p eq empty np

/-- A miss plus ordinary replay detects exactly a first expansion fault.
At k = 0 a later fault already has an earlier named counterexample. -/
theorem miss_replay (v : Valid (requestAt f k) f.exterior.selection.key src)
    (ok : accept (requestAt f k) f.exterior.selection.key = .ok t) (path : SourceEnd src tr (fun _ => True)) :
    scan tr (fun p => replayNamedInvC t.model.M p 0) = none ∧ replayC t.model.M tr = true ↔
      1 < k ∧ IREnd (Unary.run k) tr (faultAt (Unary.run k)) := by
  obtain ⟨u,a,_,_,ends,_⟩ := end_replay v
  obtain rfl : t = u := Except.ok.inj (ok.symm.trans a)
  have hc := ((ends.valid tr).mp path).1
  constructor
  · rintro ⟨miss,replay⟩
    obtain ⟨_,before,_,_,⟨_,_,s,head,φ,inv,yes⟩,_⟩ := (none_on_path v ok path).mp miss
    rcases (replay_reason v ok hc).mp replay with named | fault
    · simp [replayNamedInvC,head,inv,yes] at named
    exact ⟨(fault_prefixes v ok fault).2.1.mp before,fault⟩
  · rintro ⟨large,fault⟩
    obtain ⟨_,ordinary,holds,lower,_⟩ := fault_named v ok fault
    rw [decide_eq_true (show 0 < k by omega)] at holds lower
    obtain ⟨s,m,c⟩ := fault_prefixes v ok fault
    exact ⟨(none_on_path v ok path).mpr ⟨s.mpr large,m.mpr large,c.mpr large,
      holds,(named_results v ok tr true).1.mp holds,lower⟩,ordinary⟩

/-- Replay the exact visits returned by the scan, retaining repetitions.
The terminal invariant fails on an admitted state whose outgoing list is
also complete. The three safety refutations use that witness directly. -/
theorem witness (v : Valid (requestAt f k) f.exterior.selection.key src) :
    ∃ t, accept (requestAt f k) f.exterior.selection.key = .ok t ∧ src.invariant.path = ["S","safe"] ∧
      t.invNames = ["safe"] ∧ Pipeline.Lowering.checkLowering (Unary.run k) t.model.M = true ∧
      (Unary.run k).prog.model.invariants = [1] ∧
      (Unary.run k).prog.fns.toList.map (·.name) = ["S::allowed","S::safe"] ∧
      ∀ tr pre : List Val, SourceEnd src tr (fun _ => True) →
        scan tr (fun p => sourceHit src p 0) = some pre →
        let m := t.model.M
        let c := Unary.run k
        Visit tr pre ∧ scan tr (fun p => replayNamedInvC m p 0) = some pre ∧
        scan tr (replayC m) = some pre ∧
        scan tr (irHit c) = some pre ∧ scan pre (fun p => replayNamedInvC m p 0) = some pre ∧
        sourceHit src pre 0 = true ∧ replayNamedInvC m pre 0 = true ∧ irHit c pre = true ∧
        clean m pre = true ∧ IsTraceC m pre ∧ replayC m pre = true ∧
        SourceEnd src pre (fun r => predicate src.layout src.invariant r = some false ∧
          successors src r = ([1,3].map (row "n"),false)) ∧
        CheckedEnd m pre (fun s => (∃ φ, m.invs[0]? = some φ ∧ m.ev (Model.env s) φ = .ok (.bool false)) ∧
          m.evA (Model.env s) m.next = ([.int 1,.int 3],false)) ∧
        IREnd c pre (fun s => c.predicate 1 s = .ok false ∧
          c.successors s = .ok [state 1,state 3]) ∧
        ¬ SourceSafe src ∧ ¬ SafeC m ∧ ¬ IRSafe c := by
  obtain ⟨t,ok,name,label,_,pass,ids,names,_⟩ := named_iff v
  obtain ⟨u,a,_,_,all⟩ := agreement v
  obtain rfl : t = u := Except.ok.inj (ok.symm.trans a)
  obtain ⟨w,b,_,_,_,_,lift⟩ := finite v
  obtain rfl : t = w := Except.ok.inj (ok.symm.trans b)
  obtain ⟨z,ag,_⟩ := agreement_at v
  obtain ⟨_,_,_,_,_,_,_,accepted,_⟩ := ag.accepted
  obtain rfl : t = z := Except.ok.inj (ok.symm.trans accepted)
  refine ⟨t,ok,name,label,pass,ids,names,?_⟩
  intro tr pre path found m c
  obtain ⟨st,ti,iffHit,_⟩ := all tr
  have typed := st.symm.trans found
  obtain ⟨visit,⟨_,source⟩,⟨before,bad⟩,_,lower⟩ := (iffHit pre).mp typed
  have replay := ordinary_first v ok path
  rw [typed] at replay
  obtain ⟨hc,trace,_,unsafeM⟩ := replayNamedInvC_sound bad
  have again := (typed_first v ok (tr := pre)).mpr ⟨⟨visit.1,[],rfl⟩,before,bad⟩
  refine ⟨visit,typed,replay,ti.symm.trans typed,again,(source_hit _ _).mpr source,bad,
    (ir_hit _ _).mpr lower,hc,trace,(replay_reason v ok hc).mpr (.inl bad),?_⟩
  obtain ⟨rfl,past,rfl,irRows⟩ := first_named_state v ok before bad
  obtain ⟨_,valid,s,head,failed⟩ := (named_results v ok _ false).1.mp source
  obtain rfl : Val.int 2 = s := Option.some.inj head
  have atTwo := (lift _ (· = row "n" 2) (· = .int 2) (fun _ => by simp [row])).mpr
    ⟨hc,valid,_,head,rfl⟩
  have inIR := (end_iff v _ _ (· = state 2) (fun _ => by simp [row,state])).mp atTwo
  have hit := (finite_ir v (state 2)).mpr ⟨_,inIR⟩
  have g := v
  unfold requestAt at g
  obtain ⟨_,_,_,pred⟩ := BlockAt.MethodSites.threshold_fixed g
  have fail : predicate src.layout src.invariant (row "n" 2) = some false := (pred 2).2
  have rows : successors src (row "n" 2) = ([1,3].map (row "n"),false) := rows_at v 2
  obtain ⟨init,ls,_,rev,steps,rfl⟩ := atTwo
  obtain ⟨start,labels,_,eq,edges,rfl⟩ := inIR
  refine ⟨⟨init,ls,_,rev,steps,fail,rows⟩,⟨hc,valid,_,head,failed,ag.outcome rows⟩,
    ⟨start,labels,_,eq,edges,by simp [c,Unary.predicate],irRows⟩,?_,unsafeM,?_⟩
  · intro safe
    have holds := (safe _ ((ir_iff v 2).mp hit)).1
    simp [fail] at holds
  · intro safe
    obtain ⟨_,_,loc⟩ := safe.local_ _ hit
    have holds := loc.holds.2 1 (.head _)
    simp [c,Unary.predicate] at holds

end Scan
end Pipeline.Surface.Tr.Fragment.Preservation.Cases.LexicalGuard.ThreeArm.File
