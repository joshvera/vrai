import Pipeline.Surface.Tr.Preservation.DeadTrace
import Pipeline.Surface.Tr.Preservation.ReceiverControl
import Pipeline.Surface.Tr.Preservation.ReplayOrigin

/-! # Experimental #249, reconstructing a failure from source reachability

The scalar request checks deadlock and has no terminal exemption. Reachable
permits stuttering. Only actual admitted transitions become replay labels.
-/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases
open TypedTLA (Val)
open ScalarDemo (admitted sourceReach)
open Pipeline (isTraceCB replayC SafeC)
open Pipeline.Witness (clean replayNamedInvC)

variable {src : Source}

private theorem follow {a b ls} (p : Composed.Prog.Steps (sourceLine src) a ls b)
    (start : sourceReach src a) : sourceReach src b := by
  induction p with
  | refl => exact start
  | step edge _ ih => exact ih (.step start (.inl edge.1))

/-- Extract chronological labels without inventing a self-edge for
Reachable's reflexive alternative. A genuine repeated edge still counts. -/
private theorem reconstruct {req : InputFile} {ss e ps t} (v : Valid (graphAt req ss e) req.key src)
    (c : Corresponds (name := req.key) (graphAt req ss e) src ps t) {r} (reach : sourceReach src r) :
    ∃ n : Int, r = row "n" n ∧ ∃ ls, ∀ {more dst},
      Composed.Prog.Steps (sourceLine src) r more dst →
      Composed.Prog.Steps (sourceLine src) (row "n" 0) (ls ++ more) dst := by
  obtain ⟨reset,_,_,_⟩ := ScalarDemo.fixed (ss := ss) (e := e) v
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,agree⟩ := c
  induction reach with
  | init init =>
    obtain ⟨⟨rs,expanded,mem⟩,_⟩ := init
    rw [reset] at expanded
    change some [row "n" 0] = some rs at expanded
    rw [← Option.some.inj expanded,List.mem_singleton] at mem
    subst_vars
    exact ⟨0,rfl,[],fun h => h⟩
  | step _ edge ih =>
    rcases edge with edge | rfl
    · obtain ⟨n,rfl,ls,extend⟩ := ih
      obtain ⟨⟨rs,expanded,mem⟩,allow⟩ := edge
      obtain ⟨ns,rows,_,_⟩ := agree n
      unfold expansion at expanded
      split at expanded
      · contradiction
      next ok =>
        rw [← Option.some.inj expanded,rows,List.mem_map] at mem
        obtain ⟨k,inside,rfl⟩ := mem
        refine ⟨k,rfl,ls ++ [.int k],?_⟩
        intro more dst rest
        rw [List.append_assoc,List.singleton_append]
        exact extend (.step ⟨⟨⟨_,by simp [expansion,ok,rows],List.mem_map_of_mem inside⟩,
          allow⟩,k,rfl,rfl⟩ rest)
    · exact ih

/-- Specialize P to a single destination or to any source failure.
The selected endpoint itself need not have a successful expansion. -/
theorem Corresponds.reachable_end {req : InputFile} {ss e ps t} (c : Corresponds (name := req.key) (graphAt req ss e) src ps t)
    (v : Valid (graphAt req ss e) req.key src) (P : Record → Prop) :
    (∃ r, sourceReach src r ∧ P r) ↔ ∃ tr, SourceEnd src tr P := by
  constructor
  · rintro ⟨r,reach,hit⟩
    obtain ⟨_,_,ls,extend⟩ := reconstruct v c reach
    refine ⟨(Val.int 0 :: ls).reverse,?_,ls,r,List.reverse_reverse _,?_,hit⟩
    · obtain ⟨reset,_,_,preds⟩ := ScalarDemo.fixed (ss := ss) (e := e) v
      rw [reset]
      exact ⟨⟨_,rfl,.head _⟩,(preds 0).1⟩
    · simpa using extend (.refl _)
  · rintro ⟨_,start,_,r,_,path,hit⟩
    exact ⟨r,follow path (.init start),hit⟩

/-- One accepted translation. An independently reachable failure exists
exactly when some clean replay refutes the local check. The separate
error equivalence selects the failed origin, even with raw survivors. -/
theorem Trace.reachable_replay {req : InputFile} {ss e ps xs} (trace : Trace ss e ps xs)
    (v : Valid (graphAt req ss e) req.key src) :
    ∃ t, Corresponds (name := req.key) (graphAt req ss e) src ps t ∧ ExpansionAgreement src t.model.M ∧
      EndAgreement src t.model.M ∧
      ((∃ r, sourceReach src r ∧ expansion (successors src r) = none) ↔
        ∃ tr, CheckedEnd t.model.M tr (fun s =>
          (t.model.M.evA (Pipeline.Model.env s) t.model.M.next).2 = true)) ∧
      ((∃ r, sourceReach src r ∧ (predicate src.layout src.invariant r = some false ∨
        expansion (successors src r) = none ∨ expansion (successors src r) = some [])) ↔
        ∃ tr, clean t.model.M tr = true ∧ replayC t.model.M tr = true) := by
  obtain ⟨t,c,h,ends⟩ := trace.finite_deadlock v
  exact ⟨t,c,h,ends,(c.reachable_end v _).trans (exists_congr ends.failed),
    (c.reachable_end v _).trans (exists_congr ends.replay)⟩

/-- Keep the particular failing source state, even when other reachable
states also fail. Neither a typed path nor an accepted verdict is assumed. -/
theorem Trace.refute_at {req : InputFile} {ss e ps xs r} (trace : Trace ss e ps xs)
    (v : Valid (graphAt req ss e) req.key src) (reach : sourceReach src r)
    (bad : predicate src.layout src.invariant r = some false ∨
      expansion (successors src r) = none ∨ expansion (successors src r) = some []) :
    ∃ t tr, Corresponds (name := req.key) (graphAt req ss e) src ps t ∧ SourceEnd src tr (· = r) ∧
      clean t.model.M tr = true ∧ replayC t.model.M tr = true ∧ ¬ SafeC t.model.M := by
  obtain ⟨t,c,_,ends,_,_⟩ := trace.reachable_replay v
  obtain ⟨tr,start,ls,_,rev,path,rfl⟩ := (c.reachable_end v (· = r)).mp ⟨r,reach,rfl⟩
  obtain ⟨ok,hit⟩ := (ends.replay tr).mp ⟨start,ls,_,rev,path,bad⟩
  exact ⟨t,tr,c,⟨start,ls,_,rev,path,rfl⟩,ok,hit,Pipeline.replayC_refutes hit⟩

namespace Receiver
open Order
open SpockIR (i64max)

/-- At reset the addition fits. At 1 it fails before three surviving siblings. -/
def nearLimit (q : Int) : Guards :=
  [(.mk (.binary .lt (.mk (.int 0) ⟨118,119⟩)
    (.mk (.binary .add (Witness.field 121) (.mk (.int q) ⟨129,148⟩)) ⟨121,148⟩))
    ⟨118,148⟩,⟨117,150⟩)]

/-- The reachable error is neither an invariant violation at 1 nor a
deadlock. The candidate 2 survives constrained membership, but using
this particular incoming edge to report a named violation is invalid. -/
theorem reachable_overflow :
    let g := graph [] (choice (arms (nearLimit i64max)))
    ∃ src ps t, Valid g "demo" src ∧ Corresponds g src ps t ∧
      sourceReach src (row "n" 1) ∧ predicate src.layout src.invariant (row "n" 1) = some true ∧
      expansion (successors src (row "n" 1)) = none ∧
      t.model.M.evA (targetEnv 1) t.model.M.next = ([.int 1,.int 2,.int 1],true) ∧
      t.model.M.Quiet (.int 1) ∧ clean t.model.M [.int 1,.int 0] = true ∧
      replayC t.model.M [.int 1,.int 0] = true ∧ ¬ SafeC t.model.M ∧
      isTraceCB t.model.M [.int 2,.int 1,.int 0] = true ∧
      ¬ SourceEnd src [.int 2,.int 1,.int 0] (fun _ => True) ∧
      (∀ i, replayNamedInvC t.model.M [.int 2,.int 1,.int 0] i = false) := by
  let es := arms (nearLimit i64max)
  have first : observed (graph [] (choice es)) 0 ([4,1,2,1].map (row "n"),false) := by
    rw [observed_iff]
    decide +kernel
  have last : observed (graph [] (choice es)) 1 ([1,2,1].map (row "n"),true) := by
    rw [observed_iff]
    decide +kernel
  obtain ⟨src,v,firstRaw⟩ := first
  obtain ⟨other,v',lastRaw⟩ := last
  have same := Option.some.inj ((bounded_iff.mpr v).symm.trans (bounded_iff.mpr v'))
  subst other
  have shape : es.mapM (walkAt (some 0) 15 2 [] []) = some (labels (some 4)) := by
    simp only [es,arms,statements,nearLimit,List.map_cons,List.map_nil,List.cons_append,
      List.nil_append,fieldTail,Levels.shadow,Levels.shift,result,useX,
      Witness.field,Witness.ret,Witness.ref,Witness.path,List.mapM_cons,List.mapM_nil,
      walkAt,Ordered.testAt,Ordered.computeAt]
    rfl
  obtain ⟨_,_,plan⟩ := trace (gs := nearLimit i64max) v shape
  obtain ⟨t,c,h,ends,_,_⟩ := plan.reachable_replay v
  obtain ⟨reset,_,_,preds⟩ := ScalarDemo.fixed (ss := []) (e := choice es) v
  have start : admitted src (initial src) (row "n" 0) := by
    rw [reset]
    exact ⟨⟨_,rfl,.head _⟩,(preds 0).1⟩
  have step : admitted src (successors src (row "n" 0)) (row "n" 1) := by
    rw [firstRaw]
    exact ⟨⟨_,rfl,.tail _ (.head _)⟩,(preds 1).1⟩
  have path : SourceEnd src [.int 1,.int 0] (fun _ => True) :=
    ⟨start,[.int 1],_,rfl,.step ⟨step,1,rfl,rfl⟩ (.refl _),trivial⟩
  obtain ⟨ok,member⟩ := (ends.valid _).mp path
  obtain ⟨out,failed,stop,dirty⟩ := c.failed_origin lastRaw
  obtain ⟨replay,refuted⟩ := stop _ member
  obtain ⟨bad,noneNamed⟩ := dirty [.int 2,.int 1,.int 0] (.head _)
  refine ⟨src,_,t,v,c,.step (.init start) (.inl step),(preds 1).2,failed,out,
    (h.quiet 1).mpr (by simp [lastRaw]),ok,replay,refuted,?_,?_,noneNamed⟩
  · obtain ⟨u,next,d,_,model⟩ := plan.replay_model v
    have eq : t = u := by
      obtain ⟨_,_,_,_,_,_,_,a,_⟩ := c
      obtain ⟨_,_,_,_,_,_,_,b,_⟩ := d
      exact Except.ok.inj (a.symm.trans b)
    subst u
    unfold targetEnv at out
    rw [isTraceCB,member,Bool.true_and,Pipeline.memB_iff,Pipeline.succsC,List.mem_filter,out]
    exact ⟨.tail _ (.head _),beq_iff_eq.mpr (by rw [model]; rfl)⟩
  · intro p
    exact Bool.false_ne_true (bad.symm.trans ((ends.valid _).mp p).1)

end Receiver
end Pipeline.Surface.Tr.Fragment.Preservation.Cases
