import Pipeline.Surface.Tr.Preservation.ReachReplay

/-! # Experimental #249, positive safety for the fixed scalar request

The reset is admitted, the constraint is true on integer states, the
invariant is total there, deadlock checking is on and there is no
terminal exemption. Only the reachable invariant and successful nonempty
expansion remain to be checked by the source caller.
-/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases
open TypedTLA (Val)
open Pipeline (Model SafeC)
open ScalarDemo (admitted sourceReach typedReach)

variable {src : Source} {m : Model}

/-- Typed NextC can follow a surviving candidate after a failed expansion.
In the reverse direction it suffices to rule out errors at source-reachable
origins. No condition is placed on unreachable states. -/
structure ReachTransport (src : Source) (m : Model) : Prop where
  forward : ∀ r, sourceReach src r → ∃ n, r = row "n" n ∧ typedReach m (.int n)
  reflect : (∀ r, sourceReach src r → ∃ rows, expansion (successors src r) = some rows) →
    ∀ s, typedReach m s → ∃ n, s = .int n ∧ sourceReach src (row "n" n)

/-- Recover the ordered list at a complete source origin before taking
membership on either side. -/
private theorem complete_rows {n rows}
    (same : Same "n" (successors src (row "n" n)) (m.evA (targetEnv n) m.next))
    (done : expansion (successors src (row "n" n)) = some rows) :
    ∃ ns : List Int, rows = ns.map (row "n") ∧
      (m.evA (targetEnv n) m.next).1 = ns.map Val.int := by
  obtain ⟨ns,raw,vals,_⟩ := same
  unfold expansion at done
  split at done
  · contradiction
  exact ⟨ns,(Option.some.inj done).symm.trans raw,vals⟩

private theorem transport {next}
    (reset : initial src = ([row "n" 0],false))
    (allow : ∀ n, predicate src.layout src.constraint (row "n" n) = some true)
    (model : m = Capture.target next)
    (agree : ∀ n, Same "n" (successors src (row "n" n)) (m.evA (targetEnv n) m.next)) :
    ReachTransport src m := by
  constructor
  · intro r reach
    induction reach with
    | init init =>
      obtain ⟨⟨rows,done,mem⟩,_⟩ := init
      rw [reset] at done
      change some [row "n" 0] = some rows at done
      rw [← Option.some.inj done,List.mem_singleton] at mem
      exact ⟨0,mem,by rw [model]; exact .init ⟨.head _,rfl⟩⟩
    | step _ edge ih =>
      rcases edge with edge | rfl
      · obtain ⟨n,rfl,prev⟩ := ih
        obtain ⟨⟨_,done,mem⟩,_⟩ := edge
        obtain ⟨_,rows,vals⟩ := complete_rows (m := m) (agree n) done
        rw [rows,List.mem_map] at mem
        obtain ⟨k,inside,rfl⟩ := mem
        refine ⟨k,rfl,.step prev (.inl ⟨?_,by rw [model]; rfl⟩)⟩
        change Val.int k ∈ (m.evA (targetEnv n) m.next).1
        rw [vals]
        exact List.mem_map_of_mem inside
      · exact ih
  · intro complete s reach
    induction reach with
    | init init =>
      have first := init.1
      rw [model] at first
      change _ ∈ [Val.int 0] at first
      refine ⟨0,List.mem_singleton.mp first,.init ?_⟩
      rw [reset]
      exact ⟨⟨_,rfl,.head _⟩,allow 0⟩
    | step _ edge ih =>
      rcases edge with edge | rfl
      · obtain ⟨n,rfl,prev⟩ := ih
        obtain ⟨_,done⟩ := complete _ prev
        obtain ⟨_,rows,vals⟩ := complete_rows (m := m) (agree n) done
        have mem := edge.1
        change _ ∈ (m.evA (targetEnv n) m.next).1 at mem
        rw [vals,List.mem_map] at mem
        obtain ⟨k,inside,rfl⟩ := mem
        refine ⟨k,rfl,.step prev (.inl ⟨⟨_,done,?_⟩,allow k⟩)⟩
        rw [rows]
        exact List.mem_map_of_mem inside
      · exact ih

/-- Safety transport uses only the proved correspondence and exact model.
It applies also when the original Body evidence cannot express the step. -/
theorem Corresponds.scalar_safety {req : InputFile} {ss e ps t next}
    (c : Corresponds (name := req.key) (graphAt req ss e) src ps t) (v : Valid (graphAt req ss e) req.key src)
    (model : t.model.M = Capture.target next) :
    t.model.M.GlobalC ∧ ReachTransport src t.model.M ∧
      ((∀ r, sourceReach src r →
        predicate src.layout src.invariant r = some true ∧
        ∃ rows, expansion (successors src r) = some rows ∧ rows ≠ []) ↔ SafeC t.model.M) := by
  have atState := c.local_iff v model
  obtain ⟨reset,_,_,preds⟩ := ScalarDemo.fixed (ss := ss) (e := e) v
  have paths : ReachTransport src t.model.M := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,agree⟩ := c
    exact transport reset (fun n => (preds n).1) model agree
  have global : t.model.M.GlobalC := by
    rw [model]
    refine ⟨⟨(fun _ mem => by cases mem),rfl,.int 0,List.Mem.head _⟩,⟨.int 0,List.Mem.head _,rfl⟩,?_⟩
    intro s _
    have keep : (Capture.target next).stateIn s = some true := rfl
    simp [Model.InitOk,keep]
  refine ⟨global,paths,?_,?_⟩
  · intro ok
    have complete : ∀ r, sourceReach src r → ∃ rows, expansion (successors src r) = some rows := by
      intro r reach
      obtain ⟨rows,done,_⟩ := (ok r reach).2
      exact ⟨rows,done⟩
    refine ⟨global,fun s reach => ?_⟩
    obtain ⟨n,rfl,source⟩ := paths.reflect complete s reach
    exact (atState n).1.mpr (ok _ source)
  · intro safe r reach
    obtain ⟨n,rfl,typed⟩ := paths.forward r reach
    exact (atState n).1.mp (safe.2 _ typed)

/-- The actual accepted model has the global obligations independently
of safety. Transport reaches exactly the states needed by LocalC.
All source premises on the left are independent of the translator. -/
theorem Trace.scalar_safety {req : InputFile} {ss e ps xs} (trace : Trace ss e ps xs)
    (v : Valid (graphAt req ss e) req.key src) :
    ∃ t, Corresponds (name := req.key) (graphAt req ss e) src ps t ∧ t.model.M.GlobalC ∧
      ReachTransport src t.model.M ∧
      ((∀ r, sourceReach src r →
        predicate src.layout src.invariant r = some true ∧
        ∃ rows, expansion (successors src r) = some rows ∧ rows ≠ []) ↔ SafeC t.model.M) := by
  obtain ⟨t,next,c,_,model⟩ := trace.replay_model v
  exact ⟨t,c,c.scalar_safety v model⟩

/-- A source cover closes over complete lists only. With a failed
expansion no candidate, even a raw survivor, extends reachability. -/
private theorem cover (reset : initial src = ([row "n" 0],false)) (P : Record → Prop)
    (base : P (row "n" 0))
    (closed : ∀ r, P r → ∀ rows, expansion (successors src r) = some rows → ∀ s ∈ rows, P s)
    (r) (reach : sourceReach src r) : P r := by
  induction reach with
  | init init =>
    obtain ⟨⟨_,done,mem⟩,_⟩ := init
    rw [reset] at done
    cases done
    rwa [List.mem_singleton.mp mem]
  | step _ edge ih =>
    rcases edge with edge | rfl
    · obtain ⟨⟨_,done,mem⟩,_⟩ := edge
      exact closed _ ih _ done _ mem
    · exact ih

namespace ChoiceList

/-- The outer strict initializer still runs when no arm reads its value. -/
def cycleArms (q : Int) := [result 145 0, result 160 1, result 185 q]

private theorem cycle_trace {req : InputFile} {q} (v : Valid (modelFor req (cycleArms q)) req.key src) :
    ∃ ps xs, Trace [lexicalLet] (choiceOf (cycleArms q)) ps xs := by
  obtain ⟨enums,_,_,each⟩ := inputs v
  have field : src.layout.fields.lookup "n" = some .int := by
    rw [(Witness.select_methods (template v)).fields]
    rfl
  have shape : ∃ w, Arms 143 (cycleArms q) w := by
    refine ⟨_,.cons (.literal 145 0) ?_ (.cons (.literal 160 1) ?_
      (.cons (.literal 185 q) ?_ (.nil _)))⟩
    all_goals simp [Syntax.Inside,result,Witness.ret,_root_.Surface.Expr.sp]
  obtain ⟨_,tree⟩ := shape
  exact ⟨_,_,(tree.checked enums field (by decide) each).trace⟩

/-- A genuine two-state cycle with duplicate successors. Both reachable
expansions succeed. Expansion at MAX fails, so requiring every integer
input to be error-free would exclude this safe request. -/
theorem safe_cycle :
    ∃ src ps t, Valid (model (cycleArms 1)) "demo" src ∧
      Corresponds (model (cycleArms 1)) src ps t ∧
      sourceReach src (row "n" 1) ∧
      (∀ r, sourceReach src r → successors src r = ([0,1,1].map (row "n"),false)) ∧
      expansion (successors src (row "n" SpockIR.i64max)) = none ∧
      ¬ typedReach t.model.M (.int SpockIR.i64max) ∧ SafeC t.model.M := by
  have first : observed (model (cycleArms 1)) 0 ([0,1,1].map (row "n"),false) := by
    rw [observed_iff]
    decide +kernel
  have back : observed (model (cycleArms 1)) 1 ([0,1,1].map (row "n"),false) := by
    rw [observed_iff]
    decide +kernel
  have limit : observed (model (cycleArms 1)) SpockIR.i64max ([],true) := by
    rw [observed_iff]
    decide +kernel
  obtain ⟨src,v,zero⟩ := first
  obtain ⟨b,vb,one⟩ := back
  obtain ⟨l,vl,overflow⟩ := limit
  have sameB := Option.some.inj ((bounded_iff.mpr v).symm.trans (bounded_iff.mpr vb))
  have sameL := Option.some.inj ((bounded_iff.mpr v).symm.trans (bounded_iff.mpr vl))
  subst b
  subst l
  obtain ⟨_,_,trace⟩ := cycle_trace v
  obtain ⟨t,c,_,paths,verdict⟩ := trace.scalar_safety v
  obtain ⟨reset,_,_,preds⟩ := ScalarDemo.fixed (ss := [lexicalLet]) (e := choiceOf (cycleArms 1)) v
  have start : sourceReach src (row "n" 0) := by
    apply TypedTLA.Reachable.init
    rw [reset]
    exact ⟨⟨_,rfl,.head _⟩,(preds 0).1⟩
  have step : sourceReach src (row "n" 1) := by
    refine .step start (.inl ?_)
    rw [zero]
    exact ⟨⟨_,rfl,.tail _ (.head _)⟩,(preds 1).1⟩
  have outputs (r) (member : r = row "n" 0 ∨ r = row "n" 1) :
      successors src r = ([0,1,1].map (row "n"),false) := by
    rcases member with rfl | rfl
    · exact zero
    · exact one
  have closed := cover reset (fun r => r = row "n" 0 ∨ r = row "n" 1) (.inl rfl) (by
    intro r member rows done s mem
    rw [outputs r member] at done
    cases done
    simpa using mem)
  have raw (r) (reach : sourceReach src r) := outputs r (closed r reach)
  refine ⟨src,_,t,v,c,step,raw,by rw [overflow]; rfl,?_,verdict.mp ?_⟩
  · intro reached
    obtain ⟨n,eq,member⟩ := paths.reflect (fun r h => ⟨_,by rw [raw r h]; rfl⟩) _ reached
    cases eq
    have impossible := closed _ member
    simp [row,SpockIR.i64max] at impossible
  · intro r reach
    rw [raw r reach]
    refine ⟨?_,_,rfl,by simp⟩
    rcases closed r reach with rfl | rfl
    · exact (preds 0).2
    · exact (preds 1).2

end ChoiceList

/-- The hypothesis on reflection matters. A raw survivor of a failed
reset expansion is typed-reachable even though no source step is admitted. -/
theorem survivor_gap :
    ∃ src t, Valid (graph [] mixed) "demo" src ∧
      Corresponds (graph [] mixed) src mixedWrites t ∧
      sourceReach src (row "n" 0) ∧ expansion (successors src (row "n" 0)) = none ∧
      typedReach t.model.M (.int 1) ∧ ¬ sourceReach src (row "n" 1) := by
  obtain ⟨src,v,raw⟩ := mixed_error
  obtain ⟨t,next,c,_,model⟩ := mixed_trace.replay_model v
  obtain ⟨reset,_,_,preds⟩ := ScalarDemo.fixed (ss := []) (e := mixed) v
  have stop : expansion (successors src (row "n" 0)) = none := by rw [raw]; rfl
  refine ⟨src,t,v,c,.init ?_,stop,?_,?_⟩
  · rw [reset]
    exact ⟨⟨_,rfl,.head _⟩,(preds 0).1⟩
  · have out := c.outcome (ns := [1]) raw
    rw [model] at out ⊢
    have start : typedReach (Capture.target next) (.int 0) := .init ⟨.head _,rfl⟩
    refine .step start (.inl ⟨?_,rfl⟩)
    change Val.int 1 ∈ ((Capture.target next).evA (targetEnv 0) (Capture.target next).next).1
    rw [out]
    exact .head _
  · have only := cover reset (fun r => r = row "n" 0) rfl (by
      rintro _ rfl rows done
      rw [stop] at done
      contradiction)
    intro reach
    have impossible := only _ reach
    simp [row] at impossible

end Pipeline.Surface.Tr.Fragment.Preservation.Cases
