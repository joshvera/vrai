import Pipeline.Surface.Tr.Preservation.ScalarSafety

/-! # Experimental #249, safety for variable method bodies

The earlier scalar_safety takes a graph with a fixed step block. Here
the action table ranges over the selected method extent. Recover the
actual reset and predicates by selection, without rewriting the graph.
-/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases.BlockAt.MethodSites
open TypedTLA (Val)
open ScalarDemo (sourceReach typedReach)
open Pipeline (Model SafeC)

variable {src : Source} {t : TFull} {m : MethodSites} {b ss e ps next}

/-- At a complete origin, membership can be recovered in both directions
from the ordered rows. This lemma also applies to the reset. -/
private theorem members {raw : Raw} {out : List Val × Bool} {rows}
    (same : Same "n" raw out) (done : expansion raw = some rows) :
    (∀ r ∈ rows, ∃ k, r = row "n" k ∧ Val.int k ∈ out.1) ∧
    (∀ v ∈ out.1, ∃ k, v = Val.int k ∧ row "n" k ∈ rows) := by
  obtain ⟨ns,rs,vs,_⟩ := same
  unfold expansion at done
  split at done
  · contradiction
  rw [(Option.some.inj done).symm,rs,vs]
  constructor <;> intro _ h <;>
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp h <;>
    exact ⟨k,rfl,List.mem_map_of_mem hk⟩

variable {d : Outer} {o : Nat} {h : Surround}

theorem CorrespondsIn.reach_file
    (c : CorrespondsIn m.extent (d.graph (m.ownedDecl o h b ss e)) src ps t)
    (v : Valid (d.graph (m.ownedDecl o h b ss e)) "demo" src)
    (model : t.model.M = Capture.target next) : ReachTransport src t.model.M := by
  obtain ⟨reset,_,_,preds⟩ := ScalarDemo.Sites.fixed_file v
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,agree⟩ := c
  constructor
  · intro r reach
    induction reach with
    | init h =>
      obtain ⟨⟨_,done,mem⟩,_⟩ := h
      rw [reset] at done
      cases done
      exact ⟨0,List.mem_singleton.mp mem,by rw [model]; exact .init ⟨.head _,rfl⟩⟩
    | step _ edge ih =>
      rcases edge with edge | rfl
      · obtain ⟨n,rfl,prev⟩ := ih
        obtain ⟨⟨_,done,mem⟩,_⟩ := edge
        obtain ⟨k,rfl,hit⟩ := (members (agree n) done).1 _ mem
        exact ⟨k,rfl,.step prev (.inl ⟨hit,by rw [model]; rfl⟩)⟩
      · exact ih
  · intro complete s reach
    induction reach with
    | init h =>
      have mem := h.1
      rw [model] at mem
      change _ ∈ [Val.int 0] at mem
      refine ⟨0,List.mem_singleton.mp mem,.init ?_⟩
      rw [reset]
      exact ⟨⟨_,rfl,.head _⟩,(preds 0).1⟩
    | step _ edge ih =>
      rcases edge with edge | rfl
      · obtain ⟨n,rfl,prev⟩ := ih
        obtain ⟨_,done⟩ := complete _ prev
        obtain ⟨k,rfl,hit⟩ := (members (agree n) done).2 _ edge.1
        exact ⟨k,rfl,.step prev (.inl ⟨⟨_,done,hit⟩,(preds k).1⟩)⟩
      · exact ih

theorem CorrespondsIn.reach_body
    (c : CorrespondsIn m.extent (m.input b ss e) src ps t)
    (v : Valid (m.input b ss e) "demo" src)
    (model : t.model.M = Capture.target next) : ReachTransport src t.model.M :=
  CorrespondsIn.reach_file (d := .standard) (o := 42) (h := .standard)
    (m := m) (b := b) (ss := ss) (e := e) c v model

/-- Safety uses only complete reachable expansions. A surviving raw
successor at a failed origin does not discharge that obligation. -/
theorem CorrespondsIn.safety_file
    (c : CorrespondsIn m.extent (d.graph (m.ownedDecl o h b ss e)) src ps t)
    (v : Valid (d.graph (m.ownedDecl o h b ss e)) "demo" src)
    (model : t.model.M = Capture.target next) :
    t.model.M.GlobalC ∧ ReachTransport src t.model.M ∧
      ((∀ r, sourceReach src r →
        predicate src.layout src.invariant r = some true ∧
        ∃ rows, expansion (successors src r) = some rows ∧ rows ≠ []) ↔ SafeC t.model.M) := by
  have paths := c.reach_file v model
  obtain ⟨_,_,_,preds⟩ := ScalarDemo.Sites.fixed_file v
  have localAt (n : Int) : t.model.M.LocalC (.int n) ↔
      predicate src.layout src.invariant (row "n" n) = some true ∧
      ∃ rows, expansion (successors src (row "n" n)) = some rows ∧ rows ≠ [] := by
    rw [c.expansion_agreement.enabled, (preds n).2, model]
    have holds : (Capture.target next).Holds (.int n) ↔ some (decide (n < 2)) = some true := by
      change (∀ φ ∈ [Capture.safeTerm.e], (Capture.target next).ev (targetEnv n) φ = _) ↔ _
      rw [List.forall_mem_singleton]
      change TypedTLA.EvalRes.ok (Val.bool (decide (n < 2))) = _ ↔ _
      simp
    have free (s : Val) : (Capture.target next).StepOk (.int n) s := by
      have keep : (Capture.target next).inModel (.int n) s = some true := rfl
      simp only [Model.StepOk,keep]
      exact ⟨by decide,(fun nope => by cases nope),fun _ φ mem => by cases mem⟩
    exact ⟨fun h => ⟨holds.mp h.2.1,h.1,h.2.2.1⟩,
      fun h => ⟨h.2.1,holds.mpr h.1,h.2.2,fun s _ => free s⟩⟩
  have global : t.model.M.GlobalC := by
    rw [model]
    refine ⟨⟨(fun _ mem => by cases mem),rfl,.int 0,List.Mem.head _⟩,⟨.int 0,List.Mem.head _,rfl⟩,?_⟩
    intro s _
    have keep : (Capture.target next).stateIn s = some true := rfl
    simp [Model.InitOk,keep]
  refine ⟨global,paths,?_,?_⟩
  · intro safe
    refine ⟨global,fun s reach => ?_⟩
    obtain ⟨n,rfl,source⟩ := paths.reflect (fun r hr => by
      obtain ⟨rows,done,_⟩ := (safe r hr).2
      exact ⟨rows,done⟩) _ reach
    exact (localAt n).mpr (safe _ source)
  · intro safe r reach
    obtain ⟨n,rfl,typed⟩ := paths.forward r reach
    exact (localAt n).mp (safe.2 _ typed)

theorem CorrespondsIn.safety_body
    (c : CorrespondsIn m.extent (m.input b ss e) src ps t)
    (v : Valid (m.input b ss e) "demo" src)
    (model : t.model.M = Capture.target next) :
    t.model.M.GlobalC ∧ ReachTransport src t.model.M ∧
      ((∀ r, sourceReach src r →
        predicate src.layout src.invariant r = some true ∧
        ∃ rows, expansion (successors src r) = some rows ∧ rows ≠ []) ↔ SafeC t.model.M) :=
  CorrespondsIn.safety_file (d := .standard) (o := 42) (h := .standard)
    (m := m) (b := b) (ss := ss) (e := e) c v model

end Pipeline.Surface.Tr.Fragment.Preservation.Cases.BlockAt.MethodSites
