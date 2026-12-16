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

variable {d : Outer} {o : Nat} {h : Surround} {limit : Int}

open _root_.Surface in
theorem threshold_fits (v : Valid (d.graph (m.threshold limit o h b ss e)) d.selection.key src) :
    i64 limit = true := by
  have run : read (Witness.withMethods (m.threshold limit o h b ss e)) "demo" = some src :=
    (d.read_eq _).symm.trans v.1
  unfold Witness.withMethods read at run
  simp only [List.filterMap_cons,List.filterMap_nil,Option.bind_eq_bind,
    Option.bind_eq_some_iff,pure,Option.some.injEq] at run
  obtain ⟨_,_,s,_,_,_,_,_,_,parts,rfl⟩ := run
  obtain ⟨_,impl,_⟩ := sized_member parts (.impl (m.threshold limit o h b ss e))
    (.tail _ (.tail _ (.head _)))
  simp only [Option.bind_eq_some_iff,Option.some.injEq] at impl
  obtain ⟨_,_,_,methods,rfl⟩ := impl
  obtain ⟨_,inv,_⟩ := sized_member methods (h.safeAt limit).2 (.tail _ (.tail _ (.tail _ (.head _))))
  simp only [functionSize,Surround.safeAt,PredicateSites.header,Witness.receiver,
    Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at inv
  obtain ⟨_,_,_,_,_,_,_,rfl,_,_,t,loop,_,_,rfl⟩ := inv
  simp only [FieldLt.term,block,List.forIn_nil,pure,Option.bind_eq_bind,
    Option.bind_some,Option.bind_eq_some_iff,Option.some.injEq] at loop
  obtain ⟨_,run,rfl⟩ := loop
  rw [expr] at run
  simp only [Option.bind_eq_bind,pure] at run
  rw [ite_eq_right (by change ¬ false = true; decide)] at run
  simp only [Option.bind_some,Option.bind_eq_some_iff,Option.some.injEq] at run
  obtain ⟨_,_,u,right,_,_,_⟩ := run
  rw [expr] at right
  change (do guard (i64 limit); return ⟨.int,leaf⟩ : Option Typed) = some u at right
  cases hq : i64 limit
  · rw [hq] at right
    contradiction
  · rfl

theorem threshold_fixed (v : Valid (d.graph (m.threshold limit o h b ss e)) d.selection.key src) :
    initial src = ([row "n" 0], false) ∧ src.constraint.path = ["S","allowed"] ∧
    src.invariant.path = ["S","safe"] ∧ ∀ n,
      predicate src.layout src.constraint (row "n" n) = some true ∧
      predicate src.layout src.invariant (row "n" n) = some (decide (n < limit)) := by
  obtain ⟨_,fields,i,c,inv,_⟩ := selection_threshold v
  unfold initial
  rw [i,c,inv]
  refine ⟨?_,rfl,rfl,fun n => ⟨rfl,?_⟩⟩
  · change (match buildRecord src.layout (value src.layout true 15) []
        [(Witness.ident "n" h.label,some (.mk (.int 0) h.zero))] with
      | some (.state r) => ([r],false)
      | _ => ([],true)) = _
    unfold buildRecord
    rw [fields]
    rfl
  · let result (rhs : Option Value) : Option Bool := do
      let .scalar (.bool b) ← (do
        let .scalar y ← rhs | none
        applyBinary .lt (.int n) y) | none
      return b
    change result (checked limit) = _
    rw [show checked limit = some (.scalar (.int limit)) by simp [checked,threshold_fits v]]
    rfl

open TypedTLA in
theorem threshold_eval (fit : i64 limit = true) (next) (n : Int) :
    (thresholdModel limit next).ev (targetEnv n) (thresholdTerm limit).e =
      .ok (.bool (decide (n < limit))) := by
  change (match EvalRes.ok (.int n), IntMode.checked64.chk limit with
    | .ok (.int a), .ok (.int b) => EvalRes.ok (.bool (decide (a < b)))
    | _, _ => .err) = _
  rw [IntMode.chk_of _ (inI64b_iff.mp fit)]

theorem CorrespondsIn.reach_threshold
    (c : CorrespondsIn (name := d.selection.key) m.extent (d.graph (m.threshold limit o h b ss e)) src ps t)
    (v : Valid (d.graph (m.threshold limit o h b ss e)) d.selection.key src)
    (model : t.model.M = thresholdModel limit next) : ReachTransport src t.model.M := by
  obtain ⟨reset,_,_,preds⟩ := threshold_fixed v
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

theorem CorrespondsIn.reach_file
    (c : CorrespondsIn (name := d.selection.key) m.extent (d.graph (m.ownedDecl o h b ss e)) src ps t)
    (v : Valid (d.graph (m.ownedDecl o h b ss e)) d.selection.key src)
    (model : t.model.M = Capture.target next) : ReachTransport src t.model.M :=
  CorrespondsIn.reach_threshold (limit := 2) (d := d) (o := o) (h := h)
    (m := m) (b := b) (ss := ss) (e := e) c v model

theorem CorrespondsIn.reach_body
    (c : CorrespondsIn m.extent (m.input b ss e) src ps t)
    (v : Valid (m.input b ss e) "demo" src)
    (model : t.model.M = Capture.target next) : ReachTransport src t.model.M :=
  CorrespondsIn.reach_file (d := .standard) (o := 42) (h := .standard)
    (m := m) (b := b) (ss := ss) (e := e) c v model

/-- Safety uses only complete reachable expansions. A surviving raw
successor at a failed origin does not discharge that obligation. -/
theorem CorrespondsIn.safety_threshold
    (c : CorrespondsIn (name := d.selection.key) m.extent (d.graph (m.threshold limit o h b ss e)) src ps t)
    (v : Valid (d.graph (m.threshold limit o h b ss e)) d.selection.key src)
    (model : t.model.M = thresholdModel limit next) :
    t.model.M.GlobalC ∧ ReachTransport src t.model.M ∧
      ((∀ r, sourceReach src r →
        predicate src.layout src.invariant r = some true ∧
        ∃ rows, expansion (successors src r) = some rows ∧ rows ≠ []) ↔ SafeC t.model.M) := by
  have paths := c.reach_threshold v model
  obtain ⟨_,_,_,preds⟩ := threshold_fixed v
  have localAt (n : Int) : t.model.M.LocalC (.int n) ↔
      predicate src.layout src.invariant (row "n" n) = some true ∧
      ∃ rows, expansion (successors src (row "n" n)) = some rows ∧ rows ≠ [] := by
    rw [c.expansion_agreement.enabled, (preds n).2, model]
    have holds : (thresholdModel limit next).Holds (.int n) ↔ some (decide (n < limit)) = some true := by
      change (∀ φ ∈ [(thresholdTerm limit).e], (thresholdModel limit next).ev (targetEnv n) φ = _) ↔ _
      rw [List.forall_mem_singleton]
      rw [threshold_eval (threshold_fits v)]
      simp
    have free (s : Val) : (thresholdModel limit next).StepOk (.int n) s := by
      have keep : (thresholdModel limit next).inModel (.int n) s = some true := rfl
      simp only [Model.StepOk,keep]
      exact ⟨by decide,(fun nope => by cases nope),fun _ φ mem => by cases mem⟩
    exact ⟨fun h => ⟨holds.mp h.2.1,h.1,h.2.2.1⟩,
      fun h => ⟨h.2.1,holds.mpr h.1,h.2.2,fun s _ => free s⟩⟩
  have global : t.model.M.GlobalC := by
    rw [model]
    refine ⟨⟨(fun _ mem => by cases mem),rfl,.int 0,List.Mem.head _⟩,⟨.int 0,List.Mem.head _,rfl⟩,?_⟩
    intro s _
    have keep : (thresholdModel limit next).stateIn s = some true := rfl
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

theorem CorrespondsIn.safety_file
    (c : CorrespondsIn (name := d.selection.key) m.extent (d.graph (m.ownedDecl o h b ss e)) src ps t)
    (v : Valid (d.graph (m.ownedDecl o h b ss e)) d.selection.key src)
    (model : t.model.M = Capture.target next) :
    t.model.M.GlobalC ∧ ReachTransport src t.model.M ∧
      ((∀ r, sourceReach src r →
        predicate src.layout src.invariant r = some true ∧
        ∃ rows, expansion (successors src r) = some rows ∧ rows ≠ []) ↔ SafeC t.model.M) :=
  CorrespondsIn.safety_threshold (limit := 2) (d := d) (o := o) (h := h)
    (m := m) (b := b) (ss := ss) (e := e) c v model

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
