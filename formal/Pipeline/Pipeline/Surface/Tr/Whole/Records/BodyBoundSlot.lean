import Pipeline.Surface.Tr.Whole.Records.BodyReplayPath
import Pipeline.Surface.Tr.Whole.Records.BodyDrawSlot

/-! F0019, #440. A bound action dispatches from the final resolution
table. Use the actual checker probe to identify the caller visits
without assuming that dispatch already agreed with the probe. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open BodyLimits (ScanCx Problem)
open BodyLimits.Failure (draw? boundKey keySite Eligible Collision CallForm inherited)
open StatementSlot

variable {c : ScanCx} {e : Expr} {p : Pattern} {ann : Option TypeExpr} {sp : Span}
  {key : String} {i j n : Nat} {leaf : Child} {err : Problem}

private theorem boundSite (hit : boundKey c e = some key) :
    ∃ s, keySite e = some s ∧ BodyLimits.resolved c s = some (.fn key) := by
  unfold boundKey at hit
  cases site : keySite e <;> simp only [site,Bind.bind,Option.bind] at hit
  · contradiction
  split at hit <;> try contradiction
  split at hit <;> try contradiction
  cases hit
  exact ⟨_,rfl,by assumption⟩

theorem boundDispatch (hit : boundKey c e = some key)
    (path : ChildPath i (.job c n (.action e)) j leaf) (gap : Frontier err j leaf) :
    ∃ k fuel child, i = k+1 ∧ n = fuel+1 ∧
      DispatchChild c fuel e child ∧ ChildPath k child j leaf := by
  obtain ⟨_,site,_⟩ := boundSite hit
  cases path with
  | here =>
    cases gap with
    | action more => cases more <;> contradiction
  | down edge rest =>
    cases edge with
    | call step => exact ⟨_,_,_,rfl,rfl,step,rest⟩
    | control other => cases other <;> contradiction
    | returned plain =>
      obtain ⟨_,_⟩ := e
      unfold keySite at site
      dsimp only [Expr.k] at site
      split at site <;> try contradiction
      all_goals simp_all only [Expr.k,BodyLimits.directValue,Bool.false_eq_true]

theorem StatementSlot.ProbedValue.boundInputs {pos recv args}
    (input : ProbedValue c e) (hit : boundKey c e = some key)
    (clean : ∀ s, ¬ Collision c e s) (form : CallForm e pos recv args) :
    (∀ {a}, recv = some a → Replayed c a) ∧
      (∀ {id y}, Arg.mk id y ∈ args → ValueRecording c y) := by
  obtain ⟨s,site,res⟩ := boundSite hit
  have other : inherited c e = false := by
    apply Bool.eq_false_iff.mpr
    exact fun h => clean s ⟨site,.inr ⟨by rw [res]; rfl,h⟩⟩
  cases form with
  | method =>
    exact ⟨fun same => by cases same; exact input.receiver.region.replayed,
      fun mem => input.methodArgument mem⟩
  | function =>
    refine ⟨fun same => by contradiction,?_⟩
    intro id y mem
    unfold keySite at site
    dsimp only [Expr.k] at site
    split at site <;> try contradiction
    all_goals rename_i shape; cases shape
    · have once := input.single (by intro h; cases h)
      exact Arguments.namedArgument once (by intro eq; simp [inherited,Expr.k,eq] at other)
        (by intro eq; simp [inherited,Expr.k,eq] at other) mem
    exact input.genericArgument mem

/-- A positive probe checks each input once. After a negative probe
the receiver is replayed, while the actual arguments are still single visits. -/
theorem StatementSlot.Checked.boundChild (checked : Checked c true (.let_ p ann e sp))
    (ready : Eligible c true p e) (plain : draw? e = none) (hit : boundKey c e = some key)
    (path : ChildPath i (.job c n (.action e)) j leaf) (gap : Frontier err j leaf) :
    ∃ k child, k < i ∧ ChildPath k child j leaf ∧
      (BlockTarget c.st child ∨ ∃ x f, child = .job c f (.value x) ∧
        (ValueRecording c x ∨ Replayed c x)) := by
  obtain ⟨k,fuel,child,rfl,rfl,edge,rest⟩ := boundDispatch hit path gap
  have inputs : ∀ {pos recv args}, CallForm e pos recv args →
      (∀ {x}, recv = some x → ValueRecording c x ∨ Replayed c x) ∧
      (∀ {id x}, Arg.mk id x ∈ args → ValueRecording c x ∨ Replayed c x) := by
    intro pos recv args form
    rcases checked.probeInput plain with ⟨⟨_,_,_,_,run,reg⟩,_⟩ | input
    · obtain ⟨base,actual⟩ := ActionPredicate.Probe.inputs run reg.valid form
      exact ⟨fun eq => .inl ((base eq).fromBody reg),fun mem => .inl ((actual mem).fromBody reg)⟩
    obtain ⟨base,actual⟩ := input.boundInputs hit (ready.key rfl plain) form
    exact ⟨fun eq => .inr (base eq),fun mem => .inl (actual mem)⟩
  rcases ActionPredicate.followInputs (P := fun x => ValueRecording c x ∨ Replayed c x)
      inputs edge rest gap with ⟨⟨miss,_⟩,_⟩ | ⟨_,_,ok,more⟩ | ⟨_,_,_,target,more⟩
  · rw [hit] at miss
    contradiction
  · exact ⟨_,_,Nat.lt_succ_self _,more,.inr ⟨_,_,rfl,ok⟩⟩
  exact ⟨_,_,Nat.lt_succ_self _,more,.inl (.body target)⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
