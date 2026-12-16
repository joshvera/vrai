import Pipeline.Surface.Tr.FragmentReceiverGuards

/-! # Experimental F0019 / #248, one suffix induction for both kinds of guard -/

namespace Pipeline.Surface.Tr.Fragment.ReceiverGuards
open _root_.Surface _root_.Surface.Check Syntax TypedTLA Mixed LocalTail CoveredBody
open CompareGuards (atFuel)
open Scope (Seen)
open LocalGuards (Recorded)

variable {s : Schema} {h : Header} {ss : List SStmt} {sp p : Span} {w : Writes}
  {last : St} {id : Nat}

/-- Both consumers use the same locations, exact writes and sibling order.
The checker passes its updated tables to the tail. Translation reads both
parts from a single final state, without assuming that it is the entry state. -/
theorem Plan.visit (plan : Plan s h sp ss w) (loc : Suffix p ss (.mk .selfValue sp))
    (has : h.2.selfParam.isSome = true) (small : Annotated.cost ss ≤ 256) :
    Fits p w ∧
    (∀ {st id outer}, Ready s h id st w.types → PlainScope st →
      (Check.stepBlock (.mk ss (.mk .selfValue sp) outer) (.def_ id)).run st =
        .ok ((),write id (headerKey h) st w.types w.names)) ∧
    (∀ {last id k}, PlainScope last → NamedLt.Plain last → Scalar s id last →
      (∀ q, Inside p q → bvAt (NamedLt.bound h last) q = none) →
      Seen id (NamedLt.bound h last) w → budget ss ≤ k → ∃ t, atFuel h last ss sp k = .ok t) := by
  induction plan generalizing p with
  | done =>
    have base : Annotated.Plan sp [] ⟨[(sp,.state)],[]⟩ := .done
    exact ⟨base.range (s := s) (h := h) loc,fun slots scope => base.run loc scope has slots small,
      fun scope plain scalar safe seen room =>
        base.render loc scope has plain scalar safe seen room⟩
  | @guard c q tail u v head _ ih =>
    cases c
    obtain ⟨here,_,sub,sep,later⟩ := SuffixAt.require loc
    obtain ⟨fit,run,render⟩ := ih later (by rw [Annotated.cost] at small; omega)
    refine ⟨(head.range here).concat fit here.span sub sep,?_,?_⟩
    · intro st id outer slots scope
      have fresh : Ready s h id st (v.types ++ u.types) := slots
      unfold Check.stepBlock at run ⊢
      rw [head.consume scope here fresh.append.1 has small,
        run (st := write id (headerKey h) st u.types u.names)
          ((fresh.locals u.names).append.2) (Annotated.scope_write scope _ _ _ _)]
      simp only [Writes.thenWrite,write_append]
    · intro last id k scope plain scalar safe seen room
      rw [budget] at room
      obtain ⟨d,rfl⟩ : ∃ j, k = j+2 := ⟨k-2,by omega⟩
      obtain ⟨x,guardTerm⟩ := head.render scope here has plain scalar safe seen.seq.1
        (d := d) (by omega)
      obtain ⟨y,suffix⟩ := render scope plain scalar (fun q i => safe q (sub.trans i))
        seen.seq.2 (k := d+1) (by omega)
      refine ⟨(Alg.act .empty .int).req x y,?_⟩
      unfold atFuel at suffix ⊢
      rw [trBlockA.eq_def]
      simp only [BoolTree.atBool guardTerm,suffix]
      rfl

theorem Plan.advance {outer} (plan : Plan s h sp ss w) (small : Annotated.cost ss ≤ 256)
    (has : h.2.selfParam.isSome = true) (act : h.2.kind = .action)
    (shape : h.2.body = .mk ss (.mk .selfValue sp) outer) :
    Variant.Advance s h (TypedChain.After h (Recorded s h w)) :=
  LocalGuards.advanceScoped has act shape (fun loc => (plan.visit loc has small).1)
    (fun loc slots scope => (plan.visit loc has small).2.1 slots scope)

theorem Plan.finish {outer} (plan : Plan s h sp ss w) (small : Annotated.cost ss ≤ 256)
    (recorded : Recorded s h w last) (shape : h.2.body = .mk ss (.mk .selfValue sp) outer)
    (scope : PlainScope last) (has : h.2.selfParam.isSome = true)
    (plain : NamedLt.Plain last) (scalar : Scalar s id last)
    (owner : last.names.get? s.state = some (.def_ id))
    {k} (room : budget ss ≤ k) : ∃ t, atFuel h last ss sp k = .ok t := by
  obtain ⟨j,st,hs,ready,name,_,_,body,range,seen,_⟩ := recorded
  cases name.symm.trans owner
  obtain ⟨_,sub,loc⟩ := (ready.inputs _ (.head _)).1.suffix shape
  exact (plan.visit loc has small).2.2 scope plain scalar
    (fun q i => written_no_bv range.1 ready body plain scalar (sub.trans i)) seen room

end Pipeline.Surface.Tr.Fragment.ReceiverGuards
