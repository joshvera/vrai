import Pipeline.Surface.Tr.FragmentTypedFront
import Pipeline.Surface.Tr.FragmentTypedChainWitness

/-! # Experimental F0019 / #248, both typed prefixes and the following invariant -/

namespace Pipeline.Surface.Tr.Fragment.Witness.TypedCopies
open _root_.Surface Variant TypedChain

theorem coverage (rev : Bool) : TypedChain.Coverage (graph rev) := by
  intro f mem
  change f ∈ [Lexical.withGuard (head rev).2] at mem
  obtain rfl := List.mem_singleton.mp mem
  change ∀ h ∈ ([(none,Mono.reset),(none,Mono.advance),head rev,Lexical.later] : List Header), _
  simp only [List.forall_mem_cons,List.not_mem_nil]
  exact ⟨.inl (.inl (.inl ⟨.binding Mono.binding rfl (sp := ⟨141,172⟩) rfl⟩)),
    .inl (.inl (.inl ⟨.copy Mono.copy Mono.param rfl (sp := ⟨211,254⟩) rfl⟩)),
    .inr (shape rev),.inl (.inl (.inr ⟨rfl,rfl⟩)),fun _ bad => bad.elim⟩

theorem checked (rev : Bool) :
    ∃ src last ps, Valid (graph rev) "tiny" src ∧ Front.run (graph rev) "tiny" = .ok last ∧
      Plan src.layout (head rev) ps ∧ Final (head rev) ps last ∧
      ∃ id, Recorded Lexical.later last "E" id (Deep.leafAt 15 (Tags.Nested.left true)) ∧
        Recorded Lexical.later last "E" id (Deep.leafAt 15 (Tags.Nested.right true)) := by
  obtain ⟨src,_,v,_⟩ := planned rev
  obtain ⟨f,_,_,_,_,_,_,_,_,last,r,_,post⟩ := front v (coverage rev)
  have file : Lexical.withGuard (head rev).2 = f := List.singleton_inj.mp r.prepared.file
  subst f
  obtain ⟨ps,plan,final⟩ := (post (head rev) (.tail _ (.tail _ (.head _)))).1 (shape rev)
  refine ⟨src,last,ps,v,r.front,plan,final,?_⟩
  have other : ¬ Shape Lexical.later := by
    rintro ⟨_,ss,l,r,sp,p,body,form⟩
    cases body
    generalize eq : [Tags.Nested.first.stmt] = stmts at form
    cases form with
    | done => contradiction
    | step b path rest =>
      cases b
      cases eq
      obtain ⟨_,_,bad,_⟩ := path
      cases bad
  have old := ((post Lexical.later (.tail _ (.tail _ (.tail _ (.head _))))).2 other).1
  have layout :
      Classify.site src.layout Lexical.later =
        some ("E",Tags.Nested.left true,Tags.Nested.right true) := by
    have tag : (bounded (graph rev) "tiny").map (fun src =>
        anchor src.layout Lexical.later ["x"] 15 (Tags.Nested.left true) (Tags.Nested.right true)) =
        some (some (.tag "E")) := by cases rev <;> decide +kernel
    rw [bounded_iff.mpr v,Option.map_some,Option.some.injEq] at tag
    change (match anchor src.layout Lexical.later ["x"] 15 (Tags.Nested.left true) (Tags.Nested.right true) with
      | some (.tag owner) => some (owner,Tags.Nested.left true,Tags.Nested.right true)
      | _ => none) = _
    rw [tag]
  rw [layout] at old
  exact old

end Pipeline.Surface.Tr.Fragment.Witness.TypedCopies
