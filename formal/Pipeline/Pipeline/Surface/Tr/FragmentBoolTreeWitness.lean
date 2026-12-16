import Pipeline.Surface.Tr.FragmentExtendedWitness

/-! # Experimental F0019 / #248, a shared predicate with two branching operands -/

namespace Pipeline.Surface.Tr.Fragment.Witness.Tree
open _root_.Surface Inventory

def term : _root_.Surface.Expr :=
  let left := _root_.Surface.Expr.mk (.binary .eq
    (.mk (.bool true) ⟨214,218⟩) (.mk (.bool false) ⟨222,227⟩)) ⟨213,228⟩
  let right := _root_.Surface.Expr.mk (.binary .eq
    (.mk (.bool false) ⟨233,238⟩) (.mk (.unary .not (.mk (.bool true) ⟨243,247⟩)) ⟨242,247⟩))
    ⟨232,248⟩
  .mk (.binary .eq (.mk (.unary .not left) ⟨212,228⟩) right) ⟨212,248⟩

def rule : _root_.Surface.FnItem :=
  {Shared.rule with body := .mk [] term ⟨210,250⟩, span := ⟨184,250⟩}

def spec : SpecItem := ⟨ident "pathfinder" 256, [
  .set (ident "next" 269) (ref "advance" 276) ⟨269,284⟩,
  .set (ident "init" 285) (ref "reset" 292) ⟨285,298⟩], ⟨251,300⟩⟩

def file : SourceFile := ⟨"tree.spock", some "tree", ⟨[
  .model Shared.model,
  .struct ⟨ident "Box" 82, [], [⟨ident "count" 88, ty "Int" 95, ⟨88,98⟩⟩], [], ⟨75,100⟩⟩,
  .fn Shared.reset, .fn Shared.advance, .fn rule, .spec spec]⟩⟩

def graph : Graph := ⟨"tree.spock", ".", ["tiny"], [("tiny", none)], [file]⟩

theorem outside : ¬ Extended (none,rule) := by
  intro prev
  rcases prev with old | ⟨r,_,body⟩
  · obtain ⟨c⟩ := old
    cases c with
    | literal _ act | binding _ act | copy _ _ act => cases act
    | comparison _ shape =>
      obtain ⟨_, body⟩ := shape.body
      cases body
    | visit v =>
      cases v with
      | receiver act | parameter act => cases act
      | predicate _ shape nest => cases nest <;> cases shape
  · cases body

theorem inputs :
    (∃ src, Valid graph "tiny" src) ∧
    (∀ f ∈ graph.files, ∀ h ∈ f.ast.items.flatMap headers, Branching h) ∧
    ¬ (∀ f ∈ graph.files, ∀ h ∈ f.ast.items.flatMap headers, Extended h) := by
  refine ⟨?_, ?_, fun old => outside (old file (.head _) _ (.tail _ (.tail _ (.head _))))⟩
  · simp only [← bounded_iff, ← Option.isSome_iff_exists]
    decide +kernel
  · intro f hf
    obtain rfl : f = file := List.mem_singleton.mp hf
    change ∀ h ∈ ([(none,Shared.reset),(none,Shared.advance),(none,rule)] : List Header), Branching h
    simp only [List.forall_mem_cons, List.not_mem_nil]
    refine ⟨.inl (.inl ⟨.literal Shared.record rfl (sp := ⟨123,143⟩) rfl⟩),
      .inl (.inl ⟨.visit (.parameter rfl (x := ident "old" 178) (p := ⟨178,181⟩)
        (sp := ⟨178,181⟩) (outer := ⟨176,183⟩) rfl)⟩),
      .inr ⟨term, _, _, ⟨210,250⟩, rfl,
        .equal ⟨212,248⟩
          (.neg ⟨212,228⟩ (.equal ⟨213,228⟩ (.lit true ⟨214,218⟩) (.lit false ⟨222,227⟩)))
          (.equal ⟨232,248⟩ (.lit false ⟨233,238⟩) (.neg ⟨242,247⟩ (.lit true ⟨243,247⟩)))⟩,
      fun _ bad => bad.elim⟩

end Pipeline.Surface.Tr.Fragment.Witness.Tree
