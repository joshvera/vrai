import Pipeline.Surface.Tr.FragmentBoolTreeWitness
import Pipeline.Surface.Tr.FragmentFormulaSite

/-! # Experimental F0019 / #248, left flattening and a right conjunction -/

namespace Pipeline.Surface.Tr.Fragment.Witness.Chain
open _root_.Surface Inventory

def term : _root_.Surface.Expr :=
  let left := _root_.Surface.Expr.mk (.binary .and
    (.mk (.bool true) ⟨212,216⟩) (.mk (.unary .not (.mk (.bool false) ⟨221,226⟩)) ⟨220,226⟩))
    ⟨212,226⟩
  let right := _root_.Surface.Expr.mk (.binary .and
    (.mk (.bool false) ⟨231,236⟩) (.mk (.bool true) ⟨240,244⟩)) ⟨230,245⟩
  .mk (.binary .and left right) ⟨212,245⟩

def writes : List Span :=
  [⟨212,245⟩, ⟨230,245⟩, ⟨240,244⟩, ⟨231,236⟩, ⟨220,226⟩, ⟨221,226⟩, ⟨212,216⟩]

theorem formula : BoolFormula term writes writes.tail 4 :=
  .conj ⟨212,245⟩
    (.conj ⟨212,226⟩ (.lit true ⟨212,216⟩) (.neg ⟨220,226⟩ (.lit false ⟨221,226⟩)))
    (.conj ⟨230,245⟩ (.lit false ⟨231,236⟩) (.lit true ⟨240,244⟩))

def rule : _root_.Surface.FnItem :=
  {Shared.rule with body := .mk [] term ⟨210,247⟩, span := ⟨184,247⟩}

def spec : SpecItem := ⟨ident "pathfinder" 253, [
  .set (ident "next" 266) (ref "advance" 273) ⟨266,281⟩,
  .set (ident "init" 282) (ref "reset" 289) ⟨282,295⟩], ⟨248,297⟩⟩

def file : SourceFile := ⟨"chain.spock", some "chain", ⟨[
  .model Shared.model,
  .struct ⟨ident "Box" 82, [], [⟨ident "count" 88, ty "Int" 95, ⟨88,98⟩⟩], [], ⟨75,100⟩⟩,
  .fn Shared.reset, .fn Shared.advance, .fn rule, .spec spec]⟩⟩

def graph : Graph := ⟨"chain.spock", ".", ["tiny"], [("tiny", none)], [file]⟩

theorem outside : ¬ Branching (none,rule) := by
  intro prev
  rcases prev with smaller | ⟨_,_,_,_,body,tree⟩
  case inr => cases tree <;> cases body
  rcases smaller with old | ⟨r,_,body⟩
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
    (∀ f ∈ graph.files, ∀ h ∈ f.ast.items.flatMap headers, WithFormulas h) ∧
    ¬ (∀ f ∈ graph.files, ∀ h ∈ f.ast.items.flatMap headers, Branching h) := by
  refine ⟨?_, ?_, fun old => outside (old file (.head _) _ (.tail _ (.tail _ (.head _))))⟩
  · simp only [← bounded_iff, ← Option.isSome_iff_exists]
    decide +kernel
  · intro f hf
    obtain rfl : f = file := List.mem_singleton.mp hf
    change ∀ h ∈ ([(none,Shared.reset),(none,Shared.advance),(none,rule)] : List Header), WithFormulas h
    simp only [List.forall_mem_cons, List.not_mem_nil]
    refine ⟨.inl (.inl ⟨.literal Shared.record rfl (sp := ⟨123,143⟩) rfl⟩),
      .inl (.inl ⟨.visit (.parameter rfl (x := ident "old" 178) (p := ⟨178,181⟩)
        (sp := ⟨178,181⟩) (outer := ⟨176,183⟩) rfl)⟩),
      .inr ⟨term, writes, writes.tail, 4, ⟨210,247⟩, rfl, formula⟩,
      fun _ bad => bad.elim⟩

theorem operands :
    ∃ last, Front.run graph "tiny" = .ok last ∧
      let cx := NamedLt.bound (none,rule) last
      cx.tyAtRec cx.unit ⟨212,226⟩ = none ∧
      cx.tyAtRec cx.unit ⟨230,245⟩ = some .bool ∧
      cx.tyAtRec cx.unit ⟨212,245⟩ = some .bool := by
  obtain ⟨⟨src,v⟩,forms,_⟩ := inputs
  have mem : (none,rule) ∈ file.ast.items.flatMap headers := .tail _ (.tail _ (.head _))
  obtain ⟨last,front,read⟩ := formula_reads v (f := file) (.head _) forms mem
    (outer := ⟨210,247⟩) rfl formula
  have skip : (⟨212,226⟩ : Span) ∉ writes := by
    simp only [writes, List.mem_cons, List.not_mem_nil]
    rintro (a|a|a|a|a|a|a|a) <;> cases a
  refine ⟨last,front,?_,?_,?_⟩
  · exact ((read ⟨212,226⟩ (by unfold Syntax.Inside; decide)).resolve_left
      (fun a => skip a.1)).2
  · exact ((read ⟨230,245⟩ (by unfold Syntax.Inside; decide)).resolve_right
      (fun a => a.1 (.tail _ (.head _)))).2
  · exact ((read ⟨212,245⟩ (by unfold Syntax.Inside; decide)).resolve_right
      (fun a => a.1 (.head _))).2

end Pipeline.Surface.Tr.Fragment.Witness.Chain
