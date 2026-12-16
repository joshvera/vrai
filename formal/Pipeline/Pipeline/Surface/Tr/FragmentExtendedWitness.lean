import Pipeline.Surface.Tr.FragmentExtendedTerms
import Pipeline.Surface.Tr.FragmentTermWitness

/-! # Experimental F0019 / #248, a strict extension of the covered family -/

namespace Pipeline.Surface.Tr.Fragment

theorem ReceiverLt.outside {h : Header} {r : FieldLt} (form : ReceiverLt.Form r h)
    (fn : h.2.kind = .fn) (self : h.2.selfParam.isSome = true) :
    ¬ Nonempty (CoveredBody h) := by
  rintro ⟨c⟩
  cases c with
  | literal _ act | binding _ act | copy _ _ act => cases act.symm.trans fn
  | comparison _ shape => simp [shape.self] at self
  | visit v =>
    cases v with
    | receiver act | parameter act => cases act.symm.trans fn
    | predicate _ shape nest =>
      obtain ⟨_, body⟩ := form
      cases nest <;> rw [body] at shape <;> unfold FieldLt.term at shape <;> cases shape

namespace Witness.Receiver
open _root_.Surface Inventory

def model : ModelItem := ⟨ident "tiny" 6, none, [
  .set (ident "constraints" 13)
    (.mk (.path ⟨[ident "Box" 25, ident "__law_x" 30], 25,37⟩) ⟨25,37⟩) ⟨13,38⟩,
  .spec (path "pathfinder" 46) ⟨39,57⟩,
  .set (ident "invariants" 58)
    (.mk (.seq [.mk (.path ⟨[ident "Box" 72, ident "plain" 77], 72,82⟩) ⟨72,82⟩]) ⟨71,83⟩)
    ⟨58,84⟩], ⟨0,86⟩⟩

def spec : SpecItem := ⟨ident "pathfinder" 359, [
  .set (ident "next" 372) (ref "__law_advance" 379) ⟨372,393⟩,
  .set (ident "init" 394) (ref "__law_reset" 401) ⟨394,413⟩], ⟨354,415⟩⟩

def three : FieldLt := ⟨⟨293,297⟩, ident "count" 298, ⟨293,303⟩, 3, ⟨306,307⟩, ⟨293,307⟩⟩
def four : FieldLt := ⟨⟨335,339⟩, ident "count" 340, ⟨335,345⟩, 4, ⟨348,349⟩, ⟨335,349⟩⟩

def allow : _root_.Surface.FnItem := ⟨false, .fn, ident "__law_x" 269, receiver 277, [],
  ty "Bool" 286, .mk [] (three.term .selfValue) ⟨291,309⟩, ⟨266,309⟩, []⟩

def safe : _root_.Surface.FnItem := ⟨false, .fn, ident "plain" 313, receiver 319, [],
  ty "Bool" 328, .mk [] (four.term .selfValue) ⟨333,351⟩, ⟨310,351⟩, []⟩

def impl : ImplItem :=
  { ty := ident "Box" 260, typeParams := [], traitPath := none, traitArgs := [], tyArgs := []
    span := ⟨255,353⟩, items := [allow,safe] }

def file : SourceFile := ⟨"recv.spock", some "recv", ⟨[
  .model model,
  .struct ⟨ident "Box" 94, [], [⟨ident "count" 100, ty "Int" 107, ⟨100,110⟩⟩], [], ⟨87,112⟩⟩,
  .fn Mono.reset, .fn Mono.advance, .impl impl, .spec spec]⟩⟩

def graph : Graph := ⟨"recv.spock", ".", ["tiny"], [("tiny", none)], [file]⟩

theorem inputs :
    (∃ src, Valid graph "tiny" src) ∧
    (∀ f ∈ graph.files, ∀ h ∈ f.ast.items.flatMap headers, Extended h) ∧
    ¬ (∀ f ∈ graph.files, ∀ h ∈ f.ast.items.flatMap headers, Nonempty (CoveredBody h)) := by
  have a : ReceiverLt.Form three (some impl.ty,allow) := ⟨⟨291,309⟩, rfl⟩
  have b : ReceiverLt.Form four (some impl.ty,safe) := ⟨⟨333,351⟩, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · simp only [← bounded_iff, ← Option.isSome_iff_exists]
    decide +kernel
  · intro f hf
    obtain rfl : f = file := List.mem_singleton.mp hf
    change ∀ h ∈ ([(none,Mono.reset),(none,Mono.advance),(some impl.ty,allow),(some impl.ty,safe)] :
      List Header), Extended h
    simp only [List.forall_mem_cons, List.not_mem_nil]
    exact ⟨.inl ⟨.binding Mono.binding rfl (sp := ⟨141,172⟩) rfl⟩,
      .inl ⟨.copy Mono.copy Mono.param rfl (sp := ⟨211,254⟩) rfl⟩, .inr ⟨_,a⟩, .inr ⟨_,b⟩, fun _ bad => bad.elim⟩
  · intro old
    exact ReceiverLt.outside a rfl rfl (old file (.head _) _ (.tail _ (.tail _ (.head _))))

end Witness.Receiver
end Pipeline.Surface.Tr.Fragment
