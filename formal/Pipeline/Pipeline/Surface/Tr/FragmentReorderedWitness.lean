import Pipeline.Surface.Tr.FragmentReorderedFull

/-! # Experimental F0019 / #248, reordered sources exercising both sides of the requests -/

namespace Pipeline.Surface.Tr.Fragment.Witness
open _root_.Surface

theorem split_covered : ∃ xs : Covered, splitFile.ast.items.flatMap headers = xs.map Sigma.fst := by
  have limit : limitLt.Shape limitHeader :=
    ⟨rfl, rfl, ⟨ident "B" 94, ty "S" 97, ⟨94,98⟩, rfl⟩, ⟨⟨108,118⟩, rfl⟩⟩
  exact ⟨firstVisits 1 ++ [⟨limitHeader, .comparison limitLt limit⟩,
    ⟨shadowHeader, .comparison shadowLt shadow_shape⟩,
    ⟨lateHeader, .literal lateInit rfl (sp := ⟨369,383⟩) rfl⟩], rfl⟩

namespace Renamed

/-- The same request spans as splitFile. Both actions precede the model
and both predicates follow the spec. The state field is q and the step
uses let A = A.q, shadowing its own parameter and a constructor. -/
def copy : FieldCopy :=
  ⟨⟨83,84⟩, ident "q" 85, ⟨83,86⟩, ⟨79,80⟩, ⟨79,80⟩, ⟨79,80⟩, ⟨75,87⟩,
    ident "S" 88, ⟨88,89⟩, ⟨92,93⟩, ident "A" 95, ⟨95,96⟩, ⟨95,96⟩, ⟨88,98⟩⟩

def param : FieldCopy.Base := .named (ident "A" 83) ⟨83,84⟩

def binding : LocalRecord :=
  ⟨⟨ident "S" 138, ⟨138,139⟩, ident "q" 142, 1, ⟨145,146⟩, ⟨138,148⟩⟩,
    ident "B" 145, ⟨145,146⟩, ⟨131,132⟩, ⟨131,132⟩, ⟨131,132⟩, ⟨135,136⟩, ⟨127,137⟩⟩

def actions : ImplItem :=
  {pairedMethods with span := ⟨37,157⟩, items := [
    ⟨false, .action, ident "step" 57, none, [.mk (ident "A" 62) (ty "S" 65) ⟨62,66⟩],
      ty "S" 71, copy.body param.kind ⟨73,100⟩, ⟨50,100⟩, []⟩,
    ⟨false, .action, ident "start" 112, none, [], ty "S" 123,
      binding.body ⟨125,150⟩, ⟨105,150⟩, []⟩]}

def predicates : ImplItem :=
  {pairedMethods with ty := ident "S" 341, span := ⟨336,423⟩, items := [
    ⟨false, .fn, ident "allowed" 352, receiver 360, [], ty "Bool" 369,
      .mk [] (.mk (.unary .not (.mk (.bool false) ⟨377,382⟩)) ⟨376,382⟩) ⟨374,384⟩, ⟨349,384⟩, []⟩,
    ⟨false, .fn, ident "safe" 392, receiver 397, [], ty "Bool" 406,
      .mk [] (.mk (.unary .not (.mk (.unary .not (.mk (.bool true) ⟨415,419⟩)) ⟨414,419⟩))
        ⟨413,419⟩) ⟨411,421⟩, ⟨389,421⟩, []⟩]}

def file : SourceFile :=
  {splitFile with ast := ⟨splitFile.ast.items.take 1 ++ [
    .struct ⟨ident "S" 24, [], [⟨ident "q" 28, ty "Int" 31, ⟨28,34⟩⟩], [], ⟨17,36⟩⟩,
    .impl actions, .model splitPositions.model, .spec splitPositions.spec, .impl predicates]⟩}

def graph : Graph := {splitGraph with files := [file]}

theorem inputs : (∃ src, Valid graph "demo" src) ∧
    ∃ xs : Covered, file.ast.items.flatMap headers = xs.map Sigma.fst := by
  constructor
  · simp only [← bounded_iff, ← Option.isSome_iff_exists]
    decide +kernel
  · exact ⟨[
      ⟨(some actions.ty, actions.items[0]'(by decide)), .copy copy param rfl (sp := ⟨73,100⟩) rfl⟩,
      ⟨(some actions.ty, actions.items[1]'(by decide)), .binding binding rfl (sp := ⟨125,150⟩) rfl⟩,
      ⟨(some predicates.ty, predicates.items[0]'(by decide)), .visit (.predicate rfl
        (outer := ⟨374,384⟩) (nest := .neg ⟨376,382⟩ (.lit false ⟨377,382⟩)) rfl)⟩,
      ⟨(some predicates.ty, predicates.items[1]'(by decide)), .visit (.predicate rfl
        (outer := ⟨411,421⟩) (nest := .neg ⟨413,419⟩ (.neg ⟨414,419⟩ (.lit true ⟨415,419⟩))) rfl)⟩],
      rfl⟩

end Renamed
end Pipeline.Surface.Tr.Fragment.Witness
