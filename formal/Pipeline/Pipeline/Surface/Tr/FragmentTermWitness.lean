import Pipeline.Surface.Tr.FragmentTermBodies

/-! # Experimental F0019 / #248, synthetic recordings on independent free declarations -/

namespace Pipeline.Surface.Tr.Fragment.Witness.Mono
open _root_.Surface

def model : ModelItem := ⟨ident "tiny" 6, none, [
  .set (ident "constraints" 13) (ref "__law_rule" 27) ⟨13,38⟩,
  .spec (path "pathfinder" 46) ⟨39,57⟩,
  .set (ident "invariants" 58) (.mk (.seq [ref "__law_rule" 72]) ⟨71,83⟩) ⟨58,84⟩], ⟨0,86⟩⟩

def spec : SpecItem := ⟨ident "pathfinder" 310, [
  .set (ident "next" 323) (ref "__law_advance" 330) ⟨323,344⟩,
  .set (ident "init" 345) (ref "__law_reset" 352) ⟨345,364⟩], ⟨305,366⟩⟩

def binding : LocalRecord :=
  ⟨⟨ident "Box" 154, ⟨154,157⟩, ident "count" 160, 1, ⟨167,168⟩, ⟨154,170⟩⟩,
    ident "x" 167, ⟨167,168⟩, ⟨147,148⟩, ⟨147,148⟩, ⟨147,148⟩, ⟨151,152⟩, ⟨143,153⟩⟩

def copy : FieldCopy :=
  ⟨⟨223,226⟩, ident "count" 227, ⟨223,232⟩, ⟨217,220⟩, ⟨217,220⟩, ⟨217,220⟩,
    ⟨213,233⟩, ident "Box" 234, ⟨234,237⟩, ⟨240,245⟩, ident "old" 247, ⟨247,250⟩,
    ⟨247,250⟩, ⟨234,252⟩⟩

def param : FieldCopy.Base := .named (ident "old" 223) ⟨223,226⟩

def cmp : NamedLt :=
  ⟨⟨⟨289,292⟩, ident "count" 293, ⟨289,298⟩, 2, ⟨301,302⟩, ⟨289,302⟩⟩,
    ident "arg" 289, ⟨289,292⟩⟩

def reset : _root_.Surface.FnItem := ⟨false, .action, ident "__law_reset" 120, none, [],
  ty "Box" 137, binding.body ⟨141,172⟩, ⟨113,172⟩, []⟩

def advance : _root_.Surface.FnItem := ⟨false, .action, ident "__law_advance" 180, none,
  [.mk (ident "old" 194) (ty "Box" 199) ⟨194,202⟩], ty "Box" 207,
  copy.body param.kind ⟨211,254⟩, ⟨173,254⟩, []⟩

def rule : _root_.Surface.FnItem := ⟨false, .fn, ident "__law_rule" 258, none,
  [.mk (ident "arg" 269) (ty "Box" 274) ⟨269,277⟩], ty "Bool" 282,
  .mk [] (cmp.term cmp.kind) ⟨287,304⟩, ⟨255,304⟩, []⟩

def file : SourceFile := ⟨"mono.spock", some "mono", ⟨[
  .model model,
  .struct ⟨ident "Box" 94, [], [⟨ident "count" 100, ty "Int" 107, ⟨100,110⟩⟩], [], ⟨87,112⟩⟩,
  .fn reset, .fn advance, .fn rule, .spec spec]⟩⟩

def graph : Graph := ⟨"mono.spock", ".", ["tiny"], [("tiny", none)], [file]⟩

def bodies : Covered := [
  ⟨(none,reset), .binding binding rfl (sp := ⟨141,172⟩) rfl⟩,
  ⟨(none,advance), .copy copy param rfl (sp := ⟨211,254⟩) rfl⟩,
  ⟨(none,rule), .comparison cmp ⟨rfl, rfl, ⟨ident "arg" 269, ty "Box" 274, ⟨269,277⟩, rfl⟩,
    ⟨⟨287,304⟩, rfl⟩⟩⟩]

/-- Both actions and the shared predicate use the per-key recording
tables. The step shadows its state parameter with the projected field. -/
theorem inputs :
    (∃ src, Valid graph "tiny" src) ∧
    file.ast.items.flatMap headers = bodies.map Sigma.fst ∧
    (file.ast.items.flatMap headers).map (fun h => Check.lawCopy h.1 h.2) = [true,true,true] := by
  refine ⟨?_, rfl, ?_⟩
  · simp only [← bounded_iff, ← Option.isSome_iff_exists]
    decide +kernel
  · decide +kernel

end Pipeline.Surface.Tr.Fragment.Witness.Mono
