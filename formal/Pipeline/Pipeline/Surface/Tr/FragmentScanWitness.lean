import Pipeline.Surface.Tr.FragmentScanFront

/-! # Experimental F0019 / #248, two forms of one shared free predicate -/

namespace Pipeline.Surface.Tr.Fragment.Witness.Shared
open _root_.Surface

def model : ModelItem := ⟨ident "tiny" 6, none, [
  .set (ident "invariants" 13) (.mk (.seq [ref "rule" 27]) ⟨26,32⟩) ⟨13,33⟩,
  .spec (path "pathfinder" 41) ⟨34,52⟩,
  .set (ident "constraints" 53) (ref "rule" 67) ⟨53,72⟩], ⟨0,74⟩⟩

def spec : SpecItem := ⟨ident "pathfinder" 226, [
  .set (ident "next" 239) (ref "advance" 246) ⟨239,254⟩,
  .set (ident "init" 255) (ref "reset" 262) ⟨255,268⟩], ⟨221,270⟩⟩

def record : IntRecord :=
  ⟨ident "Box" 125, ⟨125,128⟩, ident "count" 131, 1, ⟨138,139⟩, ⟨125,141⟩⟩

def reset : _root_.Surface.FnItem := ⟨false, .action, ident "reset" 108, none, [], ty "Box" 119,
  .mk [] record.term ⟨123,143⟩, ⟨101,143⟩, []⟩

def advance : _root_.Surface.FnItem := ⟨false, .action, ident "advance" 151, none,
  [.mk (ident "old" 159) (ty "Box" 164) ⟨159,167⟩], ty "Box" 172,
  .mk [] (ref "old" 178) ⟨176,183⟩, ⟨144,183⟩, []⟩

def rule : _root_.Surface.FnItem := ⟨false, .fn, ident "rule" 187, none,
  [.mk (ident "arg" 192) (ty "Box" 197) ⟨192,200⟩], ty "Bool" 205,
  .mk [] (.mk (.unary .not (.mk (.bool false) ⟨213,218⟩)) ⟨212,218⟩) ⟨210,220⟩, ⟨184,220⟩, []⟩

def file : SourceFile := ⟨"shared.spock", some "shared", ⟨[
  .model model,
  .struct ⟨ident "Box" 82, [], [⟨ident "count" 88, ty "Int" 95, ⟨88,98⟩⟩], [], ⟨75,100⟩⟩,
  .fn reset, .fn advance, .fn rule, .spec spec]⟩⟩

def graph : Graph := ⟨"shared.spock", ".", ["tiny"], [("tiny", none)], [file]⟩

def bodies : Covered := [
  ⟨(none, reset), .literal record rfl (sp := ⟨123,143⟩) rfl⟩,
  ⟨(none, advance), .visit (.parameter rfl (x := ident "old" 178) (p := ⟨178,181⟩)
    (sp := ⟨178,181⟩) (outer := ⟨176,183⟩) rfl)⟩,
  ⟨(none, rule), .visit (.predicate rfl (outer := ⟨210,220⟩)
    (nest := .neg ⟨212,218⟩ (.lit false ⟨213,218⟩)) rfl)⟩]

theorem inputs : ∃ src, Valid graph "tiny" src ∧ src.invariant.path = ["rule"] ∧
    src.invariant.decl.name.text = "rule" ∧ src.constraint.decl.name.text = "rule" := by
  have ok : ((bounded graph "tiny").map fun src => (src.invariant.path,
      src.invariant.decl.name.text, src.constraint.decl.name.text)) = some (["rule"],"rule","rule") := by
    decide +kernel
  obtain ⟨src, hit, eq⟩ := Option.map_eq_some_iff.mp ok
  exact ⟨src, bounded_iff.mp hit, by simpa only [Prod.mk.injEq] using eq⟩

/-- Reversed spec actions, the spec between model settings, implicit
deadlock, and only three declarations for the four request sites. -/
theorem front :
    ∃ src last, Valid graph "tiny" src ∧ Front.run graph "tiny" = .ok last ∧
      (Check.run false).run (Capture.initial graph file model) =
        .ok ({invariants := ["rule"]}, last) ∧
      (Capture.refsFor last "invariants").mapM (refName last) = .ok ["rule"] ∧
      (Capture.refsFor last "constraints").mapM (refName last) = .ok ["rule"] ∧
      deadlockOf last = .ok true ∧ accept graph "tiny" = trFull last := by
  obtain ⟨src,v,pathEq,i,c⟩ := inputs
  obtain ⟨mo,_,_,_,ps,_,_,r,_⟩ := Inventory.front v (f := file) rfl bodies rfl
  have eq : mo = model := List.singleton_inj.mp (r.prepared.models.symm.trans (by rfl))
  subst mo
  have key : Paths.key ps.safe = "rule" := by
    rw [Paths.key, r.prepared.plan.selected.safeName, pathEq]
    rfl
  have run := r.run
  rw [Inventory.checkedInfo, key] at run
  refine ⟨src, _, v, r.front, run, ?_, ?_, r.lower.result.deadlock, r.acceptEq⟩
  · rw [r.lower.result.safe.names, i]
  · rw [r.lower.result.allow.names, c]

end Pipeline.Surface.Tr.Fragment.Witness.Shared
