import Pipeline.Surface.Tr.FragmentInferenceWitness
import Pipeline.Surface.Tr.FragmentVariantInputs

/-! # Experimental F0019 / #248, selected tags before and after a local shadow -/

namespace Pipeline.Surface.Tr.Fragment.Witness.Tags
open _root_.Surface Variant
open _root_.Pipeline.Surface.Tr.Fragment.Witness.Seq (useAt)

def bind : Sequential.Binding := ⟨ident "None" 415,⟨415,419⟩,⟨415,419⟩,
  .mk (.int 0) ⟨422,423⟩,⟨410,424⟩⟩
def copy : Sequential.Binding := ⟨ident "k" 429,⟨429,430⟩,⟨429,430⟩,
  (useAt "None" 433).name,⟨425,438⟩⟩

def lhs (rev : Bool) := if rev then Parens.wrap 400 "None" 1 else (useAt "B" 400).name
def rhs (rev : Bool) : SExpr :=
  if rev then
    let tail := Expr.mk (.path ⟨[ident "E" 441,ident "B" 444],⟨441,445⟩⟩) ⟨441,445⟩
    .mk (.block (.mk [bind.stmt,copy.stmt] tail ⟨409,453⟩)) ⟨409,453⟩
  else
    let k : Sequential.Binding :=
      ⟨ident "k" 411,⟨411,412⟩,⟨411,412⟩,.mk (.int 0) ⟨415,416⟩,⟨407,417⟩⟩
    .mk (.block (.mk [k.stmt] (useAt "None" 418).name ⟨405,424⟩)) ⟨405,424⟩

def body (rev : Bool) : _root_.Surface.Block :=
  .mk [] (.mk (.binary .eq (lhs rev) (rhs rev)) (if rev then ⟨399,453⟩ else ⟨400,424⟩)) ⟨386,497⟩

/-- The competing layout has the same width but a different slot for None. -/
def file (rev : Bool) : SourceFile :=
  let f := Trial.file (body rev)
  if rev then {f with ast := ⟨f.ast.items ++ [
    .type ⟨ident "F" 605, [], .variant [⟨ident "X" 611,.none,⟨611,612⟩⟩,
      ⟨ident "None" 615,.none,⟨615,619⟩⟩,⟨ident "Y" 622,.none,⟨622,623⟩⟩],⟨600,632⟩⟩]⟩}
  else f

def graph (rev : Bool) := {Trial.graph (body rev) with files := [file rev]}
def header (rev : Bool) : Header := (some (Trial.impl (body rev)).ty,Trial.safe (body rev))

theorem valid (rev : Bool) : ∃ src, Valid (graph rev) "tiny" src := by
  simp only [← bounded_iff,← Option.isSome_iff_exists]
  cases rev <;> decide +kernel

theorem direction (rev : Bool) :
    rhsFirst 15 (lhs rev) (rhs rev) = rev ∧ gaps 15 [] (lhs rev) ++ gaps 15 [] (rhs rev) = [] := by
  cases rev <;> exact ⟨rfl,rfl⟩

theorem traces (rev : Bool) {src : Source} (v : Valid (graph rev) "tiny" src) :
    ∃ u w a b, Operand src.layout (header rev) [] "E" rev 15 (lhs rev) u a ∧
      Operand src.layout (header rev) [] "E" (!rev) 15 (rhs rev) w b ∧ max a b + 1 ≤ 272 := by
  have mem : header rev ∈ (file rev).ast.items.flatMap headers := by
    cases rev <;> exact .tail _ (.tail _ (.tail _ (.head _)))
  have input : (bounded (graph rev) "tiny").map (fun s =>
      (s.layout.fields,anchor s.layout (header rev) [] 15 (lhs rev) (rhs rev))) =
      some ([("count",.int)],some (.tag "E")) := by cases rev <;> decide +kernel
  rw [bounded_iff.mpr v,Option.map_some,Option.some.injEq,Prod.mk.injEq] at input
  have result := Variant.of_valid (l := lhs rev) (r := rhs rev) (sp := if rev then ⟨399,453⟩ else ⟨400,424⟩)
    (outer := ⟨386,497⟩) v (f := file rev) rfl mem rfl rfl input.1 input.2 (direction rev).2
  rw [(direction rev).1] at result
  exact result

theorem erasure (rev : Bool) :
    (bounded (graph rev) "tiny").map (fun src =>
      let selected := if rev then lhs rev else rhs rev
      let infer := fun w => (expr src.layout true 15 [("arg",.state)] false w selected).map (·.ty)
      (infer (some (.tag "E")),infer none)) = some (some (.tag "E"),none) := by
  cases rev <;> decide +kernel

theorem shadow :
    graph false = Trial.graph Trial.variant ∧
    (bounded (graph true) "tiny").map (fun src =>
      let infer := fun env => (expr src.layout true 14 env false (some (.tag "E")) copy.value).map (·.ty)
      (infer [("None",.int),("arg",.state)],infer [("arg",.state)],
       (src.layout.enums.lookup "E").map (·.idxOf "None"),
       (src.layout.enums.lookup "F").map (·.idxOf "None"))) =
       some (some .int,some (.tag "E"),some 0,some 1) := by
  exact ⟨rfl,by decide +kernel⟩

end Pipeline.Surface.Tr.Fragment.Witness.Tags
