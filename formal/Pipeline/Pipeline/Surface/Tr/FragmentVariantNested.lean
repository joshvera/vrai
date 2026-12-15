import Pipeline.Surface.Tr.FragmentVariantVisit
import Pipeline.Surface.Tr.FragmentVariantWitness

/-! # Experimental F0019 / #248, recursive scope and order controls -/

namespace Pipeline.Surface.Tr.Fragment.Witness.Tags.Nested
open _root_.Surface Variant
open _root_.Pipeline.Surface.Tr.Fragment.Witness.Seq (useAt)

def first : Sequential.Binding :=
  ⟨ident "x" 392,⟨392,393⟩,⟨392,393⟩,.mk (.int 2) ⟨396,397⟩,⟨388,398⟩⟩

def localCopy (name : String) (lo : Nat) (x : String) (p : Nat) : Sequential.Binding :=
  let q := Span.mk (lo+4) (lo+4+name.utf8ByteSize)
  ⟨ident name (lo+4),q,q,(useAt x p).name,⟨lo,p+x.utf8ByteSize+1⟩⟩

/-- None temporarily denotes the outer integer. The second scope
rebinds x using that integer before the qualified constructor. -/
def deep : SExpr :=
  let tail := Expr.mk (.path ⟨[ident "E" 450,ident "B" 453],⟨450,454⟩⟩) ⟨450,454⟩
  let inner := Expr.mk (.block (.mk [(localCopy "x" 426 "None" 434).stmt,
    (localCopy "k" 439 "x" 447).stmt] tail ⟨425,455⟩)) ⟨425,455⟩
  .mk (.block (.mk [(localCopy "None" 412 "x" 423).stmt] inner ⟨411,456⟩)) ⟨411,456⟩

def sibling : SExpr :=
  .mk (.block (.mk [(localCopy "k" 461 "x" 469).stmt] (Parens.wrap 474 "None" 2)
    ⟨460,481⟩)) ⟨460,481⟩

def left (rev : Bool) := if rev then Parens.wrap 402 "None" 2 else deep
def right (rev : Bool) := if rev then deep else sibling
def test (rev : Bool) : SExpr := .mk (.binary .eq (left rev) (right rev)) ⟨400,481⟩
def body (rev : Bool) : _root_.Surface.Block := .mk [first.stmt] (test rev) ⟨386,497⟩
def file (rev : Bool) : SourceFile :=
  let f := Tags.file true
  {f with ast := ⟨f.ast.items.take 4 ++ [.impl (Trial.impl (body rev))] ++ f.ast.items.drop 5⟩}
def graph (rev : Bool) := {Trial.graph (body rev) with files := [file rev]}
def header (rev : Bool) : Header := (some (Trial.impl (body rev)).ty,Trial.safe (body rev))
def sites (rev : Bool) (h : Header) : Variant.Site :=
  if h.2.name.text = "plain" then some ("E",left rev,right rev) else none

theorem valid (rev : Bool) : ∃ src, Valid (graph rev) "tiny" src := by
  simp only [← bounded_iff,← Option.isSome_iff_exists]
  cases rev <;> decide +kernel

theorem direction (rev : Bool) :
    rhsFirst 15 (left rev) (right rev) = rev ∧ terminal deep = none ∧
    Variant.gaps 15 ["x"] deep ≠ [] ∧ Deep.gaps 15 ["x"] deep = [] ∧
    Deep.gaps 15 [] deep ≠ [] := by
  cases rev <;> exact ⟨rfl,rfl,by intro bad; contradiction,rfl,by intro bad; contradiction⟩

theorem negative (rev : Bool) :
    (bounded (graph rev) "tiny").map (fun src =>
      let selected := if rev then left rev else right rev
      let infer := fun ns want e => (expr src.layout true 15 ns false want e).map (·.ty)
      let env : Env := [("x",.int),("arg",.state)]
      (infer env (some (.tag "E")) selected,infer env none selected,
        infer (("None",.int) :: env) (some (.tag "E")) selected,
        infer [("arg",.state)] none deep, infer env (some (.tag "F")) selected)) =
      some (some (.tag "E"),none,some .int,none,some (.tag "F")) := by
  cases rev <;> decide +kernel

/-- Context selects a constructor only when the lexical lookup misses.
An integer shadow changes the sort and invalidates the enclosing equality. -/
theorem captured (rev : Bool) :
    (bounded (graph rev) "tiny").map (fun src =>
      (expr src.layout true 16 [("None",.int),("x",.int),("arg",.state)] false
        (some .bool) (test rev)).isSome) = some false := by
  cases rev <;> decide +kernel

end Pipeline.Surface.Tr.Fragment.Witness.Tags.Nested
