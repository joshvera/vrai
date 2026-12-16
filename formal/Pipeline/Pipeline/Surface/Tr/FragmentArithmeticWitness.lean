import Pipeline.Surface.Tr.FragmentArithmeticCoverage
import Pipeline.Surface.Tr.FragmentNumericPrefix

/-! # Experimental F0019 / #248, a parsed comparison with two local bindings

The seriesLimit fixture from the sequential-let checkpoint (21229b24)
selects files[0].ast.items[4].Impl.items[0]. The source and raw export
have SHA256 digests
af015afbf11f9e1259abd1fb0ed1cf14352c47dfa49105a6181a0f4bccad4259 and
d7a14325616873bec8ccde79d3a29f5aa096fc8d6e0a9761f1e71cf2148da0bc.
The function below was compared with that export outside the kernel.
The proofs start at the parsed tree, including its byte spans.
Source bytes [266,369) are

    fn __law_x(arg: Box) -> Bool { let x=1;x<{let y=-9223372036854775808;let x=y;x}+9223372036854775807   }
-/

namespace Pipeline.Surface.Tr.Fragment.Witness.ArithmeticLimit
open _root_.Surface LocalTail Annotated
open Annotated.ArithmeticCoverage (Atom)
open DualTail (empty push)

private def first : Sequential.Binding :=
  ⟨ident "x" 301,⟨301,302⟩,⟨301,302⟩,.mk (.int 1) ⟨303,304⟩,⟨297,305⟩⟩

-- The parser represents the signed minimum as one integer literal.
private def minimum : Sequential.Binding :=
  ⟨ident "y" 312,⟨312,313⟩,⟨312,313⟩,.mk (.int (-9223372036854775808)) ⟨314,334⟩,⟨308,335⟩⟩

private def shadow : Sequential.Binding :=
  ⟨ident "x" 339,⟨339,340⟩,⟨339,340⟩,ref "y" 341,⟨335,343⟩⟩

def rhs : SExpr :=
  let block := Expr.mk (.block (.mk [minimum.stmt,shadow.stmt] (ref "x" 343) ⟨307,345⟩)) ⟨307,345⟩
  .mk (.binary .add block (.mk (.int 9223372036854775807) ⟨346,365⟩)) ⟨307,365⟩

def comparison : SExpr := .mk (.binary .lt (ref "x" 305) rhs) ⟨305,365⟩

def fixture : _root_.Surface.FnItem :=
  ⟨false,.fn,ident "__law_x" 269,none,[.mk (ident "arg" 277) (ty "Box" 282) ⟨277,285⟩],
    ty "Bool" 290,.mk [first.stmt] comparison ⟨295,369⟩,⟨266,369⟩,[]⟩

def scope := push empty first.binder.text .num

theorem placed : Syntax.Placed fixture := rfl

theorem located : Syntax.Located fixture.span comparison :=
  placed.tail (stmts := [first.stmt]) (b := ⟨295,369⟩) rfl

/-- The left reference reads the incoming x. The right block introduces
y, copies y to a local x, and returns that x before adding the maximum. -/
theorem operand : ArithmeticCoverage.Tree Atom scope 2 rhs :=
  .add _
    (.block _ _ (.step minimum (.int _ _) .inferred
      (.step shadow (.numRef _ _ _ (by decide) (by decide)) .inferred
        (.done (.numRef _ _ _ (by decide) (by decide))))))
    (.atom (.int _ _))

theorem recognized (s : Schema) (h : Header) :
    ∃ a, typedPick 16 scope comparison = some (.flag,a) ∧ ScopedValue .flag scope comparison a := by
  have left : ArithmeticCoverage.Tree Atom scope 15 (ref "x" 305) :=
    .atom (.numRef _ _ _ (by decide) (by decide))
  exact left.typedComparison s h 15 ⟨305,365⟩ (.inl rfl) (operand.weaken (by decide))

/-- Fusion's comparison probe accepts the left operand and misses the
two-let right operand. The later arithmetic picker already accepts the
comparison. Omitting the outer x defeats the typed picker. -/
theorem controls :
    Fusion.arithmetic scope 15 (ref "x" 305) = true ∧
    Fusion.arithmetic scope 15 rhs = false ∧
    (arithmeticPick 16 scope comparison).map Prod.fst = some .flag ∧
    typedPick 16 empty comparison = none :=
  ⟨rfl,rfl,rfl,rfl⟩

end Pipeline.Surface.Tr.Fragment.Witness.ArithmeticLimit
