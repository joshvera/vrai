import Pipeline.Surface.Tr.Preservation.ChoiceSyntax
import Pipeline.Surface.Tr.FragmentManyCheck

/-! # Experimental #249, movable lexical comparison

The initializer reads the incoming x. The operand tail sees the new
binding. Use the same syntax tree for the range and resolution proofs.
-/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases.LexicalGuard
open _root_.Surface ChoiceList LocalTail

structure GuardSites where
  binder : Nat
  old : Nat
  inner : Nat
  addend : Span
  total : Span
  stmt : Span
  operand : Span
  bound : Span
  cmp : Span
  req : Span

namespace GuardSites

def standard : GuardSites :=
  ⟨155,156,179,⟨158,177⟩,⟨156,177⟩,⟨155,177⟩,⟨154,181⟩,⟨182,183⟩,⟨154,183⟩,⟨154,184⟩⟩

variable (p : GuardSites)

def sum (q : Int) : SExpr :=
  .mk (.binary .add (Witness.ref "x" p.old) (.mk (.int q) p.addend)) p.total

def bindX (q : Int) : SStmt :=
  .let_ (.mk (.path (Witness.path "x" p.binder)) ⟨p.binder,p.binder+1⟩) none (p.sum q) p.stmt

def condition (q b : Int) : SExpr :=
  .mk (.binary .lt (blockAt p.operand ([p.bindX q],Witness.ref "x" p.inner))
    (.mk (.int b) p.bound)) p.cmp

def arms (q b : Int) := [result 143 1,
  blockAt ⟨153,197⟩ ([.require (p.condition q b) p.req],readX 185),readX 198]

def marks : Writes :=
  ⟨[(p.cmp,.flag),(p.bound,.number),(p.operand,.number),(⟨p.inner,p.inner+1⟩,.number),
    (p.total,.number),(p.addend,.number),(⟨p.old,p.old+1⟩,.number)],
   [(⟨p.inner,p.inner+1⟩,"x"),(⟨p.old,p.old+1⟩,"x")]⟩

def writes : Writes :=
  (⟨returned 143,[]⟩ : Writes).thenWrite
    ((p.marks.thenWrite (localResult 185)).thenWrite (localResult 198))

private theorem shape {rule : Inner.Rules} (q b : Int)
    (old : (rule ["x"]).localName "x") (inner : (rule ["x","x"]).localName "x") :
    Many.Test ["x"] rule (p.condition q b) p.marks 5 := by
  let bind : Sequential.Binding :=
    ⟨Witness.ident "x" p.binder,⟨p.binder,p.binder+1⟩,⟨p.binder,p.binder+1⟩,p.sum q,p.stmt⟩
  let x : LocalRef := ⟨Witness.ident "x" p.old,⟨p.old,p.old+1⟩,⟨p.old,p.old+1⟩⟩
  let y : LocalRef := ⟨Witness.ident "x" p.inner,⟨p.inner,p.inner+1⟩,⟨p.inner,p.inner+1⟩⟩
  refine Many.Test.compare (op := .lt) (rule := rule) (ns := ["x"]) p.cmp (.inl rfl)
    (.block p.operand p.operand (.step bind (by trivial)
      (.pair p.total (.inl rfl) rfl (.base (.base (.use x old)))
        (.base (.base (.lit q p.addend))))
      (.last (e := y.name) (List.Mem.head _) (.base (.base (.use y inner))))))
    (.base (.base (.lit b p.bound)))

theorem block_test {s : Schema} {h : Header} (q b : Int) :
    Many.Test ["x"] (Scope.resolved s h) (p.condition q b) p.marks 5 :=
  p.shape (rule := Scope.resolved s h) q b (List.Mem.head _) (List.Mem.head _)

theorem fits {r : Span} {q b} (loc : Syntax.Located r (p.condition q b)) : Fits r p.marks :=
  Sequential.widen ((p.shape (rule := Inner.syntaxRules) q b trivial trivial).ranges loc)
    (Mixed.within loc)

theorem standard_loc (q b : Int) : Syntax.Located ⟨153,185⟩ (standard.condition q b) :=
  ⟨6,⟨154,183⟩,rfl,by unfold Syntax.Inside; decide⟩

end GuardSites
end Pipeline.Surface.Tr.Fragment.Preservation.Cases.LexicalGuard
