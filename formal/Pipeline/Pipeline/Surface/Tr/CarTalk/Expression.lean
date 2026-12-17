import Pipeline.Surface.Tr.CarTalk.Recursion
import Pipeline.Surface.Tr.Calls.Helpers

/-! Both applications use the same checked function but different source
sites and exponents. Keep both tuple positions in source order. -/

namespace Pipeline.Surface.Tr.CarTalk
open _root_.Surface TypedTLA Fragment.Calls

def Power.applied (p : Power) (n : Int) : Tm .empty closed .int :=
  Tm.letIn "pow.base" (Tm.intLit 3) (Tm.letIn "pow.exp" (Tm.intLit n) p.inlined)

def Puzzle.expected (p : Puzzle) : Tm .empty closed .bool :=
  Tm.eq (Tm.pair (Tm.sub (p.power.applied p.first) (Tm.intLit 1))
    (Tm.add (Tm.intLit 40) (p.power.applied p.second)))
    (Tm.pair (Tm.intLit p.left) (Tm.intLit p.right))

variable {p : Power} {st : Check.St} {k : Nat} {s a b t : Span} {n : Int}

theorem Reads.application (h : Reads p st) (fn : (s.lo,s.hi) ∈ sites)
    (first : (a.lo,a.hi) ∈ ints) (second : (b.lo,b.hi) ∈ ints) :
    tr (k+37) .empty closed (root st) (CarTalk.invoke s (lit 3 a) (lit n b) t) =
      .ok ⟨.int,p.applied n⟩ := by
  have c : Reads p (root st).st := h
  have site : Resolved (root st) (path "pow" s) t "pow" p.fn 0 [.int,.int] .int :=
    ⟨h.plain _ rfl _,c.resolve (sp := s) rfl (h.calls _ fn),h.decl,rfl,rfl,h.signature,rfl,rfl⟩
  have d : Reads p (outer st).st := h
  have tail : bindParams (k+32) .empty outside (root st) (outer st) [] [] [] [] p.fn.body =
      .ok ⟨.int,p.inlined⟩ := by
    unfold Power.fn bindParams trBlock
    exact d.body (k := k+18) (outerVars st .empty) (h.retry (k := k))
  exact Fragment.Calls.invoke (k := k+34) (args := [.mk none (lit 3 a),.mk none (lit n b)]) site s
    (bindNext (k := k+31) (a := .int) (slots := [.int]) (own := start st)
      (x := ⟨"base",⟨1721,1725⟩⟩) (ty := ty "Int" ⟨1727,1730⟩) (sp := ⟨1721,1730⟩)
      (v := Tm.intLit 3) (c.num (k := k+30) rfl first)
      (bindNext (k := k+30) (a := .int) (slots := []) (own := (start st).bind "base")
        (x := ⟨"exp",⟨1732,1735⟩⟩) (ty := ty "Int" ⟨1737,1740⟩) (sp := ⟨1732,1740⟩)
        (v := Tm.intLit n) (c.num (k := k+29) rfl second) tail))

theorem Reads.pair {l r : SExpr} {x y : Tm .empty closed .int} (h : Reads p st)
    (hl : tr (k+2) .empty closed (root st) l = .ok ⟨.int,x⟩)
    (hr : tr (k+1) .empty closed (root st) r = .ok ⟨.int,y⟩) :
    tr (k+4) .empty closed (root st) (.mk (.tuple [l,r]) s) =
      .ok ⟨pairTy,Tm.pair x y⟩ := by
  rw [tr.eq_def]
  simp only [h.plain (root st) rfl,trList,hl,hr]
  rfl

variable {q : Puzzle}

theorem Reads.expression (h : Reads q.power st) :
    tr 998 .empty closed (root st) q.expression = .ok ⟨.bool,q.expected⟩ := by
  have c : Reads q.power (root st).st := h
  have l : tr 996 .empty closed (root st) q.lhs =
      .ok ⟨pairTy,Tm.pair (Tm.sub (q.power.applied q.first) (Tm.intLit 1))
        (Tm.add (Tm.intLit 40) (q.power.applied q.second))⟩ := by
    apply h.pair
    · exact c.minus _ (c.scalar (sp := ⟨1887,1896⟩) rfl (by decide)) (c.scalar rfl (by decide))
        (h.application (k := 955) (by decide) (by decide) (by decide))
        (atInt (c.num (k := 990) rfl (by decide)))
    · exact c.arith false _ (c.scalar rfl (by decide)) (c.scalar (sp := ⟨1907,1916⟩) rfl (by decide))
        (atInt (c.num (k := 989) rfl (by decide)))
        (atInt (h.application (k := 953) (by decide) (by decide) (by decide)))
  have r : trAt 996 .empty closed (root st) pairTy q.rhs =
      .ok (Tm.pair (Tm.intLit q.left) (Tm.intLit q.right)) := by
    have hit : tr 995 .empty closed (root st) q.rhs =
        .ok ⟨pairTy,Tm.pair (Tm.intLit q.left) (Tm.intLit q.right)⟩ :=
      h.pair (k := 991) (c.num rfl (by decide)) (c.num rfl (by decide))
    rw [trAt.eq_def]
    change (do let t ← tr 995 .empty closed (root st) q.rhs; t.at pairTy "an expression") = _
    rw [hit]; rfl
  apply c.equal _ _ _ l r
  · erw [bvAt,c.typeAt (sp := ⟨1886,1917⟩) rfl h.left]; rfl
  · erw [bvAt,c.typeAt (sp := ⟨1921,1931⟩) rfl h.right]; rfl

end Pipeline.Surface.Tr.CarTalk
