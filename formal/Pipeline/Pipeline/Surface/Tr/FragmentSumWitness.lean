import Pipeline.Surface.Tr.FragmentLeafWitness

/-! # Experimental F0019 / #248, arithmetic over grouped integer locals -/

namespace Pipeline.Surface.Tr.Fragment.Witness.SumGuard
open _root_.Surface LocalTail
open Compare (graphWith stepWith)
open SideGuard (withTest localsXY withMarks wrap)
open LocalGuards.Leaves (Plan Coverage)

inductive Shape where
  | left | right | plus | minus

def stop : Shape → Nat
  | .left | .right => 162
  | .plus | .minus => 164

def groupAt (y : String) (a : Nat) := wrap (ref y (a+1)) ⟨a,a+3⟩

def chain (op : _root_.Surface.BinaryOp) (y : String) : SExpr :=
  .mk (.binary op
    (.mk (.binary op (.mk (.int 1) ⟨155,156⟩) (groupAt y 157)) ⟨155,160⟩)
    (.mk (.int 3) ⟨161,162⟩)) ⟨155,162⟩

def lhs (y : String) : Shape → SExpr
  | .left => .mk (.binary .add (groupAt y 155) (.mk (.int 1) ⟨159,160⟩)) ⟨155,160⟩
  | .right => .mk (.int 2) ⟨155,156⟩
  | .plus => chain .add y
  | .minus => chain .sub y

def rhs (y : String) : Shape → SExpr
  | .left => .mk (.int 2) ⟨161,162⟩
  | .right => .mk (.binary .add (.mk (.int 1) ⟨157,158⟩) (groupAt y 159)) ⟨157,162⟩
  | .plus | .minus => .mk (.int 2) ⟨163,164⟩

def test (k : Shape) (y : String) : SExpr :=
  .mk (.binary .lt (lhs y k) (rhs y k)) ⟨155,stop k⟩

def guards (k : Shape) := withTest "x" (test k "y") (stop k) 178
def graph (k : Shape) := graphWith (guards k)
def stepHeader (k : Shape) := stepWith (guards k)

theorem valid (k : Shape) : ∃ src, Valid (graph k) "demo" src := by
  simp only [← bounded_iff,← Option.isSome_iff_exists]
  cases k <;> decide +kernel

def invalid (k : Shape) (flag : Bool) := graphWith
  (withTest (if flag then "y" else "x") (test k (if flag then "y" else "x")) (stop k) 178)

theorem rejected (k : Shape) (flag : Bool) :
    wellFormed (invalid k flag) ∧ (read (invalid k flag) "demo").isNone := by
  cases k <;> cases flag <;> decide +kernel

theorem fresh (k : Shape) : ¬ Guarded.Prior (stepHeader k) := by
  have shape : (stepHeader k).2.body =
      .mk (guards k) (.mk .selfValue ⟨180,184⟩) ⟨112,233⟩ := rfl
  exact Guarded.outside rfl shape

/-- Reverse execution order. On the flattened spine addition visits
the literal first, subtraction defers it. Neither writes 155..160. -/
def ordered : Shape → Writes
  | .left => ⟨[(⟨155,162⟩,.flag),(⟨161,162⟩,.number),(⟨155,160⟩,.number),
      (⟨159,160⟩,.number),(⟨155,158⟩,.number),(⟨156,157⟩,.number)],[(⟨156,157⟩,"y")]⟩
  | .right => ⟨[(⟨155,162⟩,.flag),(⟨155,156⟩,.number),(⟨157,162⟩,.number),
      (⟨157,158⟩,.number),(⟨159,162⟩,.number),(⟨160,161⟩,.number)],[(⟨160,161⟩,"y")]⟩
  | .plus => ⟨[(⟨155,164⟩,.flag),(⟨163,164⟩,.number),(⟨155,162⟩,.number),
      (⟨161,162⟩,.number),(⟨157,160⟩,.number),(⟨158,159⟩,.number),(⟨155,156⟩,.number)],[(⟨158,159⟩,"y")]⟩
  | .minus => ⟨[(⟨155,164⟩,.flag),(⟨163,164⟩,.number),(⟨155,162⟩,.number),
      (⟨161,162⟩,.number),(⟨155,156⟩,.number),(⟨157,160⟩,.number),(⟨158,159⟩,.number)],[(⟨158,159⟩,"y")]⟩

def height : Shape → Nat
  | .left | .right => 4
  | .plus | .minus => 5

theorem order (k : Shape) :
    Fusion.Formula localsXY (test k "y") (ordered k) (ordered k) (height k) := by
  cases k with
  | left =>
    exact .wrapped _ (.inl rfl) rfl
      (.arith _ (.inl rfl) rfl (.group _ _ (.number (.use (Seq.useAt "y" 156) (by exact .head _))))
        (.number (.lit _ _))) (.number (.lit _ _))
  | right =>
    exact .wrapped _ (.inl rfl) rfl (.number (.lit _ _))
      (.arith _ (.inl rfl) rfl (.number (.lit _ _))
        (.group _ _ (.number (.use (Seq.useAt "y" 160) (by exact .head _)))))
  | plus =>
    exact .wrapped _ (.inl rfl) rfl
      (.arith _ (.inl rfl) rfl (.arith _ (.inl rfl) rfl (.number (.lit _ _))
        (.group _ _ (.number (.use (Seq.useAt "y" 158) (by exact .head _)))))
        (.number (.lit _ _))) (.number (.lit _ _))
  | minus =>
    exact .wrapped _ (.inl rfl) rfl
      (.arith _ (.inr rfl) rfl (.arith _ (.inr rfl) rfl (.number (.lit _ _))
        (.group _ _ (.number (.use (Seq.useAt "y" 158) (by exact .head _)))))
        (.number (.lit _ _))) (.number (.lit _ _))

def marks (k : Shape) := withMarks (ordered k) (stop k) 178

theorem coverage (k : Shape) : Coverage (graph k) := by
  apply LeafGuard.coverNumbers (bs := [BlendGuard.second "y"]) (l := lhs "y" k) (r := rhs "y" k)
    (Seq.useAt "x" 153) ⟨155,stop k⟩ ⟨153,stop k⟩ ⟨125,178⟩ ⟨125,178⟩ ⟨116,179⟩
  cases k <;> rfl

theorem positions {s h k w} (plan : Plan s h ⟨180,184⟩ (guards k) w) :
    w = marks k :=
  SideGuard.ltMarks (stop := stop k) (close := 178) (order k) plan

end Pipeline.Surface.Tr.Fragment.Witness.SumGuard
