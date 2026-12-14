import Pipeline.Surface.Tr.FragmentSumWitness

/-! # Experimental F0019 / #248, fresh and shadowing grouped initializers -/

namespace Pipeline.Surface.Tr.Fragment.Witness.RhsGuard
open _root_.Surface LocalTail
open Compare (graphWith stepWith)
open FlagGuard (literal)
open BlendGuard (second)
open LocalGuards.Leaves (Plan Coverage)

/-- A fresh z reads y in the left group. Rebinding y uses the old
integer on the right of subtraction, then reads the new y in the tail. -/
def name (shadow : Bool) := if shadow then "y" else "z"

def rhs (shadow : Bool) (x : String) : SExpr :=
  if shadow then .mk (.binary .sub (.mk (.int 1) ⟨158,159⟩)
    (SumGuard.groupAt x 160)) ⟨158,163⟩
  else .mk (.binary .add (SumGuard.groupAt x 158)
    (.mk (.int 1) ⟨162,163⟩)) ⟨158,163⟩

def bindAt (shadow : Bool) (x : String) : Sequential.Binding :=
  ⟨ident (name shadow) 155,⟨155,156⟩,⟨155,156⟩,rhs shadow x,⟨152,164⟩⟩

def block (b : Sequential.Binding) (y : String) : List SStmt :=
  [.require (.mk (.block (.mk [literal.stmt,(second "y").stmt,b.stmt]
    (LeafGuard.pair 165 "x" y) ⟨125,178⟩)) ⟨125,178⟩) ⟨116,179⟩]

def guards (shadow : Bool) := block (bindAt shadow "y") (name shadow)
def graph (shadow : Bool) := graphWith (guards shadow)
def stepHeader (shadow : Bool) := stepWith (guards shadow)

theorem valid (shadow : Bool) : ∃ src, Valid (graph shadow) "demo" src := by
  simp only [← bounded_iff,← Option.isSome_iff_exists]
  cases shadow <;> decide +kernel

/-- A fresh binder cannot see itself. The other substitutions put a
Boolean in an integer position, before or after binding. -/
def invalid (shadow tail : Bool) := graphWith (if tail then block (bindAt shadow "y") "x"
  else block (bindAt shadow (if shadow then "x" else "z")) (name shadow))

theorem rejected (shadow tail : Bool) :
    wellFormed (invalid shadow tail) ∧ (read (invalid shadow tail) "demo").isNone := by
  cases shadow <;> cases tail <;> decide +kernel

theorem fresh (shadow : Bool) : ¬ Guarded.Prior (stepHeader shadow) := by
  have shape : (stepHeader shadow).2.body =
      .mk (guards shadow) (.mk .selfValue ⟨180,184⟩) ⟨112,233⟩ := rfl
  exact Guarded.outside rfl shape

private theorem noDual {b : Sequential.Binding} {a y w} (tree : DualTail.Tree
    [literal.stmt,(second "y").stmt,b.stmt] (LeafGuard.pair a "x" y) w) : False := by
  cases tree with
  | previous old => exact LeafGuard.oldPrefix old
  | mixed old =>
    generalize eq : literal.stmt = st at old
    cases old with | step _ _ _ more =>
    generalize eq' : (second "y").stmt = st' at more
    cases more with | step _ _ _ last =>
    generalize eq'' : b.stmt = st'' at last
    cases last with | step _ _ _ final =>
    cases final with | done tail =>
    cases tail with
    | test t => cases t with | compare _ bad => rcases bad with h | ⟨h,_⟩ <;> contradiction
    | flag t => cases t with | conj _ _ r => cases r

theorem coverage (shadow : Bool) : Coverage (graph shadow) := by
  apply LeafGuard.coverNumbers (bs := [second "y",bindAt shadow "y"])
    (l := ref (name shadow) 167) (r := .mk (.int 2) ⟨169,170⟩)
    (Seq.useAt "x" 165) ⟨167,170⟩ ⟨165,170⟩ ⟨125,178⟩ ⟨125,178⟩ ⟨116,179⟩
  cases shadow <;> rfl

def first (shadow : Bool) : Writes :=
  let i := if shadow then 161 else 159
  let j := if shadow then 158 else 162
  ⟨[(⟨158,163⟩,.number),(⟨j,j+1⟩,.number),(⟨i-1,i+2⟩,.number),(⟨i,i+1⟩,.number)],
    [(⟨i,i+1⟩,"y")]⟩

theorem order (shadow : Bool) :
    ∃ flat, Fusion.Side SideGuard.localsXY 16 (rhs shadow "y") (first shadow) flat 3 := by
  cases shadow
  · exact ⟨_,.arith _ (.inl rfl) rfl
      (.group _ _ (.number (.use (Seq.useAt "y" 159) (by exact .head _)))) (.number (.lit _ _))⟩
  · exact ⟨_,.arith _ (.inr rfl) rfl (.number (.lit _ _))
      (.group _ _ (.number (.use (Seq.useAt "y" 161) (by exact .head _))))⟩

def marks (shadow : Bool) : Writes :=
  ⟨[(⟨180,184⟩,.state),(⟨125,178⟩,.flag),(⟨165,170⟩,.flag),(⟨167,170⟩,.flag),
    (⟨169,170⟩,.number),(⟨167,168⟩,.number),(⟨165,166⟩,.flag)] ++ (first shadow).types ++
    [(⟨149,150⟩,.number),(⟨135,139⟩,.flag)],
    [(⟨167,168⟩,name shadow),(⟨165,166⟩,"x")] ++ (first shadow).names⟩

def marksAt (a : Nat) (y : String) (u : Writes) : Writes :=
  let p := (ident y (a+2)).span
  let num := Expr.mk (.int 2) ⟨a+4,a+5⟩
  let cmp := visits (ref y (a+2)) num ⟨[(p,.number)],[(p,y)]⟩ ⟨[(num.sp,.number)],[]⟩
  ⟨[(⟨180,184⟩,.state),(⟨125,178⟩,.flag),(⟨a,a+5⟩,.flag),(⟨a+2,a+5⟩,.flag)] ++
    cmp.types ++ [(⟨a,a+1⟩,.flag)] ++ u.types ++ [(⟨149,150⟩,.number),(⟨135,139⟩,.flag)],
    cmp.names ++ [(⟨a,a+1⟩,"x")] ++ u.names⟩

/-- The same recording argument works for any supported arithmetic
initializer followed by the mixed test of the newly bound variable. -/
theorem arithmeticMarks {s h w u f n l r p} {op : _root_.Surface.BinaryOp}
    (b : Sequential.Binding) (a : Nat) (kind : op = .add ∨ op = .sub)
    (shape : b.value = .mk (.binary op l r) p)
    (expected : Fusion.Side SideGuard.localsXY 16 b.value u f n)
    (plan : Plan s h ⟨180,184⟩ [.require (.mk (.block (.mk [literal.stmt,(second "y").stmt,b.stmt]
      (LeafGuard.pair a "x" b.binder.text) ⟨125,178⟩)) ⟨125,178⟩) ⟨116,179⟩] w) :
    w = marksAt a b.binder.text u := by
  cases plan with | guard head last =>
  cases last
  obtain ⟨_,_,more,rfl⟩ := LeafGuard.prefixMarks head (fun _ => noDual)
  obtain ⟨k,_,_,_,init,tail,rfl⟩ := LeafGuard.split (b := b) more
  cases k with
  | flag =>
    cases init with | flag t =>
    rw [shape] at t
    rcases kind with rfl | rfl <;> cases t with
    | wrapped _ op => rcases op with h | h <;> contradiction
    | test cmp => cases cmp with | compare _ bad => rcases bad with h | ⟨h,_⟩ <;> contradiction
  | num =>
    obtain ⟨_,tree⟩ := Fusion.Value.numeric.mp init
    rw [(tree.unique expected).1]
    cases tail with | done val =>
    cases val with | flag t =>
    cases t with
    | test cmp => cases cmp with | compare _ bad => rcases bad with h | ⟨h,_⟩ <;> contradiction
    | wrapped _ op => rcases op with h | h <;> contradiction
    | conj _ left right =>
      obtain ⟨rfl,rfl⟩ := LeafGuard.pathMark left
      rw [right.lt_unique (σ := DualTail.push SideGuard.localsXY b.binder.text .num)
        (.test (.compare _ (.inl rfl) (.use (Seq.useAt b.binder.text (a+2)) (by exact .head _)) (.lit _ _)))]
      simp [marksAt,Writes.mark,Writes.thenWrite]
      exact ⟨rfl,rfl⟩

theorem positions {s h shadow w} (plan : Plan s h ⟨180,184⟩ (guards shadow) w) :
    w = marks shadow := by
  obtain ⟨_,tree⟩ := order shadow
  cases shadow
  · exact arithmeticMarks (bindAt false "y") 165 (.inl rfl) rfl tree plan
  · exact arithmeticMarks (bindAt true "y") 165 (.inr rfl) rfl tree plan

end Pipeline.Surface.Tr.Fragment.Witness.RhsGuard
