import Pipeline.Surface.Tr.FragmentMixedWrites

/-! # Experimental F0019 / #248, continuations of the two integer chain traversals -/

namespace Pipeline.Surface.Tr.Fragment.Mixed
open _root_.Surface _root_.Surface.Check
open BoolFormula (Operands)

variable {d : Nat} {st t u : St} {l r : _root_.Surface.Expr} {sp : Span}
  {a b c f : Option Int} {op : _root_.Surface.BinaryOp}

private theorem ok_bind {α β : Type} {x : α} {k : α → Except Check.Diag β} :
    (Except.ok x >>= k) = k x := rfl

private def addRest (d : Nat) (operand : Check.Ty) (acc : V) (tail : Operands) : Check.M V := do
  let mut acc := acc
  for (r,s) in tail do
    let rv ← exprAt d r (some operand)
    acc ← binaryValuesAt d .add acc rv s
  return acc

private def addScan (d : Nat) (p : _root_.Surface.Expr × Operands) : Check.M V := do
  let (cur,tail) := p
  let acc ← exprAt d cur none
  let operand ← if isBv acc.ty || isDecimal acc.ty then pure acc.ty else do
    expectTy acc.ty .int cur.sp
    pure Check.Ty.int
  addRest d operand acc tail

private def subRest (d : Nat) (acc : V) (tail : Operands) : Check.M V := do
  let mut acc := acc
  for (rAst,s) in tail do
    let (l,r) ← pairRhsAt d acc rAst
    acc ← binaryValuesAt d .sub l r s
  return acc

private def subScan (d : Nat) (p : _root_.Surface.Expr × Operands) : Check.M V := do
  let (cur,tail) := p
  let (firstRhs, firstSpan) := tail.head!
  let (l,r) ← pairAt d cur firstRhs
  let acc ← binaryValuesAt d .sub l r firstSpan
  subRest d acc tail.tail

/-- Reserve the same six levels as an ordinary binary pair. The sum loop
is in binaryAt itself. The difference loop is one call deeper, in typedChainAt. -/
def arithScan (op : _root_.Surface.BinaryOp) (d : Nat) (p : _root_.Surface.Expr × Operands) :=
  if op == .add then addScan (d+5) p else subScan (d+4) p

def arithRest (op : _root_.Surface.BinaryOp) (d : Nat) (tail : Operands) :=
  if op == .add then addRest (d+5) .int {ty := .int} tail else subRest (d+4) {ty := .int} tail

private theorem add_value {d} :
    (binaryValuesAt (d+1) .add {ty := .int,lit := a,negLit := b}
      {ty := .int,lit := c,negLit := f} sp).run st = .ok ({ty := .int},st) := by
  rw [binaryValuesAt]; rfl

private theorem sub_value {d} :
    (binaryValuesAt (d+1) .sub {ty := .int,lit := a,negLit := b}
      {ty := .int,lit := c,negLit := f} sp).run st = .ok ({ty := .int},st) := by
  rw [binaryValuesAt]; rfl

private theorem add_cons (tail : Operands)
    (rhs : (exprAt (d+5) r (some .int)).run st = .ok ({ty := .int,lit := c,negLit := f},t)) :
    (addRest (d+5) .int {ty := .int,lit := a,negLit := b} ((r,sp)::tail)).run st =
      (addRest (d+5) .int {ty := .int} tail).run t := by
  simp only [addRest,List.forIn_cons,StateT.run_bind,rhs,ok_bind,add_value,StateT.run_pure,pure_bind]

theorem sum_start (tail : Operands)
    (lhs : (exprAt (d+5) l none).run st = .ok ({ty := .int,lit := a,negLit := b},t))
    (rhs : (exprAt (d+5) r (some .int)).run t = .ok ({ty := .int,lit := c,negLit := f},u)) :
    (arithScan .add d (l,(r,sp)::tail)).run st = (arithRest .add d tail).run u := by
  change (addScan (d+5) (l,(r,sp)::tail)).run st = (addRest (d+5) .int {ty := .int} tail).run u
  simp only [addScan,StateT.run_bind,lhs,ok_bind,isBv,isDecimal,Bool.false_or,Bool.false_eq_true,↓reduceIte,
    expectTy,compatible_self,pure_bind]
  exact add_cons tail rhs

theorem diff_start (tail : Operands)
    (pair : (pairAt (d+4) l r).run st =
      .ok (({ty := .int,lit := a,negLit := b},{ty := .int,lit := c,negLit := f}),t)) :
    (arithScan .sub d (l,(r,sp)::tail)).run st = (arithRest .sub d tail).run t := by
  change (subScan (d+4) (l,(r,sp)::tail)).run st = (subRest (d+4) {ty := .int} tail).run t
  simp only [subScan,show ((r,sp)::tail).head! = (r,sp) from rfl,List.tail_cons,StateT.run_bind,pair,ok_bind,sub_value]

theorem sum_next (tail : Operands)
    (rhs : (exprAt (d+5) r (some .int)).run st = .ok ({ty := .int,lit := c,negLit := f},t)) :
    (arithRest .add d ((r,sp)::tail)).run st = (arithRest .add d tail).run t :=
  add_cons tail rhs

theorem diff_next (tail : Operands)
    (rhs : (pairRhsAt (d+4) {ty := .int} r).run st =
      .ok (({ty := .int},{ty := .int,lit := c,negLit := f}),t)) :
    (arithRest .sub d ((r,sp)::tail)).run st = (arithRest .sub d tail).run t := by
  change (subRest (d+4) {ty := .int} ((r,sp)::tail)).run st = (subRest (d+4) {ty := .int} tail).run t
  simp only [subRest,List.forIn_cons,StateT.run_bind,rhs,ok_bind,sub_value,StateT.run_pure,pure_bind]

theorem chain_start (single : leftChain op l = false) (tail : Operands) :
    chain.go op l tail = (l,tail) := by
  cases l with
  | mk k p =>
    cases k <;> rw [chain.go.eq_def] <;> try rfl
    exact ite_eq_right (fun eq => Bool.noConfusion (single.symm.trans eq))

theorem arith_body {want} (arith : op = .add ∨ op = .sub)
    (same : leftChain op l = true) (context : want = none ∨ want = some Check.Ty.int)
    (scan : (arithScan op d (chain.go op l [(r,sp)])).run st = (arithRest op d []).run t) :
    (exprBodyAt (d+7) (.mk (.binary op l r) sp) want).run st = .ok ({ty := .int},t) := by
  have eq : (match l.k with | .binary k _ _ => k == op | _ => false) = true := by
    cases l with | mk k _ => cases k <;> exact same
  rw [exprBodyAt] <;> try solve | rcases context with rfl | rfl <;> simp
  simp only [Expr.k]
  rcases arith with rfl | rfl <;> rw [binaryAt.eq_def] <;> dsimp only
  all_goals
    rw [ite_eq_left]
    case hc => exact eq
  · exact scan
  · rw [typedChainAt.eq_def]
    rcases context with rfl | rfl <;>
      simp only [Option.map_none,Option.getD_none,Option.map_some,Option.getD_some,isSetOrSeq,
        Bool.false_eq_true,↓reduceIte] <;> exact scan

end Pipeline.Surface.Tr.Fragment.Mixed
