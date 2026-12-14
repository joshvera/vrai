import Pipeline.Surface.Tr.Preservation.ReceiverOperand

/-! # Experimental #249, nested arithmetic in receiver comparisons

Expose the ordered source calculation separately from the checker traversal.
The checker can defer a literal or flatten a left chain of like operators.
Neither changes which arithmetic operation fails first.
-/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases.ReceiverSafety.Flat.Recursive
open _root_.Surface

/-- Absolute sites in the existing scalar syntax. -/
inductive Calc where
  | lit (i : Int) (sp : Span)
  | field (p : Nat)
  | op (add : Bool) (sp : Span) (left right : Calc)

def Calc.code : Calc → SExpr
  | .lit i sp => .mk (.int i) sp
  | .field p => Witness.field p
  | .op add sp l r => .mk (.binary (if add then .add else .sub) l.code r.code) sp

def Calc.depth : Calc → Nat
  | .lit .. => 1
  | .field .. => 2
  | .op _ _ l r => max l.depth r.depth + 1

/-- Reverse writes when visited directly and as a flattened left prefix. -/
def Calc.visits : Calc → TypeWrites × TypeWrites
  | .lit _ sp => ([(sp,.number)],[])
  | .field p => ([(⟨p,p+6⟩,.number),(⟨p,p+4⟩,.state)],[])
  | .op add sp l r =>
    let op : _root_.Surface.BinaryOp := if add then .add else .sub
    let ls := l.visits
    let rs := r.visits.1
    if leftChain op l.code then
      ((sp,.number) :: (rs ++ ls.2),rs ++ ls.2)
    else
      ((sp,.number) :: orderedPair l.code r.code ls.1 rs,firstMarks op l.code r.code ls.1 rs)

structure GuardPair where
  left : Calc
  right : Calc
  span : Span

def GuardPair.code (g : GuardPair) : SExpr := .mk (.binary .lt g.left.code g.right.code) g.span
def GuardPair.depth (g : GuardPair) := max g.left.depth g.right.depth + 1
def GuardPair.marks (g : GuardPair) : TypeWrites :=
  (g.span,.flag) :: orderedPair g.left.code g.right.code g.left.visits.1 g.right.visits.1

private theorem Calc.scan (a : Calc) : ∃ i, Ordered.computeAt "n" (some 0) [] a.code = some i := by
  induction a with
  | lit => exact ⟨_,rfl⟩
  | field => exact ⟨_,rfl⟩
  | op add sp l r ih jh =>
    obtain ⟨_,hl⟩ := ih
    obtain ⟨_,hr⟩ := jh
    cases add <;> simp [Calc.code,Ordered.computeAt,hl,hr]

private theorem Calc.canonical (a : Calc) {ps fs xs d}
    (tree : ArithOperand a.code ps fs xs d) :
    ps = a.visits.1 ∧ fs = a.visits.2 ∧ d = a.depth := by
  induction a generalizing ps fs xs d with
  | lit => cases tree; exact ⟨rfl,rfl,rfl⟩
  | field p =>
    generalize eq : (Calc.field p).code = e at tree
    cases tree <;> simp [Calc.code,Witness.field] at eq
    obtain ⟨⟨⟨_,rfl⟩,_⟩,rfl⟩ := eq
    exact ⟨rfl,rfl,rfl⟩
  | op add sp l r il ir =>
    cases tree with
    | pair _ _ single left right | more _ _ single left right =>
      obtain ⟨rfl,rfl,rfl⟩ := il left
      obtain ⟨rfl,_,rfl⟩ := ir right
      simp [Calc.visits,Calc.depth,single]

/-- Recover the exact visits and depth of the existing receiver proof.
The scan at zero recognizes syntax only, even when its label is an error. -/
theorem GuardPair.condition (g : GuardPair) : Receiver.Condition g.code g.marks g.depth := by
  obtain ⟨x,l⟩ := g.left.scan
  obtain ⟨y,r⟩ := g.right.scan
  have scan : Ordered.testAt "n" (some 0) [] g.code = some (Ordered.compareInt x y) := by
    simp [Ordered.testAt,GuardPair.code,l,r]
  obtain ⟨ps,d,plan⟩ := Receiver.condition scan
  have tree := plan.tree
  generalize ([] : LocalWrites) = names at tree
  cases tree with
  | test _ _ left right =>
    obtain ⟨hl,_,dl⟩ := g.left.canonical left
    obtain ⟨hr,_,dr⟩ := g.right.canonical right
    rw [hl,hr,dl,dr] at plan
    exact plan

private def narrow (i : Int) : Except Int Int :=
  if i64 i then .ok i else .error i

/-- Check every literal and binary result. A field read returns its
environment value unchanged, even for a hypothetical out-of-range row. -/
def Calc.eval (n : Int) : Calc → Except Int Int
  | .lit i _ => narrow i
  | .field _ => .ok n
  | .op add _ l r => do
    let x ← l.eval n
    let y ← r.eval n
    narrow (if add then x+y else x-y)

def GuardPair.eval (n : Int) (g : GuardPair) : Except Int Bool := do
  let x ← g.left.eval n
  let y ← g.right.eval n
  return decide (x < y)

private theorem narrow_failed {i j} (h : narrow i = .error j) : i64 j = false := by
  unfold narrow at h
  split at h <;> simp_all

private theorem Calc.failed {n j} {a : Calc} (h : a.eval n = .error j) : i64 j = false := by
  induction a with
  | field => contradiction
  | lit => exact narrow_failed h
  | op add sp l r il ir =>
    rw [eval] at h
    cases hl : l.eval n <;> rw [hl] at h
    · cases h; exact il hl
    · cases hr : r.eval n <;> rw [hr] at h
      · cases h; exact ir hr
      · exact narrow_failed h

theorem GuardPair.failed {n j} {g : GuardPair} (h : g.eval n = .error j) : i64 j = false := by
  unfold eval at h
  cases hl : g.left.eval n <;> rw [hl] at h
  · cases h; exact Calc.failed hl
  · cases hr : g.right.eval n <;> rw [hr] at h
    · cases h; exact Calc.failed hr
    · contradiction

private theorem narrow_value (i : Int) :
    checked i = (narrow i).toOption.map (fun x => Value.scalar (.int x)) := by
  unfold checked narrow
  split <;> rfl

theorem Calc.evaluate (a : Calc) (s : Schema) (n : Int) {d} (room : a.depth ≤ d) (want) :
    value s true d (receiver "n" n) want a.code =
      (a.eval n).toOption.map (fun x => Value.scalar (.int x)) := by
  induction a generalizing d want with
  | lit i sp =>
    cases d with
    | zero => contradiction
    | succ d => exact narrow_value i
  | field p =>
    simp only [depth] at room
    obtain ⟨d,rfl⟩ : ∃ j, d = j+2 := ⟨d-2,by omega⟩
    rfl
  | op add sp l r il ir =>
    simp only [depth] at room
    obtain ⟨d,rfl⟩ : ∃ j, d = j+1 := ⟨d-1,by omega⟩
    simp only [code,value,eval,il (d := d) (by omega),ir (d := d) (by omega)]
    cases hl : l.eval n <;> cases hr : r.eval n <;> cases add <;>
      first | rfl | exact narrow_value _

theorem GuardPair.evaluate (g : GuardPair) (s : Schema) (n : Int) {d} (room : g.depth ≤ d) :
    value s true d (receiver "n" n) (some .bool) g.code =
      (g.eval n).toOption.map (fun x => Value.scalar (.bool x)) := by
  unfold depth at room
  obtain ⟨d,rfl⟩ : ∃ j, d = j+1 := ⟨d-1,by omega⟩
  simp only [code,value,eval,g.left.evaluate s n (d := d) (by omega),
    g.right.evaluate s n (d := d) (by omega)]
  cases g.left.eval n <;> cases g.right.eval n <;> rfl

end Pipeline.Surface.Tr.Fragment.Preservation.Cases.ReceiverSafety.Flat.Recursive
