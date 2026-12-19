import Pipeline.Surface.Tr.Whole.Records.BodyReplayBinary

/-! F0019, #440. Match scanner descent to a common operand on both
checker passes. Implication always checks its left child, even when
it is another implication. Flattened chains check only their leaves. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.StatementSlot
open _root_.Surface
open _root_.Surface.Check (St V)
open BodyHistory
open BodyLimits (ScanCx)
open Operand

variable {op : BinaryOp} {flat : Prop} {l r x y e : Expr} {s : Span} {b a z : St}
  {d i n j k : Nat} {v : V} {c : ScanCx} {leaf : Child} {err : BodyLimits.Problem}

inductive Position (flat : Prop) (op : BinaryOp) : Expr → Expr → Expr → Prop where
  | first {l r : Expr} (atomic : flat → ∀ x y s, l ≠ .mk (.binary op x y) s) : Position flat op l r l
  | last {l r : Expr} : Position flat op l r r
  | prior {l r x y : Expr} {s : Span} (same : flat) (inside : Position flat op l r y) :
      Position flat op (.mk (.binary op l r) s) x y

/-- A folded prefix may keep its checker depth, but the selected
operand is always a strict subexpression of the binary source. -/
theorem Position.smaller (pos : Position flat op l r x) :
    sizeOf x < sizeOf (Expr.mk (.binary op l r) s) := by
  induction pos generalizing s with
  | first | last => simp only [Expr.mk.sizeOf_spec, ExprKind.binary.sizeOf_spec]; omega
  | @prior l r x y t _ _ ih =>
    exact Nat.lt_trans (ih (s := t)) (by simp only [Expr.mk.sizeOf_spec, ExprKind.binary.sizeOf_spec]; omega)

theorem Position.descend (flat : Prop) (other : op ≠ .in_)
    (path : ChildPath i (.job c n (.value (.mk (.binary op l r) s))) j leaf)
    (gap : Frontier err j leaf) :
    ∃ k f y, k < i ∧ Position flat op l r y ∧ ChildPath k (.job c f (.value y)) j leaf := by
  induction i using Nat.strongRecOn generalizing n l r s with
  | ind i ih =>
    obtain ⟨mid,rfl,steps⟩ := binaryStep other path gap
    rcases steps with ⟨_,left⟩ | ⟨_,right⟩
    · by_cases more : flat ∧ ∃ x y t, l = .mk (.binary op x y) t
      · obtain ⟨same,x,y,t,rfl⟩ := more
        obtain ⟨_,_,_,lt,inside,tail⟩ := ih mid (Nat.lt_succ_self _) left
        exact ⟨_,_,_,Nat.lt_succ_of_lt lt,.prior same inside,tail⟩
      exact ⟨_,_,_,Nat.lt_succ_self _,.first (fun h x y t eq => more ⟨h,x,y,t,eq⟩),left⟩
    exact ⟨_,_,_,Nat.lt_succ_self _,.last,right⟩

/-- Keep the first operand and implication guard of induct-stmt's
Binary.Chain attached to the visits. A flattened prefix and a full
expression have different checker depths even at the same syntax. -/
inductive Spine (flat : Prop) (op : BinaryOp) (d : Nat) : Nat → St → Expr → St → Prop where
  | atom {x : Expr} {b a : St} {w : Option Check.Ty} {v : V}
      (stop : flat → ∀ l r s, x ≠ .mk (.binary op l r) s)
      (run : (Check.exprAt d x w).run b = .ok (v,a)) (good : Index.Good (Index.extent b) w) :
      Spine flat op d d b x a
  | step {i : Nat} {l r : Expr} {s : Span} {b a z : St} {w : Option Check.Ty} {v : V}
      (join : i ≠ d → flat) (prev : Spine flat op d i b l a)
      (run : (Check.exprAt d r w).run a = .ok (v,z)) (good : Index.Good (Index.extent a) w) :
      Spine flat op d (d+4) b (.mk (.binary op l r) s) z

theorem Spine.visits (tree : Spine flat op d k b e z) : Visits op d k b e z := by
  induction tree with
  | atom _ run good => exact .leaf run good
  | step _ _ run good ih => exact .branch ih run good

theorem Spine.logical (tree : BodyExpr.Spine op d k b e z) :
    Spine (op ≠ .implies) op d k b e z := by
  induction tree with
  | leaf atomic run => exact .atom (fun ne => atomic.resolve_left ne) run (wantBool _)
  | branch regular _ run ih => exact .step (fun ne h => ne (regular h)) ih run (wantBool _)

theorem Spine.arithmetic {t} (tree : BodyExpr.ArithSpine op d t k b e v z) :
    Spine True op d k b e z := by
  induction tree with
  | leaf atomic run _ =>
    refine .atom ?_ run Index.Good.none
    intro _ l r s eq
    apply atomic
    rw [eq]
    cases op <;> rfl
  | branch _ run ty _ ih => exact .step (fun _ => trivial) ih run (wantScalar _ ty)

theorem Spine.top (tree : Spine flat op d k b e z) (nested : k ≠ d) :
    ∃ l r s, e = .mk (.binary op l r) s := by
  cases tree with
  | atom => contradiction
  | step => exact ⟨_,_,_,rfl⟩

theorem Spine.pieces (tree : Spine flat op d k b e z)
    (valid : Index.State (Index.extent b) b) (branch : k ≠ d)
    (eq : e = .mk (.binary op l r) s) (pos : Position flat op l r x) : Piece b z e x := by
  induction tree generalizing l r s with
  | atom => contradiction
  | @step k left right sp b a z w v join prevTree run good ih =>
    cases eq
    have first := intervalSpine prevTree.visits
    obtain ⟨lo,hi⟩ := Slice.sibling (.binary (op := op) (sp := sp)) valid first (interval run good)
    cases pos with
    | last => exact .full hi run good
    | first atomic =>
      have single : k = d := by
        apply Classical.byContradiction
        intro ne
        obtain ⟨_,_,_,hit⟩ := prevTree.top ne
        exact atomic (join ne) _ _ _ hit
      subst k
      cases prevTree with
      | atom _ check want => exact .full lo check want
    | prior same inside =>
      have nested : k ≠ d := by
        cases prevTree with
        | atom stop => exact False.elim (stop same _ _ _ rfl)
        | step => omega
      exact (ih valid nested rfl inside).under lo

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.StatementSlot
