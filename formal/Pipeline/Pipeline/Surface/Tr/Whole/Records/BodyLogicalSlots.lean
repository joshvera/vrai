import Pipeline.Surface.Tr.Whole.Records.BodyOperandSlots
import Pipeline.Surface.Tr.Whole.Records.BodyExprOperands

/-! F0019, #440. Follow an unresolved scanner path through flattened
Boolean operators to a strictly smaller, individually checked operand. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open _root_.Surface.Check (St)
open BodyHistory
open BodyLimits (ScanCx Problem)

namespace Operand
variable {b z : St} {l r e : Expr} {sp : Span} {op : BinaryOp}
  {d n i j k : Nat} {c : ScanCx} {p : Problem} {leaf : Child}

theorem clear {kind} (form : ValueOperands.Form kind)
    (gap : Frontier p i (.job c n (.value (.mk kind sp)))) : False := by
  cases gap with
  | missing _ _ why => cases why <;> cases form
  | emptyType =>
    rename_i lit _ _ _
    cases lit with
    | values shape => cases shape <;> cases form
    | pairs => cases form
  | path other | compound other | nonValue other => cases other <;> cases form
  | record => cases form

theorem expected (path : ChildPath i (.expected c n e) j leaf) (gap : Frontier p j leaf) :
    ∃ m, ChildPath i (.job c m (.value e)) j leaf := by
  cases path with
  | here => cases gap
  | down edge rest => cases edge; exact ⟨_,rest⟩

theorem edgeOf {kind mid child} (form : ValueOperands.Form kind)
    (edge : ChildEdge i (.job c n (.value (.mk kind sp))) mid child) :
    i = mid+1 ∧ ValueOperands.Edge c (ValueOperands.plan c (valueBudget c n sp) kind) child := by
  cases edge with
  | branch h => cases h <;> cases form
  | compound other | path other => cases other <;> cases form
  | entry =>
    rename_i lit _
    cases lit with
    | values shape => cases shape <;> cases form
    | pairs => cases form
  | member => cases form; contradiction
  | record => cases form
  | operand _ h => exact ⟨rfl,h⟩

theorem twoStep {kind} (form : ValueOperands.Form kind)
    (shape : ∃ flag fuel, ValueOperands.plan c (valueBudget c n sp) kind = .two flag fuel l r)
    (path : ChildPath i (.job c n (.value (.mk kind sp))) j leaf)
    (gap : Frontier p j leaf) :
    ∃ m, i = m+1 ∧ ((∃ f, ChildPath m (.job c f (.value l)) j leaf) ∨
      (∃ f, ChildPath m (.job c f (.value r)) j leaf)) := by
  cases path with
  | here => exact False.elim (clear form gap)
  | down edge rest =>
    obtain ⟨eq,h⟩ := edgeOf form edge
    obtain ⟨flag,_,plan⟩ := shape
    refine ⟨_,eq,?_⟩
    rw [plan] at h
    cases h with
    | left =>
      cases flag
      · exact .inl ⟨_,rest⟩
      · exact .inl (expected rest gap)
    | right => exact .inr (expected rest gap)

theorem binaryStep (other : op ≠ .in_)
    (path : ChildPath i (.job c n (.value (.mk (.binary op l r) sp))) j leaf)
    (gap : Frontier p j leaf) :
    ∃ m, i = m+1 ∧ ((∃ f, ChildPath m (.job c f (.value l)) j leaf) ∨
      (∃ f, ChildPath m (.job c f (.value r)) j leaf)) := by
  exact twoStep (.binary other) (by cases op <;> exact ⟨_,_,rfl⟩) path gap

private theorem wantBool (s : St) : Index.Good (Index.extent s) (some Check.Ty.bool) :=
  Index.Good.some (Index.Nominal.scalar (by trivial))

theorem intervalSpine (tree : BodyExpr.Spine op d k b e z) : Interval b z e := by
  induction tree with
  | leaf _ run => exact interval run (wantBool _)
  | branch _ _ run ih =>
    exact Pair.binary.chain ih (interval run (wantBool _))

/-- A flattened left subtree need not have an exprAt run of its own.
Follow the scanner until the next leaf in the checker's actual visit order. -/
theorem throughSpine {full} (tree : BodyExpr.Spine op d k b e z) (other : op ≠ .in_)
    (reg : Region c b z e full) (top : full = true ∨ k = d+4)
    (path : ChildPath i (.job c n (.value e)) j leaf) (gap : Frontier p j leaf) :
    ∃ m f y, m ≤ i ∧ (k = d+4 → m < i) ∧ ValueRecording c y ∧
      ChildPath m (.job c f (.value y)) j leaf := by
  induction tree generalizing full i n with
  | leaf _ run =>
    have eq : full = true := top.resolve_right (by omega)
    subst full
    exact ⟨_,_,_,Nat.le_refl _,by omega,
      reg.checked run (wantBool _),path⟩
  | branch _ lhs run ih =>
    obtain ⟨left,right⟩ := reg.split .binary (intervalSpine lhs) (interval run (wantBool _))
    obtain ⟨m,rfl,steps⟩ := binaryStep other path gap
    rcases steps with ⟨_,first⟩ | ⟨_,last⟩
    · obtain ⟨_,_,_,le,_,hit,tail⟩ := ih left (.inl rfl) first
      exact ⟨_,_,_,le.step,fun _ => Nat.lt_succ_of_le le,hit,tail⟩
    · exact ⟨m,_,_,Nat.le_succ _,fun _ => Nat.lt_succ_self _,right.checked run (wantBool _),last⟩

end Operand

theorem ValueRecording.logical {c : ScanCx} {l r : Expr} {sp : Span} {op : BinaryOp}
    {i n j leaf p} (ok : ValueRecording c (.mk (.binary op l r) sp)) (logic : BodyExpr.Logical op)
    (path : ChildPath i (.job c n (.value (.mk (.binary op l r) sp))) j leaf)
    (gap : Frontier p j leaf) :
    ∃ m f y, m < i ∧ ValueRecording c y ∧ ChildPath m (.job c f (.value y)) j leaf := by
  obtain ⟨_,_,_,_,_,body,_,reg⟩ := Operand.Region.body ok
  obtain ⟨_,_,_,tree⟩ := BodyExpr.logicRun logic body
  have other : op ≠ .in_ := by rcases logic with rfl | rfl | rfl <;> decide
  obtain ⟨_,_,_,_,lt,child,rest⟩ := Operand.throughSpine tree other reg (.inr rfl) path gap
  exact ⟨_,_,_,lt rfl,child,rest⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
