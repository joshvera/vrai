import Pipeline.Surface.Tr.Whole.Records.BodyNameBinary

/-! F0019, #440. Follow scanner paths through operand trees, keeping
the name and type intervals of the very same checker visits. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.NamedDispatch
open _root_.Surface
open _root_.Surface.Check (St V)
open BodyHistory BodyHistory.Slots
open BodyLimits (ScanCx)
open StatementSlot
open Operand (Single Pair)
local notation "walk" => BodyLimits.Occurrence.visit

variable {b a u z h t : St} {e x y l r : Expr} {sp s : Span} {kind : ExprKind}
  {w : Option Check.Ty} {v : V} {d : Nat} {c : ScanCx}

variable {i n j : Nat} {leaf : Child} {err : BodyLimits.Problem}

private theorem one (form : Single kind x)
    (path : ChildPath i (.job c n (.value (.mk kind sp))) j leaf) (gap : Frontier err j leaf) :
    ∃ k f y, k < i ∧ ChildVisit (.mk kind sp) y ∧ ChildPath k (.job c f (.value y)) j leaf := by
  obtain ⟨scan,_,_,rfl,tail⟩ := form.child path gap
  exact ⟨_,_,_,Nat.lt_succ_self _,ChildVisit.single form scan,tail⟩

private theorem binary {op : BinaryOp} (other : op ≠ .in_)
    (path : ChildPath i (.job c n (.value (.mk (.binary op l r) sp))) j leaf)
    (gap : Frontier err j leaf) :
    ∃ k f y, k < i ∧ ChildVisit (.mk (.binary op l r) sp) y ∧
      ChildPath k (.job c f (.value y)) j leaf := by
  cases ValueRecording.Paired.binary (l := l) (r := r) other with
  | logic logic =>
    obtain ⟨_,_,_,lt,pos,tail⟩ := Position.descend (op ≠ .implies) other path gap
    exact ⟨_,_,_,lt,ChildVisit.logical logic pos,tail⟩
  | arithmetic kind same =>
    obtain ⟨_,_,_,lt,pos,tail⟩ := Position.descend True other path gap
    exact ⟨_,_,_,lt,ChildVisit.arithmetic kind same pos,tail⟩
  | chain kind =>
    obtain ⟨_,_,_,lt,pos,tail⟩ := Position.descend True other path gap
    exact ⟨_,_,_,lt,ChildVisit.typed kind pos,tail⟩
  | direct ordinary =>
    obtain ⟨_,rfl,steps⟩ := Operand.binaryStep other path gap
    rcases steps with ⟨_,tail⟩ | ⟨_,tail⟩
    · exact ⟨_,_,_,Nat.lt_succ_self _,(ChildVisit.direct ordinary).1,tail⟩
    exact ⟨_,_,_,Nat.lt_succ_self _,(ChildVisit.direct ordinary).2,tail⟩

theorem ChildVisit.operand (form : ValueOperands.Form kind)
    (path : ChildPath i (.job c n (.value (.mk kind sp))) j leaf) (gap : Frontier err j leaf) :
    ∃ k f y, k < i ∧ ChildVisit (.mk kind sp) y ∧ ChildPath k (.job c f (.value y)) j leaf := by
  cases form with
  | digits =>
    cases path with
    | here => exact (Operand.clear .digits gap).elim
    | down edge _ =>
      obtain ⟨_,h⟩ := Operand.edgeOf .digits edge
      cases h
  | projection => exact one .component path gap
  | unary => exact one .unary path gap
  | index =>
    obtain ⟨_,rfl,steps⟩ := Operand.twoStep .index ⟨_,_,rfl⟩ path gap
    rcases steps with ⟨_,tail⟩ | ⟨_,tail⟩
    · exact ⟨_,_,_,Nat.lt_succ_self _,ChildVisit.index.1,tail⟩
    exact ⟨_,_,_,Nat.lt_succ_self _,ChildVisit.index.2,tail⟩
  | range =>
    obtain ⟨_,rfl,steps⟩ := Operand.twoStep .range ⟨_,_,rfl⟩ path gap
    rcases steps with ⟨_,tail⟩ | ⟨_,tail⟩
    · exact ⟨_,_,_,Nat.lt_succ_self _,ChildVisit.range.1,tail⟩
    exact ⟨_,_,_,Nat.lt_succ_self _,ChildVisit.range.2,tail⟩
  | binary other => exact binary other path gap


open BodyLimits (roots RequestRoots)
variable {g : Graph} {m : String} {rs : RequestRoots c.st}

/-- An operand path descends to a framed non-operand. If that expression
is a call with a missing requirement, the failure must be strictly deeper. -/
theorem Framed.operands (seen : Framed c e)
    (hc : Check.checkModel g m true = .ok c.st) (selected : roots c.st = .ok rs)
    (path : ChildPath i (.job c n (.value e)) j leaf)
    (gap : Frontier err j leaf) (bad : leaf.run j = .error err) :
    ∃ k f y, k ≤ i ∧ Framed c y ∧ ¬ ValueOperands.Form y.k ∧
      ChildPath k (.job c f (.value y)) j leaf ∧
      ∀ {fn args loc}, y = .mk (.call fn args) loc →
        CompoundLookup c f (.call fn args) loc err → j < k := by
  induction i using Nat.strongRecOn generalizing e n with
  | ind i ih =>
    obtain ⟨kind,sp⟩ := e
    by_cases form : ValueOperands.Form kind
    · obtain ⟨_,_,_,lt,hit,rest⟩ := ChildVisit.operand form path gap
      obtain ⟨_,_,_,le,out⟩ := ih _ lt (seen.child hit) rest
      exact ⟨_,_,_,Nat.le_trans le (Nat.le_of_lt lt),out⟩
    refine ⟨i,n,_,Nat.le_refl _,seen,form,path,?_⟩
    rintro fn args loc eq lookup
    cases path with
    | down edge tail =>
      have lt : ∀ {i j : Nat} {x : Expr} {y : Child}, ChildEdge i (.job c n (.value x)) j y → j < i := by
        intro _ _ _ _ step
        cases step <;> simp
      exact Nat.lt_of_le_of_lt tail.depthLE (lt edge)
    | here =>
      cases eq
      cases ValueRecording.namedOrPredicate lookup.root lookup.notPredicate with
      | specialized => exact (lookup.noSpecialized hc selected).elim
      | ordinary => exact (seen.noCall hc selected lookup gap bad).elim

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.NamedDispatch
