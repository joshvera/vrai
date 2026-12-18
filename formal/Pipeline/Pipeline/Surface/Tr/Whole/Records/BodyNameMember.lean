import Pipeline.Surface.Tr.Whole.Records.BodyNameSet

/-! F0019, #440. Preserve resolution absence through membership probes,
including the domain shortcuts to literal entries and range endpoints. -/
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

theorem Both.member (trace : MemberOrder l r b z) (valid : Index.State (Index.extent b) b) :
    Both b z .in_ l r s := by
  induction trace with
  | context probe _ ih =>
    have pre := quiet (Pass.Safe.needsContext _) (fun {_ _} => Slots.Safe.needsContext _) probe
    have mid := ih ((Index.Safe.needsContext _ (Index.Extent.refl _) valid probe).2.1)
    exact ⟨mid.1.after pre,mid.2.after pre⟩
  | probe lhs rhs first last =>
    obtain ⟨one,two⟩ := NameSlice.pair (.binary (op := .in_) (sp := s)) valid
      (.inner lhs first) (.full rhs last)
    exact ⟨.inner one lhs first,.full two rhs last⟩
  | forward lhs rhs first last =>
    obtain ⟨one,two⟩ := NameSlice.pair (.binary (op := .in_) (sp := s)) valid
      (.full lhs first) (.full rhs last)
    exact ⟨.full one lhs first,.full two rhs last⟩
  | reverse rhs lhs last =>
    obtain ⟨one,two⟩ := NameSlice.reverse (.binary (op := .in_) (sp := s)) valid
      (.full rhs Index.Good.none) (.full lhs last)
    exact ⟨.full one lhs last,.full two rhs Index.Good.none⟩

theorem ChildVisit.membership :
    ChildVisit (.mk (.binary .in_ l r) s) l ∧ ChildVisit (.mk (.binary .in_ l r) s) r :=
  ⟨fun valid _ body => (Both.member (MemberOrder.checked valid body) valid).1,
   fun valid _ body => (Both.member (MemberOrder.checked valid body) valid).2⟩

theorem Framed.memberPath (seen : Framed c (.mk (.binary .in_ l r) s))
    (path : ChildPath i (.job c n (.value (.mk (.binary .in_ l r) s))) j leaf)
    (gap : Frontier err j leaf) :
    ∃ k f y, k < i ∧ Framed c y ∧ ChildPath k (.job c f (.value y)) j leaf :=
  memberDescent (seen.child ChildVisit.membership.1) (seen.child ChildVisit.membership.2)
    (fun hit => ⟨hit.child ChildVisit.range.1,hit.child ChildVisit.range.2⟩)
    (fun form mem hit => hit.child (ChildVisit.item form mem)) path gap

theorem Framed.checked (seen : Framed c e) : CheckedValue c e := by
  obtain ⟨_,_,_,_,run,_,_,_,_,keep,_⟩ := seen.visit
  exact run.checkedValue (keep (run.choose_spec.elim (fun h => .here h) (fun h => .intrinsic h)))

theorem Framed.collectionPath {lit : CollectionLiteral} (seen : Framed c (.mk lit.kind s))
    (path : ChildPath i (.job c n (.value (.mk lit.kind s))) j leaf)
    (gap : Frontier err j leaf) :
    ∃ k f y, k < i ∧ Framed c y ∧ ChildPath k (.job c f (.value y)) j leaf := by
  cases path with
  | here => exact (seen.checked.noLiteral gap).elim
  | down edge rest =>
    obtain ⟨rfl,entry⟩ := CollectionLiteral.next edge
    obtain ⟨_,_,_,form,hit,tail⟩ := entry.position rest gap
    exact ⟨_,_,_,Nat.lt_succ_self _,seen.child (ChildVisit.item form hit),tail⟩


/-- Reduce a mixed operand and collection path to its next compound
expression, with the same failed leaf and the same checker evidence. -/
theorem Framed.collections {g : Graph} {m : String} {rs : BodyLimits.RequestRoots c.st}
    (seen : Framed c e) (hc : Check.checkModel g m true = .ok c.st)
    (selected : BodyLimits.roots c.st = .ok rs)
    (path : ChildPath i (.job c n (.value e)) j leaf)
    (gap : Frontier err j leaf) (bad : leaf.run j = .error err) :
    ∃ k f y, k ≤ i ∧ Framed c y ∧ ¬ ValueOperands.Form y.k ∧
      (¬ ∃ l r, y.k = .binary .in_ l r) ∧ (¬ ∃ lit : CollectionLiteral, y.k = lit.kind) ∧
      ChildPath k (.job c f (.value y)) j leaf ∧
      ∀ {fn args loc}, y = .mk (.call fn args) loc →
        CompoundLookup c f (.call fn args) loc err → j < k := by
  induction i using Nat.strongRecOn generalizing e n with
  | ind i ih =>
    obtain ⟨k,f,⟨kind,pos⟩,le,hit,other,rest,calls⟩ := seen.operands hc selected path gap bad
    by_cases more : (∃ l r, kind = .binary .in_ l r) ∨ (∃ lit : CollectionLiteral, kind = lit.kind)
    · have step : ∃ p q x, p < k ∧ Framed c x ∧ ChildPath p (.job c q (.value x)) j leaf := by
        rcases more with ⟨_,_,rfl⟩ | ⟨_,rfl⟩
        · exact hit.memberPath rest gap
        exact hit.collectionPath rest gap
      obtain ⟨_,_,_,lt,sub,tail⟩ := step
      have smaller := Nat.lt_of_lt_of_le lt le
      obtain ⟨_,_,_,bound,out⟩ := ih _ smaller sub tail
      exact ⟨_,_,_,Nat.le_trans bound (Nat.le_of_lt smaller),out⟩
    exact ⟨_,_,_,le,hit,other,fun h => more (.inl h),fun h => more (.inr h),rest,calls⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.NamedDispatch
