import Pipeline.Surface.Tr.Whole.Records.BodyReplaySet

/-! F0019, #440. Membership checks the domain first unless it
needs a type. A literal integer set probes the element as Int but
can keep an intrinsic bitvector instead. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.StatementSlot
open _root_.Surface
open _root_.Surface.Check (St V)
open BodyHistory
open BodyLimits (ScanCx)
open Operand

variable {b z : St} {l r : Expr} {s : Span} {d i j n : Nat}
  {w : Option Check.Ty} {v : V} {c : ScanCx} {leaf : Child} {err : BodyLimits.Problem}

/-- The probe and the full element check can use different depths.
Only keep the interval that contributes to the committed pair. -/
inductive MemberOrder (l r : Expr) : St → St → Prop where
  | context {b a z test} (check : (Check.needsContext r).run b = .ok (test,a))
      (rest : MemberOrder l r a z) : MemberOrder l r b z
  | probe {b a z v p d w w'}
      (lhs : (Check.exprInnerAt d l w).run b = .ok (v,a))
      (rhs : (Check.exprAt d r w').run a = .ok (p,z))
      (first : Index.Good (Index.extent b) w) (last : Index.Good (Index.extent a) w') :
      MemberOrder l r b z
  | forward {b a z v p d k w w'}
      (lhs : (Check.exprAt d l w).run b = .ok (v,a))
      (rhs : (Check.exprAt k r w').run a = .ok (p,z))
      (first : Index.Good (Index.extent b) w) (last : Index.Good (Index.extent a) w') :
      MemberOrder l r b z
  | reverse {b a z v p d w}
      (rhs : (Check.exprAt d r none).run b = .ok (v,a))
      (lhs : (Check.exprAt d l w).run a = .ok (p,z))
      (last : Index.Good (Index.extent a) w) : MemberOrder l r b z

theorem MemberOrder.pieces (trace : MemberOrder l r b z) (valid : Index.State (Index.extent b) b) :
    Pieces b z .in_ l r s := by
  induction trace with
  | context check _ ih =>
    obtain ⟨mid,back⟩ := Pieces.context (op := .in_) (s := s) (l := l) (r := r) valid check
    exact back (ih mid)
  | probe lhs rhs first last =>
    obtain ⟨one,two⟩ := Slice.sibling (.binary (op := .in_) (sp := s)) valid
      (intrinsicInterval lhs first) (interval rhs last)
    exact ⟨.inner one lhs first,.full two rhs last⟩
  | forward lhs rhs first last =>
    obtain ⟨one,two⟩ := Slice.sibling (.binary (op := .in_) (sp := s)) valid
      (interval lhs first) (interval rhs last)
    exact ⟨.full one lhs first,.full two rhs last⟩
  | reverse rhs lhs last =>
    obtain ⟨one,two⟩ := Slice.reverse (.binary (op := .in_) (sp := s)) valid
      (interval rhs Index.Good.none) (interval lhs last)
    exact ⟨.full one lhs last,.full two rhs Index.Good.none⟩

theorem MemberOrder.literal (valid : Index.State (Index.extent b) b)
    (literal : Check.literalSet r = true)
    (body : (Check.exprBodyAt (d+1) (.mk (.binary .in_ l r) s) w).run b = .ok (v,z)) :
    MemberOrder l r b z := by
  obtain ⟨n,a,x,first,branch⟩ := Operand.probe literal body
  have int : ∀ u, Index.Good (Index.extent u) Check.Ty.int :=
    fun _ => Index.Nominal.scalar (by trivial)
  rcases branch with ⟨_,_,last⟩ | ⟨_,u,_,_,left,last⟩
  · have ty : Index.Good (Index.extent a) x.ty :=
      ((Index.step n).exprInnerAt _ _ (Index.Good.some (int _))
        (Index.Extent.refl _) valid first).2.2
    have dest : Index.Good (Index.extent a) (some (Check.Ty.set x.ty)) :=
      Index.Good.some (Index.Nominal.set ty)
    exact .probe first last (Index.Good.some (int _)) dest
  · have dest : Index.Good (Index.extent u) (some (Check.Ty.set .int)) :=
      Index.Good.some (Index.Nominal.set (int u))
    exact .forward left last (Index.Good.some (int _)) dest

theorem MemberOrder.checked (valid : Index.State (Index.extent b) b)
    (run : (Check.exprBodyAt (d+1) (.mk (.binary .in_ l r) s) w).run b = .ok (v,z)) :
    MemberOrder l r b z := by
  cases literal : Check.literalSet r with
  | true => exact MemberOrder.literal valid literal run
  | false =>
    rw [Check.exprBodyAt.eq_def] at run
    simp only [_root_.Surface.Expr.k] at run
    cases d with
    | zero => rw [Check.binaryAt] at run; contradiction
    | succ d =>
      rw [Check.binaryAt.eq_def] at run
      simp only [literal,Bool.false_eq_true,↓reduceIte] at run
      obtain ⟨test,a,ctx,rest⟩ := bindRun run
      have mid := (Index.Safe.needsContext _ (Index.Extent.refl _) valid ctx).2.1
      apply MemberOrder.context ctx
      cases test <;> simp only [Bool.false_eq_true,↓reduceIte] at rest
      · obtain ⟨x,u,rhs,last⟩ := bindRun rest
        split at last
        · rename_i t eq
          obtain ⟨_,_,lhs,done⟩ := bindRun last
          cases done
          have good : Index.Good (Index.extent u) x.ty :=
            ((Index.step d).exprAt _ _ Index.Good.none (Index.Extent.refl _) mid rhs).2.2
          rw [eq] at good
          have dest := Index.Good.some (Index.Good.probe (Index.Good.setTy good))
          exact .reverse rhs lhs dest
        · obtain ⟨_,_,_,bad⟩ := bindRun last
          contradiction
      · obtain ⟨x,u,lhs,last⟩ := bindRun rest
        obtain ⟨_,_,rhs,done⟩ := bindRun last
        cases done
        have good : Index.Good (Index.extent u) x.ty :=
          ((Index.step d).exprAt _ _ Index.Good.none (Index.Extent.refl _) mid lhs).2.2
        have dest : Index.Good (Index.extent u) (some (Check.Ty.set x.ty)) :=
          Index.Good.some (Index.Nominal.set good)
        exact .forward lhs rhs Index.Good.none dest

theorem Pieces.literalMember (valid : Index.State (Index.extent b) b)
    (literal : Check.literalSet r = true)
    (body : (Check.exprBodyAt (d+1) (.mk (.binary .in_ l r) s) w).run b = .ok (v,z)) :
    Pieces b z .in_ l r s :=
  (MemberOrder.literal valid literal body).pieces valid

theorem Pieces.membership (valid : Index.State (Index.extent b) b)
    (run : (Check.exprBodyAt (d+1) (.mk (.binary .in_ l r) s) w).run b = .ok (v,z)) :
    Pieces b z .in_ l r s :=
  (MemberOrder.checked valid run).pieces valid

theorem Replayed.membership (twice : Replayed c (.mk (.binary .in_ l r) s)) :
    Replayed c l ∧ Replayed c r := by
  constructor
  · exact twice.child fun valid _ body => (Pieces.membership valid body).1
  exact twice.child fun valid _ body => (Pieces.membership valid body).2

theorem Replayed.range {closed} (twice : Replayed c (.mk (.range l r closed) s)) :
    Replayed c l ∧ Replayed c r := by
  have endpoints : ∀ {b z : St} {d w v},
      Index.State (Index.extent b) b →
      (Check.exprBodyAt (d+1) (.mk (.range l r closed) s) w).run b = .ok (v,z) →
      Piece b z (.mk (.range l r closed) s) l ∧ Piece b z (.mk (.range l r closed) s) r := by
    intro b z d w v valid body
    rw [Check.exprBodyAt.eq_def] at body
    simp only [Expr.k] at body
    obtain ⟨_,_,lo,rest⟩ := bindRun body
    obtain ⟨_,_,hi,done⟩ := bindRun rest
    cases done
    have good : ∀ a : St, Index.Good (Index.extent a) (some Check.Ty.int) :=
      fun _ => Index.Good.some (Index.Nominal.scalar (by trivial))
    obtain ⟨one,two⟩ := Slice.sibling (.range (closed := closed) (sp := s)) valid
      (interval lo (good _)) (interval hi (good _))
    exact ⟨.full one lo (good _),.full two hi (good _)⟩
  exact ⟨twice.child fun valid _ body => (endpoints valid body).1,
    twice.child fun valid _ body => (endpoints valid body).2⟩

theorem Replayed.rangePath {closed} (twice : Replayed c (.mk (.range l r closed) s))
    (path : ChildPath i (.job c n (.value (.mk (.range l r closed) s))) j leaf)
    (gap : Frontier err j leaf) :
    ∃ k f x, k < i ∧ Replayed c x ∧ ChildPath k (.job c f (.value x)) j leaf := by
  obtain ⟨lo,hi⟩ := twice.range
  obtain ⟨_,rfl,steps⟩ := Operand.twoStep .range ⟨_,_,rfl⟩ path gap
  rcases steps with ⟨_,tail⟩ | ⟨_,tail⟩
  · exact ⟨_,_,_,Nat.lt_succ_self _,lo,tail⟩
  exact ⟨_,_,_,Nat.lt_succ_self _,hi,tail⟩

/-- The RHS plan may bypass the domain node entirely. In that case
use its actual checker visits to reach each endpoint or literal entry. -/
theorem memberDescent {P : Expr → Prop} (lhs : P l) (rhs : P r)
    (range : ∀ {x y closed pos}, P (.mk (.range x y closed) pos) → P x ∧ P y)
    (item : ∀ {kind xs x pos}, Elements kind xs → x ∈ xs → P (.mk kind pos) → P x)
    (path : ChildPath i (.job c n (.value (.mk (.binary .in_ l r) s))) j leaf)
    (gap : Frontier err j leaf) :
    ∃ k f x, k < i ∧ P x ∧ ChildPath k (.job c f (.value x)) j leaf := by
  cases path with
  | here =>
    generalize eq : ExprKind.binary .in_ l r = kind at gap
    cases gap with
    | missing _ _ why => cases why <;> contradiction
    | emptyType =>
      rename_i lit _ _ _
      cases lit with
      | values shape => cases shape <;> contradiction
      | pairs => contradiction
    | path other | compound other | nonValue other => cases other <;> contradiction
    | record => contradiction
  | @down _ _ k child _ _ edge rest =>
    obtain ⟨rfl,step⟩ := MemberVisit.edgeOf edge
    have source := MemberVisit.source (P := fun _ => P) (c := c) (x := l) rhs
    clear edge
    generalize MemberVisit.right c l r = plan at step source
    have next : ∀ {x f}, P x → ChildPath k (.expected c f x) j leaf →
        ∃ m fuel y, m < k+1 ∧ P y ∧ ChildPath m (.job c fuel (.value y)) j leaf := by
      intro x f checked tail
      obtain ⟨_,last⟩ := Operand.expected tail gap
      exact ⟨_,_,_,Nat.lt_succ_self _,checked,last⟩
    cases step with
    | left => exact next lhs rest
    | lower => cases source with | range hit => exact next (range hit).1 rest
    | upper => cases source with | range hit => exact next (range hit).2 rest
    | @operand flag _ =>
      cases source with
      | operand hit =>
        cases flag
        · exact ⟨_,_,_,Nat.lt_succ_self _,hit,rest⟩
        · exact next hit rest
    | entry row =>
      cases source with
      | literal hit =>
        obtain ⟨_,_,_,form,mem,tail⟩ := row.position rest gap
        exact ⟨_,_,_,Nat.lt_succ_self _,item form mem hit,tail⟩

theorem Replayed.memberPath (twice : Replayed c (.mk (.binary .in_ l r) s))
    (path : ChildPath i (.job c n (.value (.mk (.binary .in_ l r) s))) j leaf)
    (gap : Frontier err j leaf) :
    ∃ k f x, k < i ∧ Replayed c x ∧ ChildPath k (.job c f (.value x)) j leaf :=
  memberDescent twice.membership.1 twice.membership.2 (fun hit => hit.range)
    (fun form mem hit => hit.child (CheckedPiece.item form mem)) path gap

theorem Replayed.operator {op} (twice : Replayed c (.mk (.binary op l r) s))
    (path : ChildPath i (.job c n (.value (.mk (.binary op l r) s))) j leaf)
    (gap : Frontier err j leaf) :
    ∃ k f x, k < i ∧ Replayed c x ∧ ChildPath k (.job c f (.value x)) j leaf := by
  by_cases member : op = .in_
  · subst op
    exact twice.memberPath path gap
  exact twice.binaryPath member path gap

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.StatementSlot
