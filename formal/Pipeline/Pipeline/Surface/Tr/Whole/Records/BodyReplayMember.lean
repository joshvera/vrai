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

theorem Pieces.literalMember (valid : Index.State (Index.extent b) b)
    (literal : Check.literalSet r = true)
    (body : (Check.exprBodyAt (d+1) (.mk (.binary .in_ l r) s) w).run b = .ok (v,z)) :
    Pieces b z .in_ l r s := by
  obtain ⟨n,a,x,first,branch⟩ := Operand.probe literal body
  have int : ∀ u, Index.Good (Index.extent u) Check.Ty.int :=
    fun _ => Index.Nominal.scalar (by trivial)
  rcases branch with ⟨_,_,last⟩ | ⟨_,u,_,_,left,last⟩
  · have ty : Index.Good (Index.extent a) x.ty :=
      ((Index.step n).exprInnerAt _ _ (Index.Good.some (int _))
        (Index.Extent.refl _) valid first).2.2
    have dest : Index.Good (Index.extent a) (some (Check.Ty.set x.ty)) :=
      Index.Good.some (Index.Nominal.set ty)
    obtain ⟨one,two⟩ := Slice.sibling (.binary (op := .in_) (sp := s)) valid
      (intrinsicInterval first (Index.Good.some (int _))) (interval last dest)
    exact ⟨.inner one first (Index.Good.some (int _)),.full two last dest⟩
  · have dest : Index.Good (Index.extent u) (some (Check.Ty.set .int)) :=
      Index.Good.some (Index.Nominal.set (int u))
    obtain ⟨one,two⟩ := Slice.sibling (.binary (op := .in_) (sp := s)) valid
      (interval left (Index.Good.some (int _))) (interval last dest)
    exact ⟨.full one left (Index.Good.some (int _)),.full two last dest⟩

theorem Pieces.membership (valid : Index.State (Index.extent b) b)
    (run : (Check.exprBodyAt (d+1) (.mk (.binary .in_ l r) s) w).run b = .ok (v,z)) :
    Pieces b z .in_ l r s := by
  cases literal : Check.literalSet r with
  | true => exact literalMember valid literal run
  | false =>
    rw [Check.exprBodyAt.eq_def] at run
    simp only [_root_.Surface.Expr.k] at run
    cases d with
    | zero => rw [Check.binaryAt] at run; contradiction
    | succ d =>
      rw [Check.binaryAt.eq_def] at run
      simp only [literal,Bool.false_eq_true,↓reduceIte] at run
      obtain ⟨test,a,ctx,rest⟩ := bindRun run
      obtain ⟨mid,back⟩ := context (op := .in_) (s := s) (l := l) (r := r) (z := z) valid ctx
      apply back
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
          obtain ⟨one,two⟩ := Slice.reverse (.binary (op := .in_) (sp := s)) mid
            (interval rhs Index.Good.none) (interval lhs dest)
          exact ⟨.full one lhs dest,.full two rhs Index.Good.none⟩
        · obtain ⟨_,_,_,bad⟩ := bindRun last
          contradiction
      · obtain ⟨x,u,lhs,last⟩ := bindRun rest
        obtain ⟨_,_,rhs,done⟩ := bindRun last
        cases done
        have good : Index.Good (Index.extent u) x.ty :=
          ((Index.step d).exprAt _ _ Index.Good.none (Index.Extent.refl _) mid lhs).2.2
        have dest : Index.Good (Index.extent u) (some (Check.Ty.set x.ty)) :=
          Index.Good.some (Index.Nominal.set good)
        obtain ⟨one,two⟩ := Slice.sibling (.binary (op := .in_) (sp := s)) mid
          (interval lhs Index.Good.none) (interval rhs dest)
        exact ⟨.full one lhs Index.Good.none,.full two rhs dest⟩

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
theorem Replayed.memberPath (twice : Replayed c (.mk (.binary .in_ l r) s))
    (path : ChildPath i (.job c n (.value (.mk (.binary .in_ l r) s))) j leaf)
    (gap : Frontier err j leaf) :
    ∃ k f x, k < i ∧ Replayed c x ∧ ChildPath k (.job c f (.value x)) j leaf := by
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
    obtain ⟨lhs,rhs⟩ := twice.membership
    have source := MemberVisit.source (P := Replayed) (x := l) rhs
    clear edge
    generalize MemberVisit.right c l r = plan at step source
    have next : ∀ {x f}, Replayed c x → ChildPath k (.expected c f x) j leaf →
        ∃ m fuel y, m < k+1 ∧ Replayed c y ∧ ChildPath m (.job c fuel (.value y)) j leaf := by
      intro x f checked tail
      obtain ⟨_,last⟩ := Operand.expected tail gap
      exact ⟨_,_,_,Nat.lt_succ_self _,checked,last⟩
    cases step with
    | left => exact next lhs rest
    | lower => cases source with | range hit => exact next hit.range.1 rest
    | upper => cases source with | range hit => exact next hit.range.2 rest
    | @operand flag _ =>
      cases source with
      | operand hit =>
        cases flag
        · exact ⟨_,_,_,Nat.lt_succ_self _,hit,rest⟩
        · exact next hit rest
    | entry row =>
      cases source with
      | literal hit =>
        cases row with
        | @item x _ _ _ mem =>
          have site : x ∈ (_ : List Expr) := (List.mem_zipIdx mem).2.2.symm ▸ List.getElem_mem _
          exact next (hit.child (CheckedPiece.setItem site)) rest

theorem Replayed.operator {op} (twice : Replayed c (.mk (.binary op l r) s))
    (path : ChildPath i (.job c n (.value (.mk (.binary op l r) s))) j leaf)
    (gap : Frontier err j leaf) :
    ∃ k f x, k < i ∧ Replayed c x ∧ ChildPath k (.job c f (.value x)) j leaf := by
  by_cases member : op = .in_
  · subst op
    exact twice.memberPath path gap
  exact twice.binaryPath member path gap

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.StatementSlot
