import Pipeline.Surface.Tr.Whole.Records.BodyBinarySlots

/-! F0019, #440. Membership can check the element or the domain
first. In each order, retain the state after needsContext. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open BodyHistory
open BodyLimits (ScanCx)
open Operand

theorem ValueRecording.membership {c : ScanCx} {l r : Expr} {sp : Span}
    (ok : ValueRecording c (.mk (.binary .in_ l r) sp)) :
    ValueRecording c l ∧ ValueRecording c r := by
  cases literal : Check.literalSet r with
  | true => exact ok.literalMember literal
  | false =>
    obtain ⟨d,_,_,_,_,run,_,reg⟩ := Region.body ok
    rw [Check.exprBodyAt.eq_def] at run
    simp only [_root_.Surface.Expr.k] at run
    cases d with
    | zero => rw [Check.binaryAt] at run; contradiction
    | succ d =>
      rw [Check.binaryAt.eq_def] at run
      simp only [literal,Bool.false_eq_true,↓reduceIte] at run
      obtain ⟨test,a,ctx,rest⟩ := bindRun run
      have mid := reg.afterContext ctx
      cases test <;> simp only [Bool.false_eq_true,↓reduceIte] at rest
      · obtain ⟨x,u,rhs,last⟩ := bindRun rest
        split at last
        · rename_i t eq
          obtain ⟨_,_,lhs,done⟩ := bindRun last
          cases done
          have good : Index.Good (Index.extent u) x.ty :=
            ((Index.step d).exprAt _ _ Index.Good.none (Index.Extent.refl _) mid.valid rhs).2.2
          rw [eq] at good
          have dest := Index.Good.some (Index.Good.probe (Index.Good.setTy good))
          obtain ⟨one,two⟩ := mid.reverse .binary (interval rhs Index.Good.none) (interval lhs dest)
          exact ⟨one.checked lhs dest,two.checked rhs Index.Good.none⟩
        · obtain ⟨_,_,_,bad⟩ := bindRun last
          contradiction
      · obtain ⟨x,u,lhs,last⟩ := bindRun rest
        obtain ⟨_,_,rhs,done⟩ := bindRun last
        cases done
        have good : Index.Good (Index.extent u) x.ty :=
          ((Index.step d).exprAt _ _ Index.Good.none (Index.Extent.refl _) mid.valid lhs).2.2
        have dest : Index.Good (Index.extent u) (some (Check.Ty.set x.ty)) :=
          Index.Good.some (Index.Nominal.set good)
        obtain ⟨one,two⟩ := mid.split .binary (interval lhs Index.Good.none) (interval rhs dest)
        exact ⟨one.checked lhs Index.Good.none,two.checked rhs dest⟩

namespace MemberVisit
variable {c : ScanCx} {n i k : Nat} {x y : Expr} {s : Span} {child : Child}

/-- Relate the scanner's optimized RHS plans back to the expression
the checker visited, including the set node that scanning can bypass. -/
inductive Source (P : ScanCx → Expr → Prop) (c : ScanCx) : Right → Prop where
  | range {lo hi closed pos} (ok : P c (.mk (.range lo hi closed) pos)) :
      Source P c (.range lo hi)
  | operand {flag e} (ok : P c e) : Source P c (.operand flag e)
  | literal {pos head tail} (ok : P c (.mk (.set (head :: tail)) pos)) :
      Source P c (.literal pos head tail)

theorem source {P : ScanCx → Expr → Prop} (ok : P c y) : Source P c (right c x y) := by
  obtain ⟨kind,pos⟩ := y
  unfold right
  simp only [_root_.Surface.Expr.k]
  split
  · exact .range ok
  split
  · split
    · exact .literal ok
    · exact .operand ok
  · exact .operand ok

theorem edgeOf (edge : ChildEdge i (.job c n (.value (.mk (.binary .in_ x y) s))) k child) :
    i = k+1 ∧ Edge c (valueBudget c n s - 1) x (right c x y) child := by
  generalize eq : ExprKind.binary .in_ x y = node at edge
  cases edge with
  | branch h => cases h <;> contradiction
  | compound other | path other => cases other <;> contradiction
  | entry =>
    rename_i lit _
    cases lit with
    | values shape => cases shape <;> contradiction
    | pairs => contradiction
  | member h => cases eq; exact ⟨rfl,h⟩
  | operand form => cases eq; cases form; contradiction
  | record => contradiction

end MemberVisit

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
