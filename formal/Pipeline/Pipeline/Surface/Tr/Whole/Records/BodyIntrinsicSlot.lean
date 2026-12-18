import Pipeline.Surface.Tr.Whole.Records.BodyValueDescent

/-! F0019, #440. The checker skips expectedV for pairRhs and for
the bitvector operand of membership in a literal set. Preserve that
intrinsic recording without asserting an expected-type visit. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open _root_.Surface.Check (St V)
open BodyHistory BodyHistory.Slots
open BodyLimits (ScanCx)
open Operand

variable {b z : St} {e : Expr} {d : Nat} {v : V} {c : ScanCx}
  {want : Option Check.Ty}

theorem Operand.intrinsicInterval (run : (Check.exprInnerAt d e want).run b = .ok (v,z))
    (expect : Index.Good (Index.extent b) want) : Interval b z e := by
  refine ⟨((Pass.step d).exprInnerAt _ _).progress run,fun h => ?_,fun good h => ?_⟩
  · exact ((Index.step d).exprInnerAt _ _ expect (Index.Extent.refl _) h run).2.1
  · exact ((Slots.step d).exprInnerAt _ _ good h run).1

theorem Operand.Region.intrinsic (reg : Region c b z e true)
    (run : (Check.exprInnerAt d e want).run b = .ok (v,z))
    (good : Index.Good (Index.extent b) want) :
    ValueRecording c e ∧ BodyLimits.typed c e.sp = some v.ty := by
  cases d with
  | zero => rw [Check.exprInnerAt] at run; contradiction
  | succ d =>
    obtain ⟨_,body⟩ := BodyExpr.innerRun run
    have snap := reg.keep (.intrinsic run) (by simp)
    exact ⟨⟨reg.registry,reg.ready,d,b,want,z,⟨v,.inr run⟩,reg.valid,good,reg.home,reg.tables,
      fun site => reg.keep site (by simp)⟩,
      snap.stable.2.trans (BodyStmt.TypeWrite.inner body run _ snap.active snap.stable.1)⟩

theorem Operand.probe {l r sp} (literal : Check.literalSet r = true)
    (run : (Check.exprBodyAt (d+1) (.mk (.binary .in_ l r) sp) want).run b = .ok (v,z)) :
    ∃ n a x, (Check.exprInnerAt n l (some .int)).run b = .ok (x,a) ∧
      ((Check.isBv x.ty = true ∧ ∃ y,
        (Check.exprAt n r (some (.set x.ty))).run a = .ok (y,z)) ∨
       (Check.isBv x.ty = false ∧ ∃ u w y,
        (Check.exprAt (n+1) l (some .int)).run b = .ok (w,u) ∧
        (Check.exprAt n r (some (.set .int))).run u = .ok (y,z))) := by
  rw [Check.exprBodyAt.eq_def] at run
  simp only [_root_.Surface.Expr.k] at run
  cases d with
  | zero => rw [Check.binaryAt] at run; contradiction
  | succ d =>
    rw [Check.binaryAt.eq_def] at run
    simp only [literal,↓reduceIte] at run
    obtain ⟨x,a,first,rest⟩ := bindRun run
    refine ⟨d,a,x,first,?_⟩
    cases bits : Check.isBv x.ty with
    | true =>
      simp only [bits,↓reduceIte,pure_bind] at rest
      obtain ⟨_,_,last,done⟩ := bindRun rest
      cases done
      exact .inl ⟨rfl,_,last⟩
    | false =>
      simp only [bits,Bool.false_eq_true,↓reduceIte] at rest
      obtain ⟨w,u,meet,tail⟩ := bindRun rest
      obtain ⟨_,_,pure,tail⟩ := bindRun tail
      cases pure
      obtain ⟨_,_,last,done⟩ := bindRun tail
      cases done
      refine .inr ⟨rfl,u,w,_,?_,last⟩
      rw [Check.exprAt,StateT.run_bind]
      change (Check.exprInnerAt d l (some .int)).run b = _ at first
      rw [first,okBind]
      exact meet

/-- Both children are retained. Only the bitvector case ends at the
probe. Its element type becomes the literal set's expected type. -/
theorem ValueRecording.literalMember {l r sp} (ok : ValueRecording c (.mk (.binary .in_ l r) sp))
    (literal : Check.literalSet r = true) :
    ValueRecording c l ∧ ValueRecording c r := by
  obtain ⟨_,_,_,_,_,body,_,reg⟩ := Region.body ok
  obtain ⟨n,a,x,first,branch⟩ := Operand.probe literal body
  have int : ∀ s, Index.Good (Index.extent s) Check.Ty.int :=
    fun _ => Index.Nominal.scalar (by trivial)
  rcases branch with ⟨_,_,last⟩ | ⟨_,u,w,_,left,last⟩
  · have ty : Index.Good (Index.extent a) x.ty :=
      ((Index.step n).exprInnerAt _ _ (Index.Good.some (int _))
        (Index.Extent.refl _) reg.valid first).2.2
    have dest : Index.Good (Index.extent a) (some (Check.Ty.set x.ty)) :=
      Index.Good.some (Index.Nominal.set ty)
    obtain ⟨one,two⟩ := reg.split .binary
      (intrinsicInterval first (Index.Good.some (int _))) (interval last dest)
    exact ⟨(one.intrinsic first (Index.Good.some (int _))).1,two.checked last dest⟩
  · have dest : Index.Good (Index.extent u) (some (Check.Ty.set .int)) :=
      Index.Good.some (Index.Nominal.set (int u))
    obtain ⟨one,two⟩ := reg.split .binary
      (interval left (Index.Good.some (int _))) (interval last dest)
    exact ⟨one.checked left (Index.Good.some (int _)),two.checked last dest⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
