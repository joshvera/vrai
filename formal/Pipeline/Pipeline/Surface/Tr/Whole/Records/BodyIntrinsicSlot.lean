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

theorem InsideValue.intrinsic (run : (Check.exprInnerAt d e want).run b = .ok (v,z)) :
    InsideValue b z e e z := by
  refine ⟨fun n => costRoot n e,?_⟩
  intro mode n k h active room
  have node : State (save k z) z := atIntrinsic h ⟨rfl,rfl⟩ rfl rfl room run
  exact ⟨node,node,d,want,b,v,active,.inr run⟩

theorem Operand.intrinsicInterval (run : (Check.exprInnerAt d e want).run b = .ok (v,z))
    (expect : Index.Good (Index.extent b) want) : Interval b z e := by
  refine ⟨((Pass.step d).exprInnerAt _ _).progress run,fun h => ?_,fun good h => ?_⟩
  · exact ((Index.step d).exprInnerAt _ _ expect (Index.Extent.refl _) h run).2.1
  · exact ((Slots.step d).exprInnerAt _ _ good h run).1

theorem Operand.Region.intrinsic (reg : Region c b z e true)
    (run : (Check.exprInnerAt d e want).run b = .ok (v,z)) :
    BodyLimits.typed c e.sp = some v.ty ∧
    ∃ i a, d = i+1 ∧ (Check.exprBodyAt i e want).run b = .ok (v,a) ∧ Region c b a e false := by
  cases d with
  | zero => rw [Check.exprInnerAt] at run; contradiction
  | succ d =>
    obtain ⟨a,body⟩ := BodyExpr.innerRun run
    have snap := reg.keep (.intrinsic run) (by simp)
    have post : Pass.During a z := by
      have h := run
      rw [Check.exprInnerAt.eq_def] at h
      dsimp -zeta only at h
      obtain ⟨_,_,hit,rest⟩ := bindRun h
      rw [body] at hit
      cases hit
      exact (Pass.Safe.progress (b := true) (by checker_effect) rest).during
    refine ⟨snap.stable.2.trans (BodyStmt.TypeWrite.inner body run _ snap.active snap.stable.1),
      _,_,rfl,body,reg.registry,reg.ready,reg.valid,reg.home,post.trans reg.tables,?_⟩
    intro x u site proper
    refine reg.keep ⟨site.cost,?_⟩ (by simp)
    intro mode n k h active room
    obtain ⟨held,node⟩ := site.protect h active room
    exact ⟨MatchSlot.wrapInner run body held (fun _ => proper rfl n room),node⟩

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
    ValueRecording c r ∧ (ValueRecording c l ∨
      ∃ i a u x, (Check.exprBodyAt i l (some .int)).run a = .ok (x,u) ∧
        Check.isBv x.ty = true ∧ BodyLimits.typed c l.sp = some x.ty ∧ Region c a u l false) := by
  obtain ⟨_,_,_,_,_,body,_,reg⟩ := Region.body ok
  obtain ⟨n,a,x,first,branch⟩ := Operand.probe literal body
  have int : ∀ s, Index.Good (Index.extent s) Check.Ty.int :=
    fun _ => Index.Nominal.scalar (by trivial)
  rcases branch with ⟨bits,_,last⟩ | ⟨_,u,w,_,left,last⟩
  · have ty : Index.Good (Index.extent a) x.ty :=
      ((Index.step n).exprInnerAt _ _ (Index.Good.some (int _))
        (Index.Extent.refl _) reg.valid first).2.2
    have dest : Index.Good (Index.extent a) (some (Check.Ty.set x.ty)) :=
      Index.Good.some (Index.Nominal.set ty)
    obtain ⟨one,two⟩ := reg.split .binary
      (intrinsicInterval first (Index.Good.some (int _))) (interval last dest)
    obtain ⟨read,_,_,_,hit,sub⟩ := one.intrinsic first
    exact ⟨two.checked last dest,.inr ⟨_,_,_,_,hit,bits,read,sub⟩⟩
  · have dest : Index.Good (Index.extent u) (some (Check.Ty.set .int)) :=
      Index.Good.some (Index.Nominal.set (int u))
    obtain ⟨one,two⟩ := reg.split .binary
      (interval left (Index.Good.some (int _))) (interval last dest)
    exact ⟨two.checked last dest,.inl (one.checked left (Index.Good.some (int _)))⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
