import Pipeline.Surface.Tr.Whole.Records.BodyNamedDispatch

/-! F0019, #440. A built-in Rational call writes the static scalar type
at the call itself. Its site fails before the scanner can consult the
callee's name. Only an inferred option can need absence of a name. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open _root_.Surface.Check (St V)
open BodyHistory
open BodyLimits (ScanCx site roots)
variable {c : ScanCx} {p : _root_.Surface.Path} {args : List Arg} {s sp loc : Span}
  {b a z : St} {d : Nat} {w : Option Check.Ty} {v : V}

namespace NamedDispatch

/-- No special checker mode is assumed for a nested call. -/
private theorem noRational {u h t m vs}
    (ok : site c s = .ok ())
    (exactType : v.ty = .rational → v.lit = none → BodyLimits.typed c s = some .rational)
    (call : (Check.callExprAt (d+1) (.mk (.path p) sp) args w s).run b = .ok (v,a))
    (unit : Check.unit.run b = .ok (u,h))
    (scalar : (Check.scalarType? "Rational").run h = .ok (t,m))
    (used : ((Check.pathText p == "Rational::new" || Check.pathText p == "Rational::from_int") &&
      (u.uses.lookup "Rational").isNone && t == some .rational) = true)
    (checked : (Check.callArgsAt d args
      (if Check.pathText p == "Rational::new" then [.int,.int] else [.int])
      (Check.pathText p) s).run m = .ok (vs,a)) : False := by
  rw [Check.callExprAt.eq_def] at call
  dsimp only [Expr.k] at call
  rw [StateT.run_bind,unit,okBind,StateT.run_bind,scalar,okBind,ite_eq_left used,
    StateT.run_bind,checked,okBind] at call
  cases call
  have typed := exactType rfl rfl
  exact (SiteLimit.shape (depth := 64) (tag := .staticScalar) typed (.inl .rational)).rejects ok

/-- Keep the actual payload visit. Even a call named Option::Some
must take the inference branch before it can reach this case. -/
structure Inferred (p : _root_.Surface.Path) (sp : Span) (args : List Arg) (s : Span)
    (b z : St) : Prop where
  names : Check.pathText p ∈ ["Some","Option::Some"]
  payload : ∃ d x w y a v, args = [.mk none x] ∧ (∀ t, w ≠ some (.option t)) ∧
    (Check.exprAt d x none).run b = .ok (y,a) ∧
    ValueRun (d+2) b (.mk (.call (.mk (.path p) sp) args) s) w z ∧
    (Check.exprBodyAt (d+2) (.mk (.call (.mk (.path p) sp) args) s) w).run b = .ok (v,a)

/-- Retain the input and output of this exact visit for the name frame. -/
theorem Implicit.inferredWith (ok : site c s = .ok ())
    (run : ValueRun (d+2) b (.mk (.call (.mk (.path p) sp) args) s) w z)
    (exactType : v.ty = .rational → v.lit = none → BodyLimits.typed c s = some .rational)
    (call : (Check.callExprAt (d+1) (.mk (.path p) sp) args w s).run b = .ok (v,a))
    (branch : Implicit p args w s d b a) : Inferred p sp args s b z := by
  cases branch with
  | rational first scalar used checked =>
    exact (noRational ok exactType call first scalar used checked).elim
  | @inferred h m t u id x y scalar used pos single checked =>
    cases single
    cases id with
    | some => contradiction
    | none =>
      cases pos
      have name : Check.pathText p ∈ ["Some","Option::Some"] := by
        simpa using (Bool.and_eq_true _ _ |>.mp used).1
      have off : ∀ t, w ≠ some (.option t) := by
        rintro _ rfl
        simp at used
      have same : b = h := by
        simp only [Check.scalarType?,Check.q,Check.unit,StateT.run_bind,StateT.run_get,
          StateT.run_pure,pure_bind] at scalar
        split at scalar <;> cases scalar <;> rfl
      subst h
      exact ⟨name,d,x,w,y,a,v,rfl,off,checked,run,by
        rw [Check.exprBodyAt.eq_def]; exact call⟩

theorem Implicit.inferredAt (ok : site c s = .ok ())
    (run : ValueRun (d+2) b (.mk (.call (.mk (.path p) sp) args) s) w z)
    (saved : Saved c z s)
    (call : (Check.callExprAt (d+1) (.mk (.path p) sp) args w s).run b = .ok (v,a))
    (branch : Implicit p args w s d b a) : Inferred p sp args s b z := by
  apply branch.inferredWith ok run _ call
  intro rational plain
  have body : (Check.exprBodyAt (d+2) (.mk (.call (.mk (.path p) sp) args) s) w).run b =
      .ok (v,a) := by rw [Check.exprBodyAt.eq_def]; exact call
  exact (run.typedBody body plain saved).trans (congrArg some rational)

theorem Overlap.inferred (hit : Overlap c p sp args s loc) (ok : site c s = .ok ()) :
    ∃ b z, b.cur = c.unit ∧ Pass.During z c.st ∧ Saved c z s ∧ Inferred p sp args s b z := by
  obtain ⟨d,b,w,z,v,a,run,unit,later,saved,call,branch⟩ := hit.checked
  exact ⟨_,_,unit,later,saved,branch.inferredAt ok run saved call⟩

end NamedDispatch
end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
