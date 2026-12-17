import Pipeline.Surface.Tr.Whole.Records.BodyStmtProbe
import Pipeline.Surface.Tr.Whole.Records.BodyStmtLogStep

/-! F0019, #440. Locate the dispatch write and the earlier signature
read in a value RHS, including generic instantiation. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Calls
open _root_.Surface
open _root_.Surface.Check (St V)
open BodyHistory Pass

variable {s t : St} {d : Nat} {e : Expr} {w : Option Check.Ty} {v : V}

theorem valueBody (run : (Check.exprAt d e w).run s = .ok (v,t)) :
    ∃ n raw a, d = n+2 ∧ (Check.exprBodyAt n e w).run s = .ok (raw,a) ∧
      Effect true a t ∧ Log.Progress true a t := by
  cases d with
  | zero => rw [Check.exprAt] at run; contradiction
  | succ d =>
    rw [Check.exprAt] at run
    obtain ⟨_,_,inner,expected⟩ := bindRun run
    cases d with
    | zero => rw [Check.exprInnerAt] at inner; contradiction
    | succ n =>
      rw [Check.exprInnerAt] at inner
      obtain ⟨_,_,body,rest⟩ := bindRun inner
      refine ⟨n,_,_,rfl,body,?_,?_⟩
      · refine Effect.trans (Safe.run ?_ rest) ((Safe.expectedV _ _ _).run expected)
        checker_effect
      · refine Log.Progress.trans (Log.Safe.run ?_ rest) ((Log.Safe.expectedV _ _ _).run expected)
        check_log

/-- A constructor has no function target. A function target comes
with the state of its actual signature read, before the arguments. -/
def ValueWrite (s t : St) (sp : Span) : Prop :=
  ∃ m r, (Check.noteRes sp r).run m = .ok ((),t) ∧
    ∀ k, r = .fn k → ∃ a ps ty, Effect true s a ∧ Effect true a t ∧
      a.callables.get? k = some (.fn ps ty)

variable {p : Path} {ts : List TypeExpr} {y : Ident} {args : List Arg} {sp site : Span}

set_option maxHeartbeats 1500000 in
theorem genericWrite
    (run : (Check.callExprAt d (.mk (.genericPath p ts (some y)) sp) args w site).run s = .ok (v,t)) :
    ValueWrite s t p.span := by
  cases d with
  | zero => rw [Check.callExprAt.eq_def] at run; contradiction
  | succ d =>
    rw [Check.callExprAt.eq_def] at run
    dsimp -zeta only [Expr.k,Expr.sp] at run
    obtain ⟨key,_,lookup,run⟩ := bindRun run
    obtain ⟨_,_,read,run⟩ := bindRun run
    cases read
    split at run
    · obtain ⟨_,_,_,run⟩ := bindRun run
      obtain ⟨_,_,_,run⟩ := bindRun run
      split at run <;> try contradiction
      split at run <;> try contradiction
      obtain ⟨_,_,_,run⟩ := bindRun run
      obtain ⟨_,_,note,ret⟩ := bindRun run
      cases ret
      exact ⟨_,_,note,by intro k eq; contradiction⟩
    obtain ⟨_,_,read,run⟩ := bindRun run
    cases read
    split at run <;> try contradiction
    obtain ⟨_,_,inst,run⟩ := bindRun run
    split at run <;> try contradiction
    obtain ⟨_,_,ensure,run⟩ := bindRun run
    obtain ⟨_,_,row,run⟩ := bindRun run
    obtain ⟨_,_,read,run⟩ := bindRun run
    cases read
    split at run <;> try contradiction
    rename_i item
    obtain ⟨_,_,actuals,run⟩ := bindRun run
    obtain ⟨_,_,ref,run⟩ := bindRun run
    obtain ⟨_,_,note,ret⟩ := bindRun run
    cases ret
    refine ⟨_,_,note,?_⟩
    rintro k eq
    cases eq
    exact ⟨_,_,_,((Safe.qualify _).run lookup).trans
      ((((step d).instGenericAt _ _ _).run inst).trans
        ((((step d).ensureMonoAt _).run ensure).trans ((Safe.defOf _).run row))),
      (((step d).callArgsAt _ _ _ _).run actuals).trans
        (((Safe.addRef _).run ref).trans ((Safe.noteRes _ _).run note)),item⟩

/-- In ordinary mode a direct call can succeed without writing only on these intrinsic
branches. The expected option controls which Some branch is taken. -/
def BuiltinPath (p : Path) (w : Option Check.Ty) : Prop :=
  let name := Check.pathText p
  name = "maps" ∨ name = "enabled" ∨ name = "steps_to" ∨
  ((name == "Some" || name == "Option::Some") &&
    !(match w with | some (.option _) => true | _ => false)) = true

theorem ordinaryScalar {o u} (mode : s.staticOnly = false)
    (run : (Check.scalarType? "Rational").run s = .ok (o,u)) : o = none := by
  simp only [Check.scalarType?,StateT.run_bind,StateT.run_get,Check.q,Check.unit,
    pure_bind,StateT.run_pure,mode,Bool.not_false,Bool.true_or,↓reduceIte] at run
  cases run; rfl

set_option maxHeartbeats 1500000 in
theorem directWrite (mode : s.staticOnly = false) (regular : ¬ BuiltinPath p w)
    (run : (Check.callExprAt d (.mk (.path p) sp) args w site).run s = .ok (v,t)) :
    ValueWrite s t p.span := by
  cases d with
  | zero => rw [Check.callExprAt.eq_def] at run; contradiction
  | succ d =>
    rw [Check.callExprAt.eq_def] at run
    dsimp -zeta only [Expr.k,Expr.sp] at run
    obtain ⟨_,_,unit,run⟩ := bindRun run
    obtain ⟨_,_,scalar,run⟩ := bindRun run
    split at run
    · rename_i rational
      rw [ordinaryScalar ((Safe.unit.run (b := true) unit).staticOnly.trans mode) scalar] at rational
      cases (Bool.and_eq_true_iff.mp rational).2
    dsimp only at run
    split at run <;> try contradiction
    · exact (regular (.inl (by assumption))).elim
    · exact (regular (.inr (.inl (by assumption)))).elim
    · exact (regular (.inr (.inr (.inl (by assumption))))).elim
    unfold BuiltinPath at regular
    have noSome := (not_or.mp (not_or.mp (not_or.mp regular).2).2).2
    have skip {q : Prop} [Decidable q] {l r : Check.M V} {b}
        (h : (if q then l else r).run b = .ok (v,t)) (no : ¬ q) :
        r.run b = .ok (v,t) := by rw [ite_eq_right no] at h; exact h
    replace run := skip run noSome
    obtain ⟨_,_,qual,run⟩ := bindRun run
    obtain ⟨_,_,read,run⟩ := bindRun run
    cases read
    have pre : Effect true s _ := ((Safe.unit).run unit).trans
      (((Safe.scalarType? _).run scalar).trans ((Safe.qualify _).run qual))
    split at run
    case' isTrue =>
      obtain ⟨_,_,ctor,run⟩ := bindRun run
      split at run
      · obtain ⟨_,_,_,run⟩ := bindRun run
        obtain ⟨_,_,_,run⟩ := bindRun run
        obtain ⟨_,_,note,ret⟩ := bindRun run
        cases ret
        exact ⟨_,_,note,by intro k eq; contradiction⟩
      replace pre := pre.trans (((step d).resolveCtorAt _ _).run ctor)
    all_goals
      obtain ⟨_,_,read,run⟩ := bindRun run
      cases read
      split at run <;> try contradiction
      rename_i item
      obtain ⟨_,_,actuals,run⟩ := bindRun run
      obtain ⟨_,_,ref,run⟩ := bindRun run
      obtain ⟨_,_,note,run⟩ := bindRun run
      obtain ⟨_,_,read,ret⟩ := bindRun run
      cases read; cases ret
      refine ⟨_,_,note,?_⟩
      rintro k eq
      cases eq
      exact ⟨_,_,_,pre,(((step d).callArgsAt _ _ _ _).run actuals).trans
          (((Safe.addRef _).run ref).trans ((Safe.noteRes _ _).run note)),item⟩


variable {recv : Expr}

private theorem selfWrite {r key} {a : St} (pre : Effect true s a)
    (run : (Check.selfCallAt d r y key args site).run a = .ok (some v,t)) :
    ValueWrite s t y.span := by
  cases d with
  | zero => rw [Check.selfCallAt.eq_def] at run; contradiction
  | succ d =>
    rw [Check.selfCallAt.eq_def] at run
    obtain ⟨_,_,read,run⟩ := bindRun run
    cases read
    split at run <;> try solve | cases run
    rename_i item
    split at run <;> try solve | cases run
    obtain ⟨_,_,actuals,run⟩ := bindRun run
    obtain ⟨_,_,ref,run⟩ := bindRun run
    obtain ⟨_,_,note,ret⟩ := bindRun run
    cases ret
    refine ⟨_,_,note,?_⟩
    rintro k eq
    cases eq
    exact ⟨_,_,_,pre,(((step d).callArgsAt _ _ _ _).run actuals).trans
      (((Safe.addRef _).run ref).trans ((Safe.noteRes _ _).run note)),item⟩

def NoOwner (d : Nat) (s : St) (recv : Expr) : Prop :=
  ∃ r a b, (Check.exprAt d recv none).run s = .ok (r,a) ∧
    (Check.defKey?At d r.ty).run a = .ok (none,b)

set_option maxHeartbeats 1800000 in
theorem methodWrite (named : ¬ NoOwner (d-1) s recv)
    (run : (Check.methodExprAt d recv y args site).run s = .ok (v,t)) :
    ValueWrite s t y.span := by
  cases d with
  | zero => rw [Check.methodExprAt.eq_def] at run; contradiction
  | succ d =>
    rw [Check.methodExprAt.eq_def] at run
    obtain ⟨r,_,receiver,run⟩ := bindRun run
    obtain ⟨dn,_,owner,run⟩ := bindRun run
    have pre : Effect true s _ := (((step d).exprAt _ _).run receiver).trans
      (((step d).defKey?At _).run owner)
    cases dn with
    | none => exact (named ⟨_,_,_,receiver,owner⟩).elim
    | some dn =>
      dsimp only at run
      split at run
      case' h_1 =>
        obtain ⟨_,_,ensure,run⟩ := bindRun run
        replace pre := pre.trans (((step d).ensureMonoAt _).run ensure)
      all_goals
        obtain ⟨_,_,key,run⟩ := bindRun run
        replace pre := pre.trans ((Safe.methodKey _ _ _).run key)
        obtain ⟨_,_,read,run⟩ := bindRun run
        cases read
        split at run <;> try contradiction
        · rename_i item
          have either {q : Prop} [Decidable q] {l r : Check.M V} {b}
              (h : (if q then l else r).run b = .ok (v,t)) :
              l.run b = .ok (v,t) ∨ r.run b = .ok (v,t) := by split at h <;> simp [h]
          rcases either run with run | run
          · obtain ⟨_,_,actuals,run⟩ := bindRun run
            obtain ⟨_,_,ref,run⟩ := bindRun run
            obtain ⟨_,_,note,run⟩ := bindRun run
            obtain ⟨_,_,read,ret⟩ := bindRun run
            cases read; cases ret
            refine ⟨_,_,note,?_⟩
            rintro k eq
            cases eq
            exact ⟨_,_,_,pre,(((step d).callArgsAt _ _ _ _).run actuals).trans
              (((Safe.addRef _).run ref).trans ((Safe.noteRes _ _).run note)),item⟩
          · obtain ⟨_,_,_,bad⟩ := bindRun run; contradiction
        · obtain ⟨k,_,pureKey,run⟩ := bindRun run
          cases k with
          | none => obtain ⟨_,_,_,bad⟩ := bindRun run; contradiction
          | some k =>
            obtain ⟨value,_,invoke,run⟩ := bindRun run
            cases value with
            | none => obtain ⟨_,_,_,bad⟩ := bindRun run; contradiction
            | some value =>
              cases run
              exact selfWrite (pre.trans (((step d).pureMethodAt _ _).run pureKey)) invoke

/-- Branches on which there need not be a write at the callee span.
For a method, identify the receiver check at the actual sub-budget. -/
inductive MaySkip (d : Nat) (s : St) (w : Option Check.Ty) : Expr → Prop where
  | direct {pa loc as outer} (builtin : BuiltinPath pa w) :
      MaySkip d s w (.mk (.call (.mk (.path pa) loc) as) outer)
  | method {x m as outer} (unnamed : NoOwner (d-4) s x) :
      MaySkip d s w (.mk (.method x m as) outer)

theorem callWrite {x} (mode : s.staticOnly = false)
    (shape : CallSite e sp x args) (regular : ¬ MaySkip d s w e)
    (run : (Check.exprAt d e w).run s = .ok (v,t)) :
    ∃ n raw a, (Check.exprBodyAt n e w).run s = .ok (raw,a) ∧
      ValueWrite s a sp ∧ Effect true a t ∧ Log.Progress true a t := by
  obtain ⟨n,raw,a,rfl,body,rest⟩ := valueBody run
  refine ⟨n,raw,a,body,?_,rest⟩
  cases n with
  | zero => rw [Check.exprBodyAt.eq_def] at body; contradiction
  | succ n =>
    cases shape with
    | generic =>
      rw [Check.exprBodyAt.eq_def] at body
      exact genericWrite (d := n) body
    | direct =>
      rw [Check.exprBodyAt.eq_def] at body
      exact directWrite (d := n) (w := w) mode (fun implicitCall => regular (.direct implicitCall)) body
    | method =>
      rw [Check.exprBodyAt.eq_def] at body
      exact methodWrite (d := n) (fun h => regular (.method h)) body

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Calls
