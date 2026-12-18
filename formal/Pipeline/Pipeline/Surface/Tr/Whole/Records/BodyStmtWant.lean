import Pipeline.Surface.Tr.Whole.Records.BodyStmtLeaves

/-! F0019, #440. Localize a recorded destination that differs from
the expectation of a checked initializer. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Want
open _root_.Surface
open _root_.Surface.Check (St V)
open BodyHistory (bindRun)

variable {c : Cx} {sp : Span} {dst : Check.Ty} {w : Option Check.Ty}
  {b m a z : St} {x : SExpr} {v y : V} {d : Nat}

/-- The same caller key is tried before the ordinary fallback in
every snapshot, independent of where the checker is currently active. -/
def atState (c : Cx) (sp : Span) (s : St) := ({ c with st := s } : Cx).wantAtRec c.unit sp

set_option maxHeartbeats 1000000 in
theorem inner (body : (Check.exprBodyAt d x w).run b = .ok (v,m))
    (run : (Check.exprInnerAt (d+1) x w).run b = .ok (v,a)) :
    atState c sp a = atState c sp m := by
  rw [Check.exprInnerAt,StateT.run_bind,body,BodyHistory.okBind] at run
  cases mono : m.inMono <;> cases syn : m.synthetic <;> cases flag : m.record
  all_goals
    repeat' first
      | simp only [StateT.run_bind,StateT.run_get,StateT.run_set,StateT.run_pure,
          pure_bind,Check.unit,mono,syn,flag,Bool.not_false,Bool.not_true,
          Bool.true_or,Bool.false_or,Bool.true_and,Bool.false_and,Bool.false_eq_true,↓reduceIte] at run
      | split at run
      | cases run
  all_goals rfl

set_option maxHeartbeats 1000000 in
/-- An ordinary replacement and a first specialized insertion both
write the actual expectation. A shadowing entry can only be older. -/
theorem expected (run : (Check.expectedV x v w).run a = .ok (y,z))
    (different : w ≠ some dst) (hit : atState c sp z = some dst) :
    atState c sp a = some dst := by
  cases w with
  | none => cases run; exact hit
  | some t =>
    have ok := (BodyExpr.expectedResult run).1 t rfl
    simp only [Check.expectedV,ok,Bool.not_true,Bool.false_and,Bool.false_eq_true,↓reduceIte] at run
    simp only [Check.expectTy,ok,↓reduceIte,pure_bind] at run
    split at run <;> split at run <;> (try split at run)
    all_goals try solve | cases run
    all_goals
      obtain ⟨_,_,get,final⟩ := bindRun run
      cases get
      clear run
      repeat' first | cases final | split at final
    all_goals try exact hit
    all_goals
      simp only [atState,Cx.wantAtRec,Std.HashMap.get?_eq_getElem?,Std.HashMap.getElem?_insert,
        Std.HashMap.getElem?_insertIfNew] at hit ⊢
      split at hit <;> try exact hit
      simp only [Option.orElse] at hit ⊢
      first | exact (different hit).elim | split at hit <;> simp_all

theorem beforeExpected (trace : BodyExpr.Trace d b x w v m y z)
    (different : w ≠ some dst) (hit : atState c sp z = some dst) :
    atState c sp m = some dst := by
  obtain ⟨a,store,meet,_⟩ := trace.continuation
  rw [← inner trace.body store]
  exact expected meet different hit

private theorem probe {i opt} (hit : (Check.bvWant i w sp).run b = .ok (opt,m)) : b = m := by
  unfold Check.bvWant at hit
  split at hit
  · split at hit
    · cases hit; rfl
    · obtain ⟨_,_,_,bad⟩ := bindRun hit
      obtain ⟨_,_,failed,_⟩ := bindRun bad
      contradiction
  · cases hit; rfl

private theorem integer {i p}
    (run : (Check.exprBodyAt d (.mk (.int i) p) w).run b = .ok (v,m)) : b = m := by
  cases d with
  | zero => rw [Check.exprBodyAt] at run; contradiction
  | succ d =>
    rw [Check.exprBodyAt.eq_def] at run
    simp only [_root_.Surface.Expr.k] at run
    obtain ⟨opt,_,hit,rest⟩ := bindRun run
    cases opt <;> cases rest <;> exact probe hit

/-- The signed literal shortcut skips the operand. All other successful
minus checks end at the state returned by the operand. -/
theorem minusRun
    (run : (Check.exprBodyAt (d+1) (.mk (.unary .neg x) sp) w).run b = .ok (v,m)) :
    b = m ∨ ∃ arg, (Check.exprAt d x none).run b = .ok (arg,m) := by
  rw [Check.exprBodyAt.eq_def] at run
  simp only [_root_.Surface.Expr.k,show (UnaryOp.neg == .neg) = true from rfl,
    Bool.true_and,↓reduceIte] at run
  split at run
  obtain ⟨opt,_,test,run⟩ := bindRun run
  cases probe test
  cases opt
  case some => cases run; exact .inl rfl
  all_goals
    obtain ⟨_,u,child,ret⟩ := bindRun run
    have same : u = m := by
      split at ret
      · cases ret; rfl
      obtain ⟨_,_,ok,done⟩ := bindRun ret
      unfold Check.expectTy at ok
      split at ok
      · cases ok; cases done; rfl
      · obtain ⟨_,_,_,rest⟩ := bindRun ok
        obtain ⟨_,_,_,bad⟩ := bindRun rest
        contradiction
    subst m
    exact .inr ⟨_,child⟩

private theorem negative {i p}
    (run : (Check.exprBodyAt (d+1) (.mk (.unary .neg (.mk (.int i) p)) sp) w).run b = .ok (v,m))
    (hit : atState c sp m = some dst) : atState c sp b = some dst := by
  rcases minusRun run with rfl | ⟨_,child⟩
  · exact hit
  · obtain ⟨_,_,_,_,trace⟩ := BodyExpr.traceExpr child
    rw [integer trace.body]
    exact beforeExpected trace (by simp) hit

theorem leaf {k : ExprKind}
    (valid : BodyLimits.Failure.Leaf k none ∨ ∃ raw, k = .bitVec raw ∧ ∃ i, bvLitValue raw = some i)
    (run : (Check.exprBodyAt d (.mk k sp) w).run b = .ok (v,m))
    (hit : atState c sp m = some dst) : atState c sp b = some dst := by
  cases d with
  | zero => rw [Check.exprBodyAt] at run; contradiction
  | succ d =>
    rcases valid with h | ⟨text,rfl,_⟩
    · cases h with
      | integer => rwa [integer run]
      | negative => exact negative run hit
      | boolean =>
        rw [Check.exprBodyAt.eq_def] at run
        simp only [_root_.Surface.Expr.k] at run
        cases run
        exact hit
      | receiver =>
        rw [Check.exprBodyAt.eq_def] at run
        cases present : b.body.hasSelf <;>
          simp only [_root_.Surface.Expr.k,StateT.run_bind,StateT.run_get,pure_bind,present] at run
        · contradiction
        · cases run; exact hit
    · rw [Check.exprBodyAt.eq_def] at run
      simp only [_root_.Surface.Expr.k] at run
      split at run <;> cases run
      exact hit

/-- Split a conflicting read by the first part of this expression
check that can account for it. A terminal initializer has no middle
case, even when unary negation checks an integer child. -/
def Origin (c : Cx) (d : Nat) (b : St) (x : SExpr) (w : Option Check.Ty)
    (y : V) (z : St) (dst : Check.Ty) : Prop :=
  atState c x.sp z ≠ some dst ∨
  (atState c x.sp z = some dst ∧ (atState c x.sp b = some dst ∨
    (atState c x.sp b ≠ some dst ∧ ¬ RhsLeaf x ∧
      ∃ i v m, d = i+2 ∧ BodyExpr.Trace i b x w v m y z ∧ atState c x.sp m = some dst)))

theorem origin {n : Nat} (run : (Check.exprAt d x w).run b = .ok (y,z))
    (scan : BodyLimits.Scanned 1000 (scanCx c) n (.value x))
    (different : w ≠ some dst) : Origin c d b x w y z dst := by
  by_cases after : atState c x.sp z = some dst
  case neg => exact .inl after
  refine .inr ⟨after,?_⟩
  by_cases prior : atState c x.sp b = some dst
  · exact .inl prior
  obtain ⟨k,s⟩ := x
  obtain ⟨i,v,m,depth,trace⟩ := BodyExpr.traceExpr run
  have hit := beforeExpected trace different after
  refine .inr ⟨prior,?_,i,v,m,depth,trace,hit⟩
  intro terminal
  exact prior (leaf (terminal.allowed scan).2 trace.body hit)

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Want
