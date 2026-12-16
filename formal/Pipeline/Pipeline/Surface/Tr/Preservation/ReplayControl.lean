import SpockIR.Eval
import Pipeline.Surface.Tr.Preservation.ReplayOrigin
import Pipeline.Surface.Tr.Preservation.Scoped

/-! # Experimental #249, a violating candidate before or after overflow -/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases
open _root_.Surface _root_.Surface.Check
open Mixed (save)
open IntLet (inScope)

namespace Recording

/-- A record with a computed integer field. Check the operand before saving
the surrounding state type, even if evaluation will overflow. -/
theorem operand_step {e : SExpr} {ps : TypeWrites} {flat n s h id st}
    (d lo hi : Nat) (tree : LocalTail.Operand e ⟨ps,[]⟩ flat n) (fuel : 6 * n ≤ d)
    (a : Slots s h id st ((⟨lo,hi⟩,.state) :: ps)) :
    (stepAt (d+8) (Witness.ret lo hi e) (.def_ id)).run st =
      .ok ((),save id (headerKey h) st ((⟨lo,hi⟩,.state) :: ps)) := by
  obtain ⟨fresh,ready⟩ := a.ready.cons
  obtain ⟨lit,negLit,child,_⟩ := (tree.runs (s := s) (h := h)).1
    ⟨ready, by simp [LocalTail.Present]⟩ fuel (.inr rfl)
  change (exprAt (d+3) e (some .int)).run st =
    .ok (_,save id (headerKey h) st ps) at child
  let mid := save id (headerKey h) st ps
  have body : (exprBodyAt (d+5) (Witness.ret lo hi e) (some (.def_ id))).run st =
      .ok ({ty := .def_ id},mid) := by
    obtain ⟨lt,slot⟩ := Array.getElem?_eq_some_iff.mp (a.ready.scalar.slot a.fields)
    unfold Witness.ret
    rw [exprBodyAt] <;> try solve | simp
    simp only [Expr.k]
    rw [structExprAt]
    dsimp only [Witness.path, Witness.ident]
    simp only [beq_iff_eq, show "S" ≠ "Self" by decide, ↓reduceIte, scopedPath, scopedPath.go,
      defOf, StateT.run_bind, StateT.run_get, StateT.run_pure, pure_bind, a.owner,
      a.plain.cur, a.plain.root, a.plain.structs, String.empty_append,
      getElem!_pos st.types id lt, slot, List.forIn_cons, List.forIn_nil, List.find?_cons,
      List.find?_nil, beq_self_eq_true, List.contains_nil, List.contains_cons,
      Std.HashMap.contains_empty, Bool.false_eq_true, List.isEmpty_nil, Bool.not_true,
      child, ok_bind]
    rfl
  let last := saveType mid (headerKey h) ⟨lo,hi⟩ (.def_ id)
  have inner : (exprInnerAt (d+6) (Witness.ret lo hi e) (some (.def_ id))).run st =
      .ok ({ty := .def_ id},last) := by
    change FreshType mid (headerKey h) ⟨lo,hi⟩ at fresh
    rw [exprInnerAt]
    dsimp only
    rw [StateT.run_bind, body, ok_bind]
    cases syn : mid.synthetic <;>
      simp only [Witness.ret, Expr.sp, StateT.run_bind, StateT.run_get, StateT.run_pure,
        StateT.run_set, pure_bind, fresh.record, fresh.mono, fresh.within, syn, Bool.false_or,
        Bool.true_and, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, Check.unit,
        fresh.span, fresh.instanceKey, last, saveType] <;> rfl
  have run : (exprAt (d+7) (Witness.ret lo hi e) (some (.def_ id))).run st =
      .ok ({ty := .def_ id},last) := by
    rw [exprAt, StateT.run_bind, inner, ok_bind]
    have no : needsCoerce (.def_ id) (.def_ id) = false := by
      rw [needsCoerce.eq_def, ite_eq_left (beq_self_eq_true _)]
    simp only [expectedV, Witness.ret, Expr.k, expectTy, compatible_self, no, coerce, V.negative,
      Bool.not_false, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get,
      pure_bind, Option.map_none, Option.getD_none, Bool.and_false, ite_self]
    split <;> first | rfl | split <;> first | rfl | split <;> rfl
  rw [stepAt]
  simp only [Witness.ret, Expr.k] at run ⊢
  rw [actionCallAt]
  simp only [Expr.k, StateT.run_bind, StateT.run_pure, pure_bind, run, ok_bind]
  rfl

end Recording

open ChoiceList LocalTail

/-- Top-level choice with no implicit integer binding. Reuse the nested
choice run and its sibling frames at the actual root budgets. -/
theorem ChoiceList.ScopedList.empty_scope {es w}
    (arms : ScopedList [] 99968 15 998 115 230 es w) :
    Trace [] (Cases.choice es) w.types w.names := by
  have fit := Sequential.widen (outer := ⟨89,233⟩) arms.fit (by unfold Syntax.Inside; decide)
  refine ⟨fit.1, fit.2, ?_, ?_⟩
  · intro s id st slots
    have run := arms.runChoice ⟨114,230⟩ slots.pushScope (by simp [Nested.Available])
    rw [Recording.write_scope] at run
    unfold inScope at run
    change (stepBlockAt (99968+32) (.mk [] (anyAt ⟨114,230⟩ es) ⟨112,233⟩) (.def_ id)).run st = _
    rw [stepBlockAt, arm_scope, List.forIn_nil, StateT.run_bind, StateT.run_pure, pure_bind, run]
    generalize Mixed.write _ _ _ _ _ = t
    rfl
  · intro id st hits dispatch names
    exact .any _ es (arms.form (by simp [Visible]) rfl hits dispatch names)

namespace Origin

def excess : SExpr := Witness.ret 134 167 (.mk (.binary .add
  (.mk (.int 9223372036854775807) ⟨141,160⟩) (.mk (.int 1) ⟨163,164⟩)) ⟨141,164⟩)

def twoFirst := [result 119 2, excess]
def overflowFirst := [excess, result 185 2]
def onlyTwo := [result 119 2]

def excessWrites : TypeWrites :=
  [(⟨134,167⟩,.state),(⟨141,164⟩,.number),(⟨163,164⟩,.number),(⟨141,160⟩,.number)]

private theorem excess_arm : ScopedArm [] 99968 15 998 excess ⟨excessWrites,[]⟩ := by
  constructor
  · constructor <;> constructor <;>
      simp [excess, Witness.ret, Expr.sp, excessWrites, Syntax.Inside, Mixed.Distinct,
        List.pairwise_cons, Span.mk.injEq]
  · intro s h id st slots _
    rw [stepBranchAt]
    exact Recording.operand_step (99968+21) 134 167
      (.pair _ (.inl rfl) rfl (.lit 9223372036854775807 _) (.lit 1 _)) (by decide) slots
  · intro id cx Δ _ _ hits dispatch _
    refine .ret _ _ rfl (hits _ (.head _)) (.op _ true (.lit 9223372036854775807 ?_)
      (.lit 1 ?_) ?_ ?_)
    all_goals apply dispatch; unfold Syntax.Inside; decide

private theorem literal_arm (lo : Nat) (n : Int) (lower : 115 ≤ lo) (upper : lo + 10 < 230) :
    ScopedArm [] 99968 15 998 (result lo n) ⟨returned lo,[]⟩ := by
  refine ⟨⟨(localResult_fit lo).1, by simp [Mixed.LocalRange]⟩, ?_, ?_⟩
  · intro s h id st slots _
    rw [stepBranchAt]
    exact Recording.result_step (99968+21) lo n slots
  · intro id cx Δ _ _ hits dispatch _
    exact .ret _ _ rfl (hits _ (.head _)) (.lit n (dispatch _ (by
      unfold Syntax.Inside; dsimp; omega)))

theorem traces :
    Trace [] (choice twoFirst) (excessWrites ++ returned 119) ∧
    Trace [] (choice overflowFirst) (returned 185 ++ excessWrites) ∧
    Trace [] (choice onlyTwo) (returned 119) := by
  have first := literal_arm 119 2 (by decide) (by decide)
  have last := literal_arm 185 2 (by decide) (by decide)
  have a : ScopedList [] 99968 15 998 115 230 twoFirst ⟨excessWrites ++ returned 119,[]⟩ :=
    .cons first (by unfold Syntax.Inside; decide) (by decide)
      (.cons excess_arm (by unfold Syntax.Inside; decide) (by decide) .nil)
  have b : ScopedList [] 99968 15 998 115 230 overflowFirst ⟨returned 185 ++ excessWrites,[]⟩ :=
    .cons excess_arm (by unfold Syntax.Inside; decide) (by decide)
      (.cons last (by unfold Syntax.Inside; decide) (by decide) .nil)
  have c : ScopedList [] 99968 15 998 115 230 onlyTwo ⟨returned 119,[]⟩ :=
    .cons first (by unfold Syntax.Inside; decide) (by decide) .nil
  exact ⟨a.empty_scope, b.empty_scope, c.empty_scope⟩

/-- The two equal candidates straddle both overflow and a distinct success. -/
def middle := [result 119 2, excess, result 185 1, result 205 2]

def middleWrites := returned 205 ++ returned 185 ++ excessWrites ++ returned 119

/-- Insert an arm between the two successes without assuming that the
arm produces a result. Its checker writes still precede the final pair. -/
theorem between_locals {e ps xs} (arm : ScopedArm [] 99968 15 998 e ⟨ps,xs⟩)
    (loc : Syntax.Inside ⟨129,185⟩ e.sp) :
    Trace [] (choice [result 119 2,e,result 185 1,result 205 2])
      (returned 205 ++ returned 185 ++ ps ++ returned 119) xs := by
  have right : e.sp.hi ≤ 185 := loc.2.2
  have later : Syntax.Inside ⟨e.sp.hi,230⟩ (result 185 1).sp :=
    ⟨right, by change 185 < 195; decide, by change 195 ≤ 230; decide⟩
  have arms : ScopedList [] 99968 15 998 115 230 [result 119 2,e,result 185 1,result 205 2]
      ⟨returned 205 ++ returned 185 ++ ps ++ returned 119,xs⟩ := by
    simpa only [Writes.thenWrite,List.append_nil,List.nil_append] using
      ScopedList.cons (hi := 230) (lo := 115) (literal_arm 119 2 (by decide) (by decide))
        (by unfold Syntax.Inside; decide) (by decide)
        (.cons arm ⟨loc.1,loc.2.1,by change e.sp.hi ≤ 230; omega⟩ (by omega)
          (.cons (literal_arm 185 1 (by decide) (by decide)) later (by decide)
            (.cons (literal_arm 205 2 (by decide) (by decide)) (by unfold Syntax.Inside; decide)
              (by decide) .nil)))
  exact arms.empty_scope

theorem between_trace {e ps} (arm : ScopedArm [] 99968 15 998 e ⟨ps,[]⟩)
    (loc : Syntax.Inside ⟨129,185⟩ e.sp) :
    Trace [] (choice [result 119 2,e,result 185 1,result 205 2])
      (returned 205 ++ returned 185 ++ ps ++ returned 119) :=
  between_locals arm loc

theorem middle_trace : Trace [] (choice middle) middleWrites :=
  between_trace excess_arm (by unfold Syntax.Inside; decide)

/-- Observe the independent source before invoking the checker. -/
structure SourceView where
  init : Raw
  safeAtZero : Option Bool
  raw : Raw
  allowedAtTwo : Option Bool
  safeAtTwo : Option Bool
  deriving DecidableEq

def sourceView (src : Source) : SourceView :=
  ⟨initial src, predicate src.layout src.invariant (row "n" 0),
   successors src (row "n" 0), predicate src.layout src.constraint (row "n" 2),
   predicate src.layout src.invariant (row "n" 2)⟩

def expected (err : Bool) : SourceView :=
  ⟨([row "n" 0],false), some true, ([row "n" 2],err), some true, some false⟩

def Control (req : InputFile) (es : List SExpr) (ps : TypeWrites) (err : Bool) : Prop :=
  let g := graphAt req [] (choice es)
  ∃ src t, Valid g req.key src ∧ sourceView src = expected err ∧
    expansion (successors src (row "n" 0)) = (if err then none else some [row "n" 2]) ∧
    Corresponds (name := req.key) g src ps t ∧ t.invNames = ["safe"] ∧ ReplayAtTwo t.model.M [2] err

private theorem control (req : InputFile) {es ps err} (trace : Trace [] (choice es) ps)
    (source : (bounded (graphAt req [] (choice es)) req.key).map sourceView = some (expected err)) :
    Control req es ps err := by
  obtain ⟨src,bound,view⟩ := Option.map_eq_some_iff.mp source
  have valid := bounded_iff.mp bound
  have raw : successors src (row "n" 0) = ([row "n" 2],err) :=
    congrArg SourceView.raw view
  obtain ⟨t,c,names,seen,_⟩ := trace.replay_two (ns := [2]) valid raw (by simp)
  exact ⟨src,t,valid,view,by rw [raw]; rfl,c,names,seen⟩

/-- The sole surviving candidate violates safe in all three cases. Only
the clean control supplies a named invariant witness. -/
theorem controls (req : InputFile) :
    Control req twoFirst (excessWrites ++ returned 119) true ∧
    Control req overflowFirst (returned 185 ++ excessWrites) true ∧
    Control req onlyTwo (returned 119) false :=
  ⟨control req traces.1 (by rw [bounded_at]; decide +kernel), control req traces.2.1 (by rw [bounded_at]; decide +kernel),
   control req traces.2.2 (by rw [bounded_at]; decide +kernel)⟩

namespace IR
open SpockIR

def candidate (t : TypeId) (i r : TyId) : SpockIR.Step :=
  .yield (.mk (.struct t [.mk (.int 2) i]) r)

def excess (t : TypeId) (i r : TyId) : SpockIR.Step :=
  .yield (.mk (.struct t [.mk (.binary .add (.mk (.int i64max) i) (.mk (.int 1) i)) i]) r)

def events (c : SpockIR.Ctx) (env : SpockIR.Env) (xs : List SpockIR.Step) :=
  outs (stepD (sem c maxDepth) env (.any xs))

/-- Independent, hand-written IR steps. No claim that lowering produced
them. The aggregate error bit cannot decide ordered enabledness. -/
theorem orders (c : SpockIR.Ctx) (env : SpockIR.Env) (t : TypeId) (i r : TyId) :
    let a := events c env [candidate t i r, excess t i r]
    let b := events c env [excess t i r, candidate t i r]
    let good := events c env [candidate t i r]
    let err := Err.undefined s!"integer overflow: {i64max+1}"
    a = [some (.ok () (.struct t [.int 2])), some (.err err default)] ∧
      b = a.reverse ∧ collect a = .error err ∧ collect b = .error err ∧
      firstOk a = .ok true ∧ firstOk b = .error err ∧
      collect good = .ok [.struct t [.int 2]] ∧ firstOk good = .ok true := by
  dsimp only [events, candidate, excess]
  simp only [stepD, anyD, sem, show budget - 1 = (budget - 5) + 4 from rfl,
    semAt, evalF, evalsF, List.mapM_cons, List.mapM_nil]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end IR
end Origin
end Pipeline.Surface.Tr.Fragment.Preservation.Cases
