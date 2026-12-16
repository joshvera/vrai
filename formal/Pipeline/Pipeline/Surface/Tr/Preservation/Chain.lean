import Pipeline.Surface.Tr.Preservation.Front

/-!
# Experimental #249, a flattened sum in an action guard

The checker scans the left chain. Translation still descends into both
binary expressions. The intermediate addition has no recording.
-/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases
open _root_.Surface _root_.Surface.Check
open Mixed (save Scoped IntegerRun ArithFlat)

def firstSum : SExpr :=
  .mk (.binary .add (Witness.field 128) (.mk (.int 1) ⟨137,138⟩)) ⟨128,138⟩

def outerSum : SExpr :=
  .mk (.binary .add firstSum (.mk (.int 1) ⟨141,142⟩)) ⟨128,142⟩

def chainGuard : SExpr :=
  .mk (.binary .lt outerSum (.mk (.int 0) ⟨145,146⟩)) ⟨128,146⟩

def flatWrites : TypeWrites :=
  [(⟨141,142⟩,.number), (⟨137,138⟩,.number), (⟨128,134⟩,.number), (⟨128,132⟩,.state)]

def sumWrites : TypeWrites := (⟨128,142⟩,.number) :: flatWrites
def guardWrites : TypeWrites := (⟨128,146⟩,.flag) :: (⟨145,146⟩,.number) :: sumWrites
def chainWrites := returned 185 ++ guardWrites

namespace Recording

variable {s : Schema} {h : Header} {id : Nat} {st : St}

/-- Enter a flattened addition through an actual receiver. Only the
projection and the right operand are checked here. No function role
or predicate-specific input is required. -/
theorem field_add_flat {r ps xs n} (base proj root : Span) (field : Ident)
    (self : h.2.selfParam.isSome = true) (fields : s.fields = [(field.text,.int)])
    (sep : base.hi < proj.hi) (rhs : IntegerRun s h r ps xs n) :
    ArithFlat s h (.mk (.binary .add (.mk (.field (.mk .selfValue base) field) proj) r) root)
      (ps ++ [(proj,.number),(base,.state)]) (xs ++ []) (max 2 n + 1) := by
  intro op choice same st id d slots fuel tail
  rcases choice with rfl | rfl
  case inr => contradiction
  obtain ⟨d,rfl⟩ : ∃ j, d = j+2 := ⟨d-2,by omega⟩
  obtain ⟨left,right⟩ := slots.append
  have fr := left.1.fresh
  have lhs := projection_ok d field (left.1.self self) (left.1.scalar.slot fields)
    (ty := .int) (by simp) (fr _ (.tail _ (.head _))) (fr _ (.head _)) sep
  rw [left.1.scalar.concrete,Std.HashMap.getD_empty] at lhs
  obtain ⟨_,_,run,_⟩ := rhs (d := d+4) right (by omega) (.inr rfl)
  rw [Mixed.push_operand (.inl rfl), Mixed.chain_start (by rfl), Mixed.write_append]
  exact Mixed.sum_start tail lhs run

theorem sum_run (self : h.2.selfParam.isSome = true) (fields : s.fields = [("n",.int)]) :
    IntegerRun s h outerSum sumWrites [] 4 := by
  have first : ArithFlat s h firstSum flatWrites.tail [] 3 :=
    field_add_flat ⟨128,132⟩ ⟨128,134⟩ ⟨128,138⟩ (Witness.ident "n" 133)
      self fields (by decide) (Mixed.number 1 ⟨137,138⟩)
  have flat : ArithFlat s h outerSum flatWrites [] 4 :=
    Mixed.more_flat (op := .add) ⟨128,142⟩ (.inl rfl) rfl first
      (Mixed.number 1 ⟨141,142⟩)
  intro st id d want slots fuel context
  obtain ⟨d,rfl⟩ : ∃ j, d = j+6 := ⟨d-6,by omega⟩
  have run := flat (op := .add) (d := d) (.inl rfl) rfl slots.cons.2 fuel []
  unfold outerSum at run
  rw [Mixed.push_operand (.inl rfl)] at run
  refine ⟨none,none,fresh_int_step (e := outerSum) (d := d+6) slots.cons.1
    (by simp [outerSum,Expr.k]) context ?_⟩
  exact Mixed.arith_body (.inl rfl) rfl context run

theorem sum_shape : ArithOperand outerSum sumWrites flatWrites [] 4 :=
  .more _ (.inl rfl) rfl (.pair _ (.inl rfl) rfl (.field .receiver _ _ _) (.lit 1 _)) (.lit 1 _)

theorem chain_test (d : Nat) (a : Slots s h id st guardWrites)
    (self : h.2.selfParam.isSome = true) :
    (exprAt (d+33) chainGuard (some .bool)).run st =
      .ok ({ty := .bool}, save id (headerKey h) st guardWrites) := by
  have slots : Scoped s h id st guardWrites [] := ⟨a.ready, by simp⟩
  refine (fresh_bool_step (d := d+30) (e := chainGuard) slots.cons.1
    (by simp [chainGuard,Expr.k]) (.inr rfl) ?_).1
  exact Mixed.arith_test_body (d := d+24) _ (.inl rfl) sum_shape (.lit 0 _)
    (sum_run self a.fields) (Mixed.number 0 _) slots.cons.2 (by omega)

end Recording

theorem sum_form {id st} (d k : Nat)
    (base : (Capture.stepCx st).tyAtRec 0 ⟨128,132⟩ = some (.def_ id))
    (dispatch : Dispatch st) :
    ∃ t, Number id (Capture.stepCx st) "n" Γ (d+4) (k+9) outerSum t := by
  refine ⟨_, .op _ true (.op _ true (.field (Δ := Γ) (Witness.ident "n" 133) rfl rfl base)
    (.lit 1 ?_) ?_ ?_) (.lit 1 ?_) ?_ ?_⟩
  all_goals apply dispatch; unfold Syntax.Inside; decide

theorem chain_trace :
    Trace [.require chainGuard ⟨119,178⟩] (result 185 1) chainWrites := by
  constructor
  · constructor <;>
      simp [chainWrites, returned, guardWrites, sumWrites, flatWrites, Mixed.Distinct,
        List.pairwise_cons, Syntax.Inside, Span.mk.injEq]
  · constructor <;> simp
  · intro s id st a
    exact Recording.require_result 99977 185 1 _ _ chainGuard (ps := guardWrites) a
      (fun _ b => Recording.chain_test 99965 b rfl)
  · intro id st hits dispatch _
    have record := hits _ (.head _)
    have base := hits (⟨128,132⟩,.state) (by
      simp [chainWrites,returned,guardWrites,sumWrites,flatWrites])
    obtain ⟨_,sum⟩ := sum_form 11 986 (id := id) base dispatch
    refine .require _ (.lt _ sum (.lit 0 ?_) ?_ ?_) (.ret _ _ rfl record (.lit 1 ?_))
    all_goals apply dispatch; unfold Syntax.Inside; decide

variable {src : Source}

theorem chain_accepted {req : InputFile} (v : Valid (guardedFor req chainGuard) req.key src) :
    ∃ t, Corresponds (name := req.key) (guardedFor req chainGuard) src chainWrites t :=
  chain_trace.accepted v

/-- Effective readings after all the request writes. In particular a
missing arithmetic entry does not license a missing receiver. -/
theorem chain_recordings {req : InputFile} (v : Valid (guardedFor req chainGuard) req.key src) :
    ∃ last id, Front.run (guardedFor req chainGuard) req.key = .ok last ∧
      last.stateTy = some (.def_ id) ∧ Recorded id last chainWrites ∧
      (Capture.stepCx last).tyAtRec 0 ⟨128,132⟩ = some (.def_ id) ∧
      (Capture.stepCx last).tyAtRec 0 ⟨128,138⟩ = none ∧
      bvAt (Capture.stepCx last) ⟨128,138⟩ = none ∧
      (Capture.stepCx last).tyAtRec 0 ⟨128,142⟩ = some .int ∧
      (Capture.stepCx last).tyAtRec 0 ⟨185,195⟩ = some (.def_ id) := by
  obtain ⟨last,id,front,state,_,reads,_,_,_,dispatch,_,_⟩ := chain_trace.front v
  refine ⟨last,id,front,state,reads,reads.1 (⟨128,132⟩,.state) ?_,
    reads.2 _ (by unfold Syntax.Inside; decide) ?_,
    dispatch _ (by unfold Syntax.Inside; decide),reads.1 (⟨128,142⟩,.number) ?_,
    reads.1 _ (.head _)⟩
  all_goals simp [chainWrites,returned,guardWrites,sumWrites,flatWrites,Span.mk.injEq]

/-- Check both additions, including on inputs outside Int64. The
receiver is read as supplied, just as in the independent evaluator. -/
def chainOutcome (n : Int) : List Int × Bool :=
  if i64 (n+1) && i64 (n+1+1) then
    (if n+1+1 < 0 then [1] else [], false)
  else ([], true)

theorem chain_source {req : InputFile} (v : Valid (guardedFor req chainGuard) req.key src) (n : Int) :
    successors src (row "n" n) =
      ((chainOutcome n).1.map (row "n"), (chainOutcome n).2) := by
  have sel := Witness.select_methods (i := implementation [.require chainGuard ⟨119,178⟩]
    (result 185 1)) (template v)
  have decl := next_decl (ss := [.require chainGuard ⟨119,178⟩]) (e := result 185 1) v
  have params : src.next.decl.params = [] := by rw [decl]; rfl
  have body : src.next.decl.body = .mk [.require chainGuard ⟨119,178⟩] (result 185 1)
      ⟨112,233⟩ := by rw [decl]
  simp only [successors, run, sel.roles.next.path, entry, params, body, statements,
    chainGuard, outerSum, firstSum, Witness.field, Witness.ident, value, row, List.lookup]
  have add : (_root_.Surface.BinaryOp.add == .and) = false := rfl
  have lt : (_root_.Surface.BinaryOp.lt == .and) = false := rfl
  simp only [List.lookup, beq_self_eq_true, Option.bind_eq_bind, Option.bind_some, pure,
    add, lt, Bool.false_and, Bool.false_eq_true, ↓reduceIte, applyBinary,
    show checked 1 = some (.scalar (.int 1)) by rfl,
    show checked 0 = some (.scalar (.int 0)) by rfl]
  cases a : i64 (n+1) <;> simp [checked,chainOutcome,a]
  cases b : i64 (n+1+1) <;> simp
  by_cases c : n+1+1 < 0 <;> simp [c]
  unfold result Witness.ret
  rw [action] <;> try solve | simp
  change (match buildRecord src.layout (value src.layout true 15)
      [("self", .state [("n", .int n)])]
      [(Witness.ident "n" (185+4), some (.mk (.int 1) ⟨185+7,185+8⟩))] with
    | some (.state r) => ([r], false)
    | _ => ([], true)) = _
  unfold buildRecord
  rw [sel.fields]
  rfl

theorem chain_outcomes {req : InputFile} (v : Valid (guardedFor req chainGuard) req.key src) :
    ∃ t, Corresponds (name := req.key) (guardedFor req chainGuard) src chainWrites t ∧ ∀ n,
      t.model.M.evA (targetEnv n) t.model.M.next =
        ((chainOutcome n).1.map TypedTLA.Val.int, (chainOutcome n).2) := by
  obtain ⟨t,c⟩ := chain_accepted v
  exact ⟨t,c,fun n => c.outcome (chain_source v n)⟩

theorem chain_control :
    ∃ src t, Valid (guarded chainGuard) "demo" src ∧
      Corresponds (guarded chainGuard) src chainWrites t ∧
      t.model.M.evA (targetEnv (-3)) t.model.M.next = ([.int 1], false) ∧
      t.model.M.evA (targetEnv (-2)) t.model.M.next = ([], false) ∧
      t.model.M.evA (targetEnv 9223372036854775806) t.model.M.next = ([], true) ∧
      t.model.M.evA (targetEnv 9223372036854775807) t.model.M.next = ([], true) := by
  have enabled : observed (guarded chainGuard) (-3) ([row "n" 1], false) := by
    rw [observed_iff]
    decide +kernel
  obtain ⟨src,v,_⟩ := enabled
  obtain ⟨t,c,out⟩ := chain_outcomes v
  exact ⟨src,t,v,c,out (-3),out (-2),out _,out _⟩

/-- A non-strict comparison has the same operand types and admits
the disabled boundary case. The script also changes the actual next. -/
def chainNonStrict : Step :=
  let one : Term .int := Tm.intLit 1
  let sum := Tm.add (Tm.add Capture.selfTerm one) one
  Ta.req (Tm.le sum (Tm.intLit 0)) (Ta.ret one)

theorem chain_comparison {req : InputFile} (v : Valid (guardedFor req chainGuard) req.key src) :
    ¬ Same "n" (successors src (row "n" (-2)))
      (TypedTLA.evalActionM elabCfg (targetEnv (-2)) chainNonStrict.a) := by
  rw [chain_source v]
  change ¬ Same "n" ([],false) ([.int 1],false)
  simp [Same]

/-- Even an Int entry (which passes the bit-vector test) cannot
justify projection from a receiver that needs a state entry. -/
theorem chain_receiver {st : St} (wrong : (Capture.stepCx st).tyAtRec 0 ⟨128,132⟩ = some .int)
    (id d k : Nat) (t : Term .int) :
    ¬ Number id (Capture.stepCx st) "n" Γ d k (Witness.field 128) t := by
  intro term
  cases term with
  | field _ _ _ hit =>
    change (Capture.stepCx st).tyAtRec 0 ⟨128,132⟩ = some (.def_ id) at hit
    rw [wrong] at hit
    cases hit

theorem mixed_dropped_error :
    ∃ src t, Valid (graph [] mixed) "demo" src ∧ Corresponds (graph [] mixed) src mixedWrites t ∧
      ¬ Same "n" (successors src (row "n" 0))
        ((t.model.M.evA (targetEnv 0) t.model.M.next).1, false) := by
  obtain ⟨src,v,raw⟩ := mixed_error
  obtain ⟨t,c⟩ := mixed_accepted v
  refine ⟨src,t,v,c,?_⟩
  rw [raw]
  simp [Same]

end Pipeline.Surface.Tr.Fragment.Preservation.Cases
