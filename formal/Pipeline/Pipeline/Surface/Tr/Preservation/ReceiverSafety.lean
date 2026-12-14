import Pipeline.Surface.Tr.Preservation.DirectSafety

/-! # Experimental #249, direct scalar steps with a receiver

The first arm adds a signed literal to self.n. The second returns a
constant even if that addition overflows. A successful reset expansion
alone cannot prove this family safe.
-/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases.ReceiverSafety
open _root_.Surface _root_.Surface.Check
open Mixed (save)
open IntLet (inScope)
open Recording (Slots ok_bind)
open ScalarDemo (sourceReach)
open Pipeline (SafeC)

def shift (q : Int) : SExpr :=
  .mk (.binary .add (Witness.field 128) (.mk (.int q) ⟨137,157⟩)) ⟨128,157⟩

def arms (q b : Int) := choice [Witness.ret 121 159 (shift q), result 185 b]
def request (q b : Int) := graph [] (arms q b)

def marks : TypeWrites :=
  [(⟨128,157⟩,.number),(⟨137,157⟩,.number),(⟨128,134⟩,.number),(⟨128,132⟩,.state)]

def firstWrites : TypeWrites := (⟨121,159⟩,.state) :: marks
def writes := returned 185 ++ firstWrites

variable {s : Schema} {h : Header} {st : St} {id : Nat} {src : Source} {q b : Int}

/-- Use the action's actual header. A local-only Operand cannot read
self. IntegerRun lets the record use the receiver proof from the guards.
The surrounding checker steps follow Recording.operand_step. -/
private theorem return_run {e : SExpr} {ps : TypeWrites} {n : Nat}
    (d lo hi : Nat) (run : Mixed.IntegerRun s h e ps [] n) (fuel : 6 * n ≤ d)
    (a : Slots s h id st ((⟨lo,hi⟩,.state) :: ps)) :
    (stepAt (d+8) (Witness.ret lo hi e) (.def_ id)).run st =
      .ok ((),save id (headerKey h) st ((⟨lo,hi⟩,.state) :: ps)) := by
  obtain ⟨fresh,ready⟩ := a.ready.cons
  obtain ⟨lit,negLit,child,_⟩ := run ⟨ready,by simp⟩ fuel (.inr rfl)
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
  have record : (exprAt (d+7) (Witness.ret lo hi e) (some (.def_ id))).run st =
      .ok ({ty := .def_ id},last) := by
    rw [exprAt, StateT.run_bind, inner, ok_bind]
    have no : needsCoerce (.def_ id) (.def_ id) = false := by
      rw [needsCoerce.eq_def, ite_eq_left (beq_self_eq_true _)]
    simp only [expectedV, Witness.ret, Expr.k, expectTy, compatible_self, no, coerce, V.negative,
      Bool.not_false, Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_get,
      pure_bind, Option.map_none, Option.getD_none, Bool.and_false, ite_self]
    split <;> first | rfl | split <;> first | rfl | split <;> rfl
  rw [stepAt]
  simp only [Witness.ret, Expr.k] at record ⊢
  rw [actionCallAt]
  simp only [Expr.k, StateT.run_bind, StateT.run_pure, pure_bind, record, ok_bind]
  rfl

private theorem shift_run (q : Int) (self : h.2.selfParam.isSome = true)
    (fields : s.fields = [("n",.int)]) : Mixed.IntegerRun s h (shift q) marks [] 3 :=
  Mixed.arithmetic ⟨128,157⟩ (.inl rfl) rfl
    (Mixed.group_info (.plain (.field .receiver ⟨128,132⟩ (Witness.ident "n" 133) ⟨128,134⟩))
      (by decide))
    (Mixed.group_info (.plain (.lit q ⟨137,157⟩)) (by decide))
    (Receiver.read_field _ _ _ rfl self fields) (Mixed.number q _)

private theorem step_run (q b : Int) (d : Nat) (a : Slots s h id st writes)
    (self : h.2.selfParam.isSome = true) :
    (stepAt (d+29) (arms q b) (.def_ id)).run st =
      .ok ((),save id (headerKey h) st writes) := by
  obtain ⟨before,after⟩ := a.pushScope.split
  have first : (stepBranchAt (d+28) (Witness.ret 121 159 (shift q)) (.def_ id)).run (inScope [] st) =
      .ok ((),save id (headerKey h) (inScope [] st) firstWrites) := by
    rw [stepBranchAt]
    exact return_run (d+19) 121 159 (shift_run q self a.fields) (by omega) before
  have second : (stepBranchAt (d+28) (result 185 b) (.def_ id)).run
      (save id (headerKey h) (inScope [] st) firstWrites) =
      .ok ((),save id (headerKey h) (inScope [] st) writes) := by
    rw [stepBranchAt]
    exact Recording.result_step (d+19) 185 b after
  rw [Recording.save_scope] at first
  rw [Recording.save_scope,Recording.save_scope] at second
  rw [stepAt]
  simp only [arms,choice,Expr.k]
  rw [arm_scope]
  unfold inScope at first second
  have empty (t : St) : (bindersAt (d+28) [] false).run t = .ok (([],[]),t) := by
    rw [bindersAt]
    simp only [List.forIn_nil,StateT.run_pure,pure_bind]
    rfl
  simp only [StateT.run_bind,empty,ok_bind,List.forIn_cons,List.forIn_nil,
    first,second,StateT.run_pure,pure_bind]
  rfl

theorem traversal (q b : Int) : Trace [] (arms q b) writes := by
  constructor
  · constructor <;> simp [writes,returned,firstWrites,marks,Mixed.Distinct,
      List.pairwise_cons,Syntax.Inside,Span.mk.injEq]
  · constructor <;> simp
  · intro s id st slots
    have step := step_run q b 99970 slots.pushScope rfl
    rw [Recording.save_scope] at step
    unfold inScope at step
    change (stepBlockAt (99970+30) (.mk [] (arms q b) ⟨112,233⟩) (.def_ id)).run st = _
    rw [stepBlockAt,arm_scope,List.forIn_nil,StateT.run_bind,StateT.run_pure,pure_bind,step]
    rfl
  · intro id st hits disp _
    have base := hits (⟨128,132⟩,.state) (by simp [writes,firstWrites,marks])
    apply Body.any
    intro e mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl
    · refine .ret _ _ rfl (hits _ (.tail _ (.tail _ (.head _))))
        (.op _ true (.field (Δ := Γ) (Witness.ident "n" 133) rfl rfl base) (.lit q ?_) ?_ ?_)
      all_goals apply disp; simp [Syntax.Inside,Expr.sp,Witness.field]
    · exact .ret _ _ rfl (hits _ (.head _)) (.lit b (disp _ (by unfold Syntax.Inside; decide)))

private theorem field_input {lo hi e t env}
    (fields : s.fields = [("n",.int)])
    (run : expr s true 15 env true (some .state) (Witness.ret lo hi e) = some t) :
    ∃ u, expr s true 14 env false (some .int) e = some u := by
  unfold Witness.ret at run
  rw [expr] at run
  simp only [record,Option.bind_eq_bind,Option.bind_eq_some_iff] at run
  obtain ⟨_,_,_,_,_,_,_,ok,_⟩ := run
  obtain ⟨_,hit⟩ := each_success ok _ (.head _)
  simp only [fields,Witness.ident,List.lookup_cons,beq_self_eq_true,
    Option.bind_some,Option.bind_eq_some_iff] at hit
  obtain ⟨i,read,_⟩ := hit
  exact ⟨i,read⟩

private theorem literal_fit {d env want i sp t}
    (run : expr s true d env false want (.mk (.int i) sp) = some t) : i64 i = true := by
  cases d with
  | zero => contradiction
  | succ d =>
    rw [expr] at run
    change (do guard (i64 i); return ⟨.int,leaf⟩ : Option Typed) = some t at run
    cases fit : i64 i
    · rw [fit] at run
      contradiction
    · rfl

theorem fits (v : Valid (request q b) "demo" src) : i64 q = true ∧ i64 b = true := by
  have fields := (Witness.select_methods (i := implementation [] (arms q b)) v).fields
  obtain ⟨_,run⟩ := step_input (ss := []) (tail := arms q b) v
  simp only [block,List.forIn_nil,pure,Option.bind_eq_bind,Option.bind_some,
    Option.bind_eq_some_iff] at run
  obtain ⟨_,hit,_⟩ := run
  unfold arms choice at hit
  rw [expr] at hit
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at hit
  obtain ⟨_,_,_,branches,_⟩ := hit
  obtain ⟨_,u,_⟩ := sized_member branches _ (.head _)
  obtain ⟨_,w,_⟩ := sized_member branches _ (.tail _ (.head _))
  simp only [Option.bind_eq_some_iff] at u w
  obtain ⟨_,left,_⟩ := u
  obtain ⟨_,right,_⟩ := w
  obtain ⟨_,sum⟩ := field_input fields left
  obtain ⟨_,_,_,_,_,operand,_⟩ := sum_input (.inl rfl) sum
  obtain ⟨_,lit⟩ := field_input fields right
  exact ⟨literal_fit operand,literal_fit lit⟩

def outputs (q b n : Int) : List Int × Bool :=
  if i64 (n+q) then ([n+q,b],false) else ([b],true)

private theorem emit {n lo hi e z} (fields : s.fields = [("n",.int)])
    (run : value s true 14 (receiver "n" n) (some .int) e = checked z) :
    action s true 15 (receiver "n" n) (Witness.ret lo hi e) =
      if i64 z then ([row "n" z],false) else ([],true) := by
  change (match buildRecord s (value s true 14) (receiver "n" n)
      [(Witness.ident "n" (lo+4),some e)] with
    | some (.state r) => ([r],false)
    | _ => ([],true)) = _
  simp only [buildRecord,fields,Witness.ident,List.mapM_cons,List.mapM_nil,
    List.lookup,beq_self_eq_true,Option.bind_eq_bind,Option.bind_some,pure]
  rw [run]
  unfold checked
  cases i64 z <;> rfl

theorem raw (v : Valid (request q b) "demo" src) (n : Int) :
    successors src (row "n" n) = ((outputs q b n).1.map (row "n"),(outputs q b n).2) := by
  obtain ⟨fq,fb⟩ := fits v
  have fields := (Witness.select_methods (i := implementation [] (arms q b)) v).fields
  rw [selected_execute (ss := []) (e := arms q b) v]
  have sum : value src.layout true 14 (receiver "n" n) (some .int) (shift q) = checked (n+q) := by
    simp only [shift,Witness.field,Witness.ident,value,receiver,row,List.lookup]
    simp only [List.lookup,beq_self_eq_true,Option.bind_eq_bind,Option.bind_some,pure,
      show (_root_.Surface.BinaryOp.add == .and) = false by rfl,
      Bool.false_and,Bool.false_eq_true,↓reduceIte,applyBinary,
      show checked q = some (.scalar (.int q)) by simp [checked,fq]]
  change combine (action src.layout true 15 (receiver "n" n) (Witness.ret 121 159 (shift q)))
    (combine (action src.layout true 15 (receiver "n" n) (result 185 b)) ([],false)) = _
  unfold result
  rw [emit fields sum,emit (z := b) fields rfl,ite_eq_left fb]
  unfold outputs
  split <;> rfl

/-- A nonzero translation cannot preserve a nonempty bounded set of
integers. Iterate symbolically, without a finite search hypothesis. -/
private theorem stationary {P : Int → Prop} (start : P 0)
    (step : ∀ n, P n → P (n+q)) (limit : ∀ n, P n → i64 n = true) : q = 0 := by
  have orbit (k : Nat) : P ((k : Int)*q) := by
    induction k with
    | zero => simpa using start
    | succ k ih =>
      rw [Int.natCast_succ,Int.add_mul,Int.one_mul]
      exact step _ ih
  have bound := limit _ (orbit 9223372036854775809)
  simp only [i64,Bool.and_eq_true,decide_eq_true_eq] at bound
  change -9223372036854775808 ≤ 9223372036854775809*q ∧
      9223372036854775809*q ≤ 9223372036854775807 at bound
  omega

/-- This is the source side of Trace.scalar_safety. A raw survivor
does not admit the failed expansion. Every clean step admits both rows. -/
private theorem source_safe (v : Valid (request q b) "demo" src) :
    (∀ r, sourceReach src r →
      predicate src.layout src.invariant r = some true ∧
      ∃ rows, expansion (successors src r) = some rows ∧ rows ≠ []) ↔
    q = 0 ∧ b < 2 := by
  obtain ⟨reset,_,_,pred⟩ := ScalarDemo.fixed (ss := []) (e := arms q b) v
  have zero : sourceReach src (row "n" 0) := by
    apply TypedTLA.Reachable.init
    rw [reset]
    exact ⟨⟨_,rfl,.head _⟩,(pred 0).1⟩
  constructor
  · intro safe
    have next (n : Int) (r : sourceReach src (row "n" n)) :
        i64 (n+q) = true ∧ sourceReach src (row "n" (n+q)) ∧ sourceReach src (row "n" b) := by
      have out := raw v n
      unfold outputs at out
      split at out
      · rename_i ok
        refine ⟨ok,.step r (.inl ?_),.step r (.inl ?_)⟩
        · rw [out]
          exact ⟨⟨_,rfl,.head _⟩,(pred _).1⟩
        · rw [out]
          exact ⟨⟨_,rfl,.tail _ (.head _)⟩,(pred _).1⟩
      · obtain ⟨_,_,done,_⟩ := safe _ r
        rw [out] at done
        contradiction
    have fixed : q = 0 := stationary (P := fun n =>
        sourceReach src (row "n" n) ∧ i64 n = true) ⟨zero,rfl⟩
      (fun n h => ⟨(next n h.1).2.1,(next n h.1).1⟩) (fun _ h => h.2)
    have inv := (safe _ (next 0 zero).2.2).1
    exact ⟨fixed,of_decide_eq_true (Option.some.inj ((pred b).2.symm.trans inv))⟩
  · rintro ⟨rfl,below⟩
    have fb := (fits v).2
    have closed (r) (reach : sourceReach src r) : ∃ n, r = row "n" n ∧ i64 n = true ∧ n < 2 := by
      induction reach with
      | init init =>
        obtain ⟨⟨_,done,mem⟩,_⟩ := init
        rw [reset] at done
        cases done
        exact ⟨0,List.mem_singleton.mp mem,rfl,by decide⟩
      | step _ edge ih =>
        rcases edge with ⟨⟨_,done,mem⟩,_⟩ | rfl
        · obtain ⟨n,rfl,fit,ok⟩ := ih
          rw [raw v] at done
          simp only [outputs,Int.add_zero,fit,↓reduceIte] at done
          cases done
          rcases List.mem_cons.mp mem with rfl | last
          · exact ⟨n,rfl,fit,ok⟩
          · exact ⟨b,List.mem_singleton.mp last,fb,below⟩
        · exact ih
    intro r reach
    obtain ⟨n,rfl,fit,ok⟩ := closed r reach
    rw [(pred n).2,decide_eq_true ok,raw v]
    simp only [outputs,Int.add_zero,fit,↓reduceIte]
    exact ⟨True.intro,_,rfl,by simp⟩

/-- Actual accepted model, ordered successful candidates and error
flag at every input, and the exact condition for constrained safety. -/
theorem safety (v : Valid (request q b) "demo" src) :
    ∃ t, Corresponds (request q b) src writes t ∧ t.model.M.GlobalC ∧
      ReachTransport src t.model.M ∧
      (∀ n, t.model.M.evA (targetEnv n) t.model.M.next =
        ((outputs q b n).1.map TypedTLA.Val.int,(outputs q b n).2)) ∧
      (SafeC t.model.M ↔ q = 0 ∧ b < 2) := by
  obtain ⟨t,c,global,paths,iff⟩ := (traversal q b).scalar_safety v
  exact ⟨t,c,global,paths,fun n => c.outcome (raw v n),iff.symm.trans (source_safe v)⟩

open SpockIR (i64min)

/-- Both reset lists are complete and satisfy the invariant. Reading
the reached state distinguishes the safe duplicate from underflow. -/
theorem control :
    (∃ src t, Valid (request 0 1) "demo" src ∧ Corresponds (request 0 1) src writes t ∧
      t.model.M.evA (targetEnv 1) t.model.M.next = ([.int 1,.int 1],false) ∧ SafeC t.model.M) ∧
    (∃ src t, Valid (request i64min 1) "demo" src ∧
      Corresponds (request i64min 1) src writes t ∧
      successors src (row "n" 0) = ([row "n" i64min,row "n" 1],false) ∧
      sourceReach src (row "n" i64min) ∧
      successors src (row "n" i64min) = ([row "n" 1],true) ∧
      t.model.M.evA (targetEnv i64min) t.model.M.next = ([.int 1],true) ∧ ¬ SafeC t.model.M) := by
  constructor
  · have start : observed (request 0 1) 0 ([row "n" 0,row "n" 1],false) := by
      rw [observed_iff]
      decide +kernel
    obtain ⟨src,v,_⟩ := start
    obtain ⟨t,c,_,_,out,iff⟩ := safety v
    exact ⟨src,t,v,c,out 1,iff.mpr ⟨rfl,by decide⟩⟩
  · have start : observed (request i64min 1) 0 ([row "n" i64min,row "n" 1],false) := by
      rw [observed_iff]
      decide +kernel
    obtain ⟨src,v,first⟩ := start
    obtain ⟨t,c,_,_,out,iff⟩ := safety v
    obtain ⟨reset,_,_,pred⟩ := ScalarDemo.fixed (ss := []) (e := arms i64min 1) v
    refine ⟨src,t,v,c,first,?_,raw v i64min,out i64min,fun h => (by decide : i64min ≠ 0) (iff.mp h).1⟩
    have zero : sourceReach src (row "n" 0) := by
      apply TypedTLA.Reachable.init
      rw [reset]
      exact ⟨⟨_,rfl,.head _⟩,(pred 0).1⟩
    refine .step zero (.inl ?_)
    rw [first]
    exact ⟨⟨_,rfl,.head _⟩,(pred _).1⟩

end Pipeline.Surface.Tr.Fragment.Preservation.Cases.ReceiverSafety
