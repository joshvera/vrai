import Pipeline.Surface.Tr.Preservation.DirectSafety

/-! # Experimental #249, direct scalar steps with a receiver

Each arm returns either a signed literal or self.n plus a signed
literal. A successful reset expansion alone cannot prove this family
safe. Flat handles lists at arbitrary valid sites, including the two
fixed ArmOrder layouts.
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

/-- Moving an arm moves its record and all its child spans. -/
inductive ArmOrder where
  | shiftFirst
  | literalFirst

def ArmOrder.pair {α : Type} (o : ArmOrder) (shifted literal : α) :=
  match o with
  | .shiftFirst => [shifted,literal]
  | .literalFirst => [literal,shifted]

def ArmOrder.base : ArmOrder → Nat
  | .shiftFirst => 121
  | .literalFirst => 185

def ArmOrder.sibling : ArmOrder → Nat
  | .shiftFirst => 185
  | .literalFirst => 121

def shiftAt (p : Nat) (q : Int) : SExpr :=
  .mk (.binary .add (Witness.field (p+7)) (.mk (.int q) ⟨p+16,p+36⟩)) ⟨p+7,p+36⟩

def shifted (p : Nat) (q : Int) := Witness.ret p (p+38) (shiftAt p q)

def shiftMarks (p : Nat) : TypeWrites :=
  [(⟨p+7,p+36⟩,.number),(⟨p+16,p+36⟩,.number),(⟨p+7,p+13⟩,.number),(⟨p+7,p+11⟩,.state)]

def shiftedWrites (p : Nat) : TypeWrites := (⟨p,p+38⟩,.state) :: shiftMarks p

def ArmOrder.steps (o : ArmOrder) (q b : Int) :=
  o.pair (shifted o.base q) (result o.sibling b)

def ArmOrder.graphOf (o : ArmOrder) (q b : Int) := graph [] (choice (o.steps q b))

/-- Checker writes are stored in reverse visit order. -/
def ArmOrder.recordings : ArmOrder → TypeWrites
  | .shiftFirst => returned 185 ++ shiftedWrites 121
  | .literalFirst => shiftedWrites 185 ++ returned 121

variable {o : ArmOrder}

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

private theorem shift_run (p : Nat) (q : Int) (self : h.2.selfParam.isSome = true)
    (fields : s.fields = [("n",.int)]) : Mixed.IntegerRun s h (shiftAt p q) (shiftMarks p) [] 3 :=
  Mixed.arithmetic ⟨p+7,p+36⟩ (.inl rfl) rfl
    (Mixed.group_info (.plain (.field .receiver ⟨p+7,p+11⟩ (Witness.ident "n" (p+12)) ⟨p+7,p+13⟩))
      (by decide))
    (Mixed.group_info (.plain (.lit q ⟨p+16,p+36⟩)) (by decide))
    (Receiver.read_field _ _ _ rfl self fields) (Mixed.number q _)

private def BranchRun (e : SExpr) (ps : TypeWrites) : Prop :=
  ∀ {s h id st} (d : Nat), Slots s h id st ps → h.2.selfParam.isSome = true →
    (stepBranchAt (d+28) e (.def_ id)).run st = .ok ((),save id (headerKey h) st ps)

private theorem shifted_run (p : Nat) (q : Int) : BranchRun (shifted p q) (shiftedWrites p) := by
  intro s h id st d a self
  rw [stepBranchAt]
  exact return_run (d+19) p (p+38) (shift_run p q self a.fields) (by omega) a

private theorem literal_run (p : Nat) (b : Int) : BranchRun (result p b) (returned p) := by
  intro s h id st d a _
  rw [stepBranchAt]
  exact Recording.result_step (d+19) p b a

private theorem step_run {x y ps qs} (left : BranchRun x ps) (right : BranchRun y qs)
    (d : Nat) (a : Slots s h id st (qs ++ ps)) (self : h.2.selfParam.isSome = true) :
    (stepAt (d+29) (choice [x,y]) (.def_ id)).run st =
      .ok ((),save id (headerKey h) st (qs ++ ps)) := by
  obtain ⟨before,after⟩ := a.pushScope.split
  have first := left d before self
  have second := right d after self
  rw [Recording.save_scope] at first
  rw [Recording.save_scope,Recording.save_scope] at second
  rw [stepAt]
  simp only [choice,Expr.k]
  rw [arm_scope]
  unfold inScope at first second
  have empty (t : St) : (bindersAt (d+28) [] false).run t = .ok (([],[]),t) := by
    rw [bindersAt]
    simp only [List.forIn_nil,StateT.run_pure,pure_bind]
    rfl
  simp only [StateT.run_bind,empty,ok_bind,List.forIn_cons,List.forIn_nil,
    first,second,StateT.run_pure,pure_bind]
  simp only [Mixed.save,List.foldr_append]
  rfl

theorem ArmOrder.traversal (o : ArmOrder) (q b : Int) :
    Trace [] (choice (o.steps q b)) o.recordings := by
  constructor
  · cases o <;> constructor <;> simp [recordings,returned,shiftedWrites,shiftMarks,
      Mixed.Distinct,List.pairwise_cons,Syntax.Inside,Span.mk.injEq]
  · constructor <;> simp
  · intro s id st slots
    let h := stepHeader [] (choice (o.steps q b))
    have step : (stepAt (99970+29) (choice (o.steps q b)) (.def_ id)).run (inScope [] st) =
        .ok ((),save id (headerKey h) (inScope [] st) o.recordings) := by
      cases o with
      | shiftFirst => exact step_run (shifted_run 121 q) (literal_run 185 b) 99970 slots.pushScope rfl
      | literalFirst => exact step_run (literal_run 121 b) (shifted_run 185 q) 99970 slots.pushScope rfl
    rw [Recording.save_scope] at step
    unfold inScope at step
    change (stepBlockAt (99970+30) (.mk [] (choice (o.steps q b)) ⟨112,233⟩) (.def_ id)).run st = _
    rw [stepBlockAt,arm_scope,List.forIn_nil,StateT.run_bind,StateT.run_pure,pure_bind,step]
    rfl
  · intro id st hits disp _
    have read : Mixed.Reads id (Capture.stepCx st) (shiftedWrites o.base) ∧
        Mixed.Reads id (Capture.stepCx st) (returned o.sibling) := by
      cases o with
      | shiftFirst => exact (List.forall_mem_append.mp hits).symm
      | literalFirst => exact List.forall_mem_append.mp hits
    apply Body.any
    intro e mem
    have either : e = shifted o.base q ∨ e = result o.sibling b := by
      cases o <;> simpa [steps,pair,or_comm] using mem
    rcases either with rfl | rfl
    · have baseHit := read.1 _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
      refine .ret _ _ rfl (read.1 _ (.head _))
        (.op _ true (.field (Δ := Γ) (Witness.ident "n" (o.base+12)) rfl rfl baseHit)
          (.lit q ?_) ?_ ?_)
      all_goals apply disp; cases o <;> simp [Syntax.Inside,Expr.sp,Witness.field,base]
    · refine .ret _ _ rfl (read.2 _ (.head _)) (.lit b (disp _ ?_))
      cases o <;> simp [Syntax.Inside,sibling]

theorem traversal (q b : Int) : Trace [] (arms q b) writes :=
  ArmOrder.shiftFirst.traversal q b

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

theorem ArmOrder.fits (v : Valid (o.graphOf q b) "demo" src) : i64 q = true ∧ i64 b = true := by
  have fields := (Witness.select_methods (i := implementation [] (choice (o.steps q b))) v).fields
  obtain ⟨_,run⟩ := step_input (ss := []) (tail := choice (o.steps q b)) v
  simp only [block,List.forIn_nil,pure,Option.bind_eq_bind,Option.bind_some,
    Option.bind_eq_some_iff] at run
  obtain ⟨_,hit,_⟩ := run
  unfold choice at hit
  rw [expr] at hit
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at hit
  obtain ⟨_,_,_,branches,_⟩ := hit
  obtain ⟨_,u,_⟩ := sized_member branches (shifted o.base q) (by cases o <;> simp [steps,pair])
  obtain ⟨_,w,_⟩ := sized_member branches (result o.sibling b) (by cases o <;> simp [steps,pair])
  simp only [Option.bind_eq_some_iff] at u w
  obtain ⟨_,left,_⟩ := u
  obtain ⟨_,right,_⟩ := w
  obtain ⟨_,sum⟩ := field_input fields left
  obtain ⟨_,_,_,_,_,operand,_⟩ := sum_input (.inl rfl) sum
  obtain ⟨_,lit⟩ := field_input fields right
  exact ⟨literal_fit operand,literal_fit lit⟩

theorem fits (v : Valid (request q b) "demo" src) : i64 q = true ∧ i64 b = true :=
  ArmOrder.fits (o := .shiftFirst) v

def ArmOrder.outputs (o : ArmOrder) (q b n : Int) : List Int × Bool :=
  if i64 (n+q) then (o.pair (n+q) b,false) else ([b],true)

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

private theorem shift_value (n : Int) (p : Nat) (fq : i64 q = true) :
    value s true 14 (receiver "n" n) (some .int) (shiftAt p q) =
      checked (n+q) := by
  simp only [shiftAt,Witness.field,Witness.ident,value,receiver,row,List.lookup]
  simp only [List.lookup,beq_self_eq_true,Option.bind_eq_bind,Option.bind_some,pure,
      show (_root_.Surface.BinaryOp.add == .and) = false by rfl,
      Bool.false_and,Bool.false_eq_true,↓reduceIte,applyBinary,
      show checked q = some (.scalar (.int q)) by simp [checked,fq]]

/-- Evaluate both source arms before combining them. A failed shift
occupies its own position even though it contributes no record. -/
theorem ArmOrder.parts (v : Valid (o.graphOf q b) "demo" src) (n : Int) :
    (o.steps q b).map (action src.layout true 15 (receiver "n" n)) =
      (o.pair (n+q) b).map Order.raw := by
  have fq := (ArmOrder.fits v).1
  have fields := (Witness.select_methods (i := implementation [] (choice (o.steps q b))) v).fields
  have sum := shift_value (s := src.layout) n o.base fq
  have lit : value src.layout true 14 (receiver "n" n) (some .int)
      (.mk (.int b) ⟨o.sibling+7,o.sibling+8⟩) = checked b := rfl
  cases o <;> simp only [steps,pair,List.map_cons,List.map_nil,shifted,result,
    emit fields sum,emit fields lit,Order.raw]

theorem ArmOrder.raw (v : Valid (o.graphOf q b) "demo" src) (n : Int) :
    successors src (row "n" n) = ((o.outputs q b n).1.map (row "n"),(o.outputs q b n).2) := by
  have fb := (ArmOrder.fits v).2
  rw [selected_execute (ss := []) (e := choice (o.steps q b)) v]
  have eq := congrArg (List.foldr combine ([],false)) (ArmOrder.parts v n)
  rw [List.foldr_map] at eq
  refine eq.trans ?_
  cases o <;> simp only [pair,List.map_cons,List.map_nil,Order.raw,fb,↓reduceIte,outputs]
    <;> cases i64 (n+q) <;> rfl

theorem raw (v : Valid (request q b) "demo" src) (n : Int) :
    successors src (row "n" n) = ((outputs q b n).1.map (row "n"),(outputs q b n).2) :=
  ArmOrder.raw (o := .shiftFirst) v n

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

open TypedTLA

/-- Use each arm's preservation proof before the aggregate loses the
index of an error. This also works for a direct receiver return, where
the closed-label scan has no result. -/
private theorem branch_results {cx} {es : List SExpr} (layout : Layout s id cx "n")
    (forms : ∀ a ∈ es, Body id "n" cx Γ 15 998 [] a) :
    ∃ ts : List Step, es.mapM (stepTr Γ cx 997) = .ok ts ∧
      ∀ {ρ η}, RelatedEnv "n" cx ρ η → ∀ is : List Int,
        es.map (action s true 15 ρ) = is.map Order.raw →
        (Ta.branches ts).val.map (evalActionM elabCfg η) = is.map Order.typed := by
  induction es with
  | nil =>
    refine ⟨[],rfl,?_⟩
    rintro _ _ _ (_|_) h
    · rfl
    · contradiction
  | cons a rest ih =>
    obtain ⟨t,first,h⟩ := (forms a (.head _)).preserves layout
    obtain ⟨ts,later,hs⟩ := ih (fun b mem => forms b (.tail _ mem))
    unfold blockTr at first
    rw [trBlockA.eq_def] at first
    refine ⟨t :: ts,?_,?_⟩
    · rw [List.mapM_cons,show stepTr Γ cx 997 a = .ok t from first,later]; rfl
    intro ρ η env is labels
    cases is with
    | nil => contradiction
    | cons i tail =>
      obtain ⟨head,more⟩ := List.cons.inj labels
      have same := h env
      change Same "n" (action s true 15 ρ a) _ at same
      rw [head] at same
      have one : evalActionM elabCfg η t.a = Order.typed i := by
        obtain ⟨xs,rows,vals,err⟩ := same
        unfold Order.raw at rows err
        unfold Order.typed
        cases fit : i64 i <;> simp [fit] at rows err ⊢
        · subst xs
          exact Prod.ext vals err
        · cases xs with
          | nil => contradiction
          | cons x l =>
            simp [row] at rows
            obtain ⟨rfl,rfl⟩ := rows
            exact Prod.ext vals err
      simp only [Ta.branches,List.map_cons,one,hs env tail more]

private theorem retained_parts {t : TFull} {es ps} {labels : Int → List Int}
    (v : Valid (graph [] (choice es)) "demo" src)
    (trace : Trace [] (choice es) ps)
    (out : ∀ n, es.map (action src.layout true 15 (receiver "n" n)) = (labels n).map Order.raw)
    (c : Corresponds (graph [] (choice es)) src ps t) :
    ∃ as, t.model.M.next = .any as ∧ ∀ n : Int,
      as.map (t.model.M.evA (targetEnv n)) = (labels n).map Order.typed := by
  obtain ⟨last,id,front,_,layout,reads,_,_,_,dispatch,locals,_⟩ := trace.front v
  obtain ⟨other,_,run,_,_,_,_,_,_,kept,ty,_⟩ := c
  obtain rfl := Except.ok.inj (front.symm.trans run)
  have sel := Witness.select_methods (i := implementation [] (choice es)) v
  have l : Layout src.layout id (Capture.stepCx last) "n" := by
    refine ⟨sel.fields,⟨layout.plain,?_⟩,rfl⟩
    rw [sel.state]
    exact layout.slot
  have forms : ∀ a ∈ es, Body id "n" (Capture.stepCx last) Γ 15 998 [] a := by
    cases trace.form reads.1 dispatch locals with | any _ _ hs => exact hs
  obtain ⟨ts,tr,parts⟩ := branch_results l forms
  have built : stepActOf last .int src.next.resolved Γ true = .ok (Ta.any ts) := by
    have decl := next_decl (ss := []) (e := choice es) v
    rw [selected_block (st := last) (i := implementation [] (choice es))
      (ss := []) (e := choice es) (sp := ⟨112,233⟩) v (by rw [decl]; rfl)
      (by rw [decl]) layout.plain.effects]
    unfold blockTr choice
    rw [trBlockA.eq_def]
    simp only [trA.eq_def,trAny.eq_def]
    unfold stepTr at tr
    rw [tr]
    rfl
  obtain ⟨a,next,p,r,_,hit,_,_,model,_⟩ := kept
  generalize t.model.S = S at ty a next p r hit model
  subst S
  obtain rfl := Except.ok.inj (hit.symm.trans built)
  rw [model]
  exact ⟨_,rfl,fun n => parts (RelatedEnv.start "n" n last) _ (out n)⟩

namespace Flat
open LocalTail ChoiceList

/-- A description of existing return syntax. The position is the start
of the record. No placement, arity or integer checks are bundled in. -/
inductive Arm where
  | lit (pos : Nat) (b : Int)
  | shift (pos : Nat) (q : Int)

def Arm.code : Arm → SExpr
  | .lit p b => result p b
  | .shift p q => shifted p q

def Arm.marks : Arm → TypeWrites
  | .lit p _ => returned p
  | .shift p _ => shiftedWrites p

def Arm.literal : Arm → Int
  | .lit _ b => b
  | .shift _ q => q

def Arm.atState (n : Int) : Arm → Int
  | .lit _ b => b
  | .shift _ q => n+q

def modelOf (xs : List Arm) := graph [] (choice (xs.map Arm.code))

def recordings : List Arm → TypeWrites
  | [] => []
  | a :: xs => recordings xs ++ a.marks

variable {xs : List Arm} {lo : Nat}

private theorem placed (ranges : OrderedIn ⟨114,230⟩ lo (xs.map Arm.code)) :
    Fits ⟨lo,230⟩ ⟨recordings xs,[]⟩ := by
  induction xs generalizing lo with
  | nil => exact ⟨⟨by simp [recordings],by simp [recordings,Mixed.Distinct]⟩,
      by simp [Mixed.LocalRange]⟩
  | cons a xs ih =>
    obtain ⟨_,site,room,next⟩ := ranges.cons
    have first : Fits a.code.sp ⟨a.marks,[]⟩ := by
      cases a <;> constructor <;> constructor <;>
        simp [Arm.code,Arm.marks,shifted,shiftedWrites,shiftMarks,result,returned,
          Witness.ret,Expr.sp,Syntax.Inside,Mixed.Distinct,List.pairwise_cons,Span.mk.injEq]
    exact first.concat (ih next) site
      ⟨Nat.le_trans site.1 (Nat.le_of_lt site.2.1),room,Nat.le_refl _⟩ (Nat.le_refl _)

/-- Siblings reuse the checker budget and see the previous recordings.
The root step header supplies the mandatory receiver. -/
private theorem visit (slots : Slots s h id st (recordings xs))
    (self : h.2.selfParam.isSome = true) :
    (visitAt 99968 id (xs.map Arm.code)).run st =
      .ok ((),save id (headerKey h) st (recordings xs)) := by
  induction xs generalizing st with
  | nil => simp only [List.map_nil,visitAt,List.forIn_nil,Check.M]; rfl
  | cons a xs ih =>
    obtain ⟨before,after⟩ := Slots.split (ps := a.marks) (qs := recordings xs) slots
    have run : BranchRun a.code a.marks := by
      cases a with
      | lit p b => exact literal_run p b
      | shift p q => exact shifted_run p q
    have head := run 99970 before self
    have tail := ih after
    unfold visitAt at tail ⊢
    simp only [List.map_cons,List.forIn_cons,StateT.run_bind,head,ok_bind]
    simp only [recordings,Mixed.save,List.foldr_append] at tail ⊢
    exact tail

private theorem forms (ranges : OrderedIn ⟨114,230⟩ lo (xs.map Arm.code))
    (left : 115 ≤ lo) (hits : Mixed.Reads id (Capture.stepCx st) (recordings xs))
    (disp : Dispatch st) :
    ∀ e ∈ xs.map Arm.code, Body id "n" (Capture.stepCx st) Γ 15 998 [] e := by
  induction xs generalizing lo with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨_,site,room,next⟩ := ranges.cons
    rw [recordings] at hits
    obtain ⟨later,earlier⟩ := List.forall_mem_append.mp hits
    intro e mem
    rcases List.mem_cons.mp mem with rfl | m
    · have low := Nat.le_trans left site.1
      cases a with
      | lit p b =>
        change 115 ≤ p at low
        change p+10 < 230 at room
        refine .ret _ _ rfl (earlier _ (.head _)) (.lit b (disp _ ?_))
        unfold Syntax.Inside; dsimp; omega
      | shift p q =>
        change 115 ≤ p at low
        change p+38 < 230 at room
        have baseHit := earlier _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
        refine .ret _ _ rfl (earlier _ (.head _))
          (.op _ true (.field (Δ := Γ) (Witness.ident "n" (p+12)) rfl rfl baseHit)
            (.lit q ?_) ?_ ?_)
        all_goals apply disp; simp [Syntax.Inside,Expr.sp,Witness.field] <;> omega
    · exact ih next (Nat.le_trans left (Nat.le_trans site.1 (Nat.le_of_lt site.2.1))) later e m

theorem traversal (v : Valid (modelOf xs) "demo" src) :
    Trace [] (choice (xs.map Arm.code)) (recordings xs) := by
  let es := xs.map Arm.code
  have located := (header_ranges v.2.1 (f := Witness.fileOf (implementation [] (choice es))) rfl).1
    (stepHeader [] (choice es)) (.tail _ (.head _))
  have ranges := choice_ranges (p := ⟨114,230⟩) (es := es)
    (located.tail (stmts := []) (b := ⟨112,233⟩) rfl)
  have fit := Sequential.widen (outer := ⟨89,233⟩) (placed ranges) (by unfold Syntax.Inside; decide)
  refine ⟨fit.1,fit.2,?_,?_⟩
  · intro s id st slots
    have run := visit slots.pushScope.pushScope rfl
    rw [Recording.save_scope] at run
    have inner : (stepAt 99999 (choice es) (.def_ id)).run (inScope [] st) =
        .ok ((),save id (headerKey (stepHeader [] (choice es))) (inScope [] st) (recordings xs)) := by
      have empty (t : St) : (bindersAt 99998 [] false).run t = .ok (([],[]),t) := by
        rw [bindersAt]
        simp only [List.forIn_nil,StateT.run_pure,pure_bind]
        rfl
      rw [stepAt]
      simp only [choice,Expr.k]
      rw [arm_scope]
      unfold visitAt at run
      unfold inScope at run ⊢
      simp only [StateT.run_bind] at run
      simp only [StateT.run_bind,empty,ok_bind]
      rw [run]
      rfl
    rw [Recording.save_scope] at inner
    unfold inScope at inner
    change (stepBlockAt 100000 (.mk [] (choice es) ⟨112,233⟩) (.def_ id)).run st = _
    rw [stepBlockAt,arm_scope,List.forIn_nil,StateT.run_bind,StateT.run_pure,pure_bind,inner]
    rfl
  · intro id st hits disp _
    exact .any _ es (forms ranges (by decide) hits disp)

/-- Recover the actual arity and every signed input from the bounded
source check, including literals in arms whose sum will overflow. -/
theorem fits (v : Valid (modelOf xs) "demo" src) :
    1 ≤ xs.length ∧ xs.length ≤ 8 ∧ ∀ a ∈ xs, i64 a.literal = true := by
  have fields := (Witness.select_methods (i := implementation [] (choice (xs.map Arm.code))) v).fields
  obtain ⟨_,_,run,size⟩ := step_depth (ss := []) (e := choice (xs.map Arm.code)) v
  simp only [block,List.forIn_nil,pure,Option.bind_eq_bind,Option.bind_some,
    Option.bind_eq_some_iff,Option.some.injEq] at run
  obtain ⟨t,arms,rfl⟩ := run
  have child := child_depth (x := t.size) (.head [])
  change (node [t.size]).depth + 3 ≤ 16 at size
  obtain ⟨pos,cap,each⟩ := choice_children (p := ⟨114,230⟩) (es := xs.map Arm.code) (r := 0)
    arms (by omega)
  rw [List.length_map] at pos cap
  refine ⟨pos,cap,?_⟩
  intro a mem
  obtain ⟨_,read,_⟩ := each _ (List.mem_map_of_mem (f := Arm.code) mem)
  cases a with
  | lit p b =>
    obtain ⟨_,lit⟩ := field_input fields read
    exact literal_fit lit
  | shift p q =>
    obtain ⟨_,sum⟩ := field_input fields read
    obtain ⟨_,_,_,_,_,operand,_⟩ := sum_input (.inl rfl) sum
    exact literal_fit operand

def labels (xs : List Arm) (n : Int) := xs.map (Arm.atState n)

theorem parts (v : Valid (modelOf xs) "demo" src) (n : Int) :
    (xs.map Arm.code).map (action src.layout true 15 (receiver "n" n)) =
      (labels xs n).map Order.raw := by
  have fields := (Witness.select_methods (i := implementation [] (choice (xs.map Arm.code))) v).fields
  unfold labels
  rw [List.map_map,List.map_map]
  apply List.map_congr_left
  intro a mem
  have fit := (fits v).2.2 a mem
  cases a with
  | lit p b =>
    have lit : value src.layout true 14 (receiver "n" n) (some .int)
        (.mk (.int b) ⟨p+7,p+8⟩) = checked b := rfl
    exact emit (lo := p) (hi := p+10) fields lit
  | shift p q =>
    change i64 q = true at fit
    exact emit (lo := p) (hi := p+38) fields (shift_value n p fit)

def outputs (xs : List Arm) (n : Int) :=
  ((labels xs n).filter i64,(labels xs n).any fun i => !i64 i)

private theorem collect (ns : List Int) :
    (ns.map Order.raw).foldr combine ([],false) =
      ((ns.filter i64).map (row "n"),ns.any fun i => !i64 i) := by
  induction ns with
  | nil => rfl
  | cons i ns ih =>
    cases fit : i64 i <;>
      simp [List.foldr_cons,ih,Order.raw,fit,combine]

theorem raw (v : Valid (modelOf xs) "demo" src) (n : Int) :
    successors src (row "n" n) = ((outputs xs n).1.map (row "n"),(outputs xs n).2) := by
  rw [selected_execute (ss := []) (e := choice (xs.map Arm.code)) v]
  have eq := congrArg (List.foldr combine ([],false)) (parts v n)
  rw [collect,List.foldr_map] at eq
  exact eq

private theorem complete {n : Int} {rows} (v : Valid (modelOf xs) "demo" src) :
    expansion (successors src (row "n" n)) = some rows ↔
      (∀ a ∈ xs, i64 (a.atState n) = true) ∧ rows = (labels xs n).map (row "n") := by
  rw [raw v]
  have clean : ((labels xs n).any fun i => !i64 i) = false ↔
      ∀ a ∈ xs, i64 (a.atState n) = true := by simp [List.any_eq_false,labels]
  unfold expansion outputs
  dsimp only
  cases err : (labels xs n).any (fun i => !i64 i) with
  | true => simp [← clean,err]
  | false =>
    have all := clean.mp err
    have same : (labels xs n).filter i64 = labels xs n := by
      apply List.filter_eq_self.mpr
      simpa [labels] using all
    rw [same]
    exact ⟨fun h => ⟨all,(Option.some.inj h).symm⟩,fun h => congrArg some h.2.symm⟩

def Arm.safe : Arm → Prop
  | .lit _ b => b < 2
  | .shift _ q => q = 0

/-- Each present shift must preserve a bounded orbit from reset.
A dirty expansion cannot be used to add even its successful siblings. -/
private theorem source_safe (v : Valid (modelOf xs) "demo" src) :
    (∀ r, sourceReach src r →
      predicate src.layout src.invariant r = some true ∧
      ∃ rows, expansion (successors src r) = some rows ∧ rows ≠ []) ↔
    ∀ a ∈ xs, a.safe := by
  obtain ⟨reset,_,_,pred⟩ := ScalarDemo.fixed (ss := []) (e := choice (xs.map Arm.code)) v
  have zero : sourceReach src (row "n" 0) := by
    apply Reachable.init
    rw [reset]
    exact ⟨⟨_,rfl,.head _⟩,(pred 0).1⟩
  constructor
  · intro safe a mem
    have next (n : Int) (r : sourceReach src (row "n" n)) :
        sourceReach src (row "n" (a.atState n)) ∧ i64 (a.atState n) = true := by
      obtain ⟨_,rows,done,_⟩ := safe _ r
      obtain ⟨all,rfl⟩ := (complete v).mp done
      refine ⟨.step r (.inl ⟨⟨_,done,?_⟩,(pred _).1⟩),all a mem⟩
      exact List.mem_map_of_mem (List.mem_map_of_mem mem)
    cases a with
    | lit p b =>
      have inv := (safe _ (next 0 zero).1).1
      change b < 2
      exact of_decide_eq_true (Option.some.inj ((pred b).2.symm.trans inv))
    | shift p q =>
      exact stationary (q := q) (P := fun n => sourceReach src (row "n" n) ∧ i64 n = true)
        ⟨zero,rfl⟩ (fun n h => next n h.1) (fun _ h => h.2)
  · intro good
    obtain ⟨pos,_,bounds⟩ := fits v
    have step {n} (fit : i64 n = true) (ok : n < 2) (a : Arm) (mem : a ∈ xs) :
        i64 (a.atState n) = true ∧ a.atState n < 2 := by
      have h := good a mem
      cases a with
      | lit p b => exact ⟨bounds _ mem,h⟩
      | shift p q =>
        change q = 0 at h
        subst q
        simpa only [Arm.atState,Int.add_zero] using And.intro fit ok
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
          obtain ⟨_,rfl⟩ := (complete v).mp done
          obtain ⟨i,hit,rfl⟩ := List.mem_map.mp mem
          obtain ⟨a,inside,rfl⟩ := List.mem_map.mp hit
          exact ⟨_,rfl,step fit ok a inside⟩
        · exact ih
    intro r reach
    obtain ⟨n,rfl,fit,ok⟩ := closed r reach
    rw [(pred n).2,decide_eq_true ok]
    refine ⟨rfl,_,(complete v).mpr ⟨fun a m => (step fit ok a m).1,rfl⟩,?_⟩
    simpa [labels] using List.ne_nil_of_length_pos pos

/-- No supplied trace, layout, arity or bounds. Each failed addition
keeps its position before aggregation, even with duplicate siblings. -/
theorem safety (v : Valid (modelOf xs) "demo" src) :
    ∃ t, Corresponds (modelOf xs) src (recordings xs) t ∧ t.model.M.GlobalC ∧
      ReachTransport src t.model.M ∧
      (∀ n, t.model.M.evA (targetEnv n) t.model.M.next =
        ((outputs xs n).1.map Val.int,(outputs xs n).2)) ∧
      (∃ as, t.model.M.next = .any as ∧ ∀ n : Int,
        as.map (t.model.M.evA (targetEnv n)) = (labels xs n).map Order.typed) ∧
      (SafeC t.model.M ↔ ∀ a ∈ xs, a.safe) := by
  have trace := traversal v
  obtain ⟨t,c,global,paths,iff⟩ := trace.scalar_safety v
  exact ⟨t,c,global,paths,fun n => c.outcome (raw v n),
    retained_parts (labels := labels xs) v trace (parts v) c,iff.symm.trans (source_safe v)⟩

open SpockIR (i64min)

def middle (q : Int) : List Arm := [.lit 115 1,.shift 125 q,.lit 163 1]

/-- A clean first step reaches the lower limit. The next step has
two identical survivors around an error and admits neither edge. -/
theorem control :
    ∃ src t as, Valid (modelOf (middle i64min)) "demo" src ∧
      Corresponds (modelOf (middle i64min)) src (recordings (middle i64min)) t ∧
      sourceReach src (row "n" i64min) ∧
      successors src (row "n" i64min) = ([row "n" 1,row "n" 1],true) ∧
      expansion (successors src (row "n" i64min)) = none ∧
      t.model.M.next = .any as ∧
      as.map (t.model.M.evA (targetEnv i64min)) =
        [([.int 1],false),([],true),([.int 1],false)] ∧
      t.model.M.evA (targetEnv i64min) t.model.M.next = ([.int 1,.int 1],true) ∧
      ¬ SafeC t.model.M := by
  have start : observed (modelOf (middle i64min)) 0
      ([row "n" 1,row "n" i64min,row "n" 1],false) := by
    rw [observed_iff]
    decide +kernel
  obtain ⟨src,v,first⟩ := start
  obtain ⟨t,c,_,_,out,⟨as,actual,each⟩,iff⟩ := safety v
  obtain ⟨reset,_,_,pred⟩ := ScalarDemo.fixed (ss := []) (e := choice ((middle i64min).map Arm.code)) v
  refine ⟨src,t,as,v,c,?_,raw v i64min,?_,actual,each i64min,out i64min,?_⟩
  · have zero : sourceReach src (row "n" 0) := by
      apply Reachable.init
      rw [reset]
      exact ⟨⟨_,rfl,.head _⟩,(pred 0).1⟩
    refine .step zero (.inl ?_)
    rw [first]
    exact ⟨⟨_,rfl,.tail _ (.head _)⟩,(pred _).1⟩
  · rw [raw v]
    rfl
  · exact fun h => (by decide : i64min ≠ 0) (iff.mp h _ (.tail _ (.head _)))

end Flat

/-- Both legal orders retain the specified recordings and the position
of each success or error in the accepted action. Only the combined
result forgets which arm failed. -/
theorem ArmOrder.safety (v : Valid (o.graphOf q b) "demo" src) :
    ∃ t, Corresponds (o.graphOf q b) src o.recordings t ∧ t.model.M.GlobalC ∧
      ReachTransport src t.model.M ∧
      (∀ n, t.model.M.evA (targetEnv n) t.model.M.next =
        ((o.outputs q b n).1.map Val.int,(o.outputs q b n).2)) ∧
      (∃ as, t.model.M.next = .any as ∧ ∀ n : Int,
        as.map (t.model.M.evA (targetEnv n)) = (o.pair (n+q) b).map Order.typed) ∧
      (SafeC t.model.M ↔ q = 0 ∧ b < 2) := by
  obtain ⟨t,c,global,paths,iff⟩ := (o.traversal q b).scalar_safety v
  refine ⟨t,c,global,paths,fun n => c.outcome (ArmOrder.raw v n),
    retained_parts (labels := fun n => o.pair (n+q) b) v (o.traversal q b) (ArmOrder.parts v) c,
    iff.symm.trans ?_⟩
  cases o with
  | shiftFirst =>
    exact (Flat.source_safe (xs := [.shift 121 q,.lit 185 b]) v).trans
      (by simp [Flat.Arm.safe])
  | literalFirst =>
    exact (Flat.source_safe (xs := [.lit 121 b,.shift 185 q]) v).trans
      (by simp [Flat.Arm.safe,and_comm])

/-- Actual accepted model, ordered successful candidates and error
flag at every input, and the exact condition for constrained safety. -/
theorem safety (v : Valid (request q b) "demo" src) :
    ∃ t, Corresponds (request q b) src writes t ∧ t.model.M.GlobalC ∧
      ReachTransport src t.model.M ∧
      (∀ n, t.model.M.evA (targetEnv n) t.model.M.next =
        ((outputs q b n).1.map TypedTLA.Val.int,(outputs q b n).2)) ∧
      (SafeC t.model.M ↔ q = 0 ∧ b < 2) := by
  obtain ⟨t,c,global,paths,out,_,iff⟩ := ArmOrder.safety (o := .shiftFirst) v
  exact ⟨t,c,global,paths,out,iff⟩

open SpockIR (i64min)

/-- At the reached lower endpoint the two folds agree, while the
individual errors are on opposite sides of the surviving literal. -/
theorem ArmOrder.control (o : ArmOrder) :
    ∃ src t as, Valid (o.graphOf i64min 1) "demo" src ∧
      Corresponds (o.graphOf i64min 1) src o.recordings t ∧
      sourceReach src (row "n" i64min) ∧ t.model.M.next = .any as ∧
      as.map (t.model.M.evA (targetEnv i64min)) = o.pair ([],true) ([.int 1],false) ∧
      t.model.M.evA (targetEnv i64min) t.model.M.next = ([.int 1],true) ∧ ¬ SafeC t.model.M := by
  have start : observed (o.graphOf i64min 1) 0 (o.pair (row "n" i64min) (row "n" 1),false) := by
    rw [observed_iff]
    cases o <;> decide +kernel
  obtain ⟨src,v,first⟩ := start
  obtain ⟨t,c,_,_,out,⟨as,actual,each⟩,iff⟩ := ArmOrder.safety v
  obtain ⟨reset,_,_,pred⟩ := ScalarDemo.fixed (ss := []) (e := choice (o.steps i64min 1)) v
  refine ⟨src,t,as,v,c,?_,actual,?_,out i64min,fun h => (by decide : i64min ≠ 0) (iff.mp h).1⟩
  · have zero : sourceReach src (row "n" 0) := by
      apply TypedTLA.Reachable.init
      rw [reset]
      exact ⟨⟨_,rfl,.head _⟩,(pred 0).1⟩
    refine .step zero (.inl ?_)
    rw [first]
    refine ⟨⟨_,rfl,?_⟩,(pred _).1⟩
    cases o <;> simp [pair]
  · rw [each]
    cases o <;> rfl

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
  · obtain ⟨src,t,_,v,c,reach,_,_,out,bad⟩ := ArmOrder.control .shiftFirst
    exact ⟨src,t,v,c,ArmOrder.raw v 0,reach,ArmOrder.raw v i64min,out,bad⟩

end Pipeline.Surface.Tr.Fragment.Preservation.Cases.ReceiverSafety
