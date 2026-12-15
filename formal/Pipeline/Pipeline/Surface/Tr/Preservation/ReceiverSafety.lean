import Pipeline.Surface.Tr.Preservation.DirectSafety
import Pipeline.Surface.Tr.Preservation.RecursiveNumbers

/-! # Experimental #249, direct scalar steps with a receiver

Each arm returns either a signed literal or self.n plus a signed
literal. A successful reset expansion alone cannot prove this family
safe. Flat.Forest follows nested direct choices at valid sites and
records their leaves in order. It includes flat lists and the two
fixed ArmOrder layouts. Gate handles a checked requirement in one arm.
GuardedShift and Flat.Gated use it for a shift and a whole forest.
Flat.Recursive follows field comparisons into guarded choices at every level.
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
def requestFor (req : InputFile) (q b : Int) := graphAt req [] (arms q b)
def request (q b : Int) := requestFor .demo q b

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

def ArmOrder.graphOfFor (req : InputFile) (o : ArmOrder) (q b : Int) := graphAt req [] (choice (o.steps q b))
def ArmOrder.graphOf (o : ArmOrder) (q b : Int) := ArmOrder.graphOfFor .demo o q b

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

/-- The literal starts at byte p+16 and occupies one or more bytes.
The width affects both enclosing spans and the actual checker keys. -/
def shiftExpr (p extra : Nat) (q : Int) : SExpr :=
  .mk (.binary .add (Witness.field (p+7)) (.mk (.int q) ⟨p+16,p+17+extra⟩)) ⟨p+7,p+17+extra⟩

def shiftSite (p extra : Nat) (q : Int) := Witness.ret p (p+19+extra) (shiftExpr p extra q)

def shiftMarksAt (p extra : Nat) : TypeWrites :=
  [(⟨p+7,p+17+extra⟩,.number),(⟨p+16,p+17+extra⟩,.number),
   (⟨p+7,p+13⟩,.number),(⟨p+7,p+11⟩,.state)]

private def operandAt (p extra : Nat) (op : _root_.Surface.BinaryOp) (q : Int) : SExpr :=
  .mk (.binary op (Witness.field (p+7)) (.mk (.int q) ⟨p+16,p+17+extra⟩)) ⟨p+7,p+17+extra⟩

private theorem operand_run (p extra : Nat) (op : _root_.Surface.BinaryOp)
    (arith : op = .add ∨ op = .sub) (q : Int) (self : h.2.selfParam.isSome = true)
    (fields : s.fields = [("n",.int)]) :
    Mixed.IntegerRun s h (operandAt p extra op q) (shiftMarksAt p extra) [] 3 :=
  Mixed.arithmetic ⟨p+7,p+17+extra⟩ arith rfl
    (Mixed.group_info (.plain (.field .receiver ⟨p+7,p+11⟩ (Witness.ident "n" (p+12)) ⟨p+7,p+13⟩))
      (by decide))
    (Mixed.group_info (.plain (.lit q ⟨p+16,p+17+extra⟩)) (by decide))
    (Receiver.read_field _ _ _ rfl self fields) (Mixed.number q _)

private theorem site_run (p extra : Nat) (q : Int) (self : h.2.selfParam.isSome = true)
    (fields : s.fields = [("n",.int)]) : Mixed.IntegerRun s h (shiftExpr p extra q) (shiftMarksAt p extra) [] 3 :=
  operand_run p extra .add (.inl rfl) q self fields

private theorem shift_run (p : Nat) (q : Int) (self : h.2.selfParam.isSome = true)
    (fields : s.fields = [("n",.int)]) : Mixed.IntegerRun s h (shiftAt p q) (shiftMarks p) [] 3 :=
  site_run p 19 q self fields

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

private theorem field_input {lo hi e t env d}
    (fields : s.fields = [("n",.int)])
    (run : expr s true (d+1) env true (some .state) (Witness.ret lo hi e) = some t) :
    ∃ u, expr s true d env false (some .int) e = some u := by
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

theorem ArmOrder.fits {req : InputFile} (v : Valid (ArmOrder.graphOfFor req o q b) req.key src) : i64 q = true ∧ i64 b = true := by
  have fields := (Witness.select_methods (i := implementation [] (choice (o.steps q b))) (template v)).fields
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

theorem fits {req : InputFile} (v : Valid (requestFor req q b) req.key src) : i64 q = true ∧ i64 b = true :=
  ArmOrder.fits (o := .shiftFirst) v

def ArmOrder.outputs (o : ArmOrder) (q b n : Int) : List Int × Bool :=
  if i64 (n+q) then (o.pair (n+q) b,false) else ([b],true)

def outputs (q b n : Int) : List Int × Bool :=
  if i64 (n+q) then ([n+q,b],false) else ([b],true)

private theorem emit {n lo hi e z d} (fields : s.fields = [("n",.int)])
    (run : value s true d (receiver "n" n) (some .int) e = checked z) :
    action s true (d+1) (receiver "n" n) (Witness.ret lo hi e) =
      if i64 z then ([row "n" z],false) else ([],true) := by
  change (match buildRecord s (value s true d) (receiver "n" n)
      [(Witness.ident "n" (lo+4),some e)] with
    | some (.state r) => ([r],false)
    | _ => ([],true)) = _
  simp only [buildRecord,fields,Witness.ident,List.mapM_cons,List.mapM_nil,
    List.lookup,beq_self_eq_true,Option.bind_eq_bind,Option.bind_some,pure]
  rw [run]
  unfold checked
  cases i64 z <;> rfl

private theorem site_value (extra : Nat) (d : Nat) (n : Int) (p : Nat) (fq : i64 q = true) :
    value s true (d+3) (receiver "n" n) (some .int) (shiftExpr p extra q) =
      checked (n+q) := by
  simp only [shiftExpr,Witness.field,Witness.ident,value,receiver,row,List.lookup]
  simp only [List.lookup,beq_self_eq_true,Option.bind_eq_bind,Option.bind_some,pure,
      show (_root_.Surface.BinaryOp.add == .and) = false by rfl,
      Bool.false_and,Bool.false_eq_true,↓reduceIte,applyBinary,
      show checked q = some (.scalar (.int q)) by simp [checked,fq]]

private theorem shift_value (d : Nat) (n : Int) (p : Nat) (fq : i64 q = true) :
    value s true (d+3) (receiver "n" n) (some .int) (shiftAt p q) =
      checked (n+q) :=
  site_value 19 d n p fq

/-- Evaluate both source arms before combining them. A failed shift
occupies its own position even though it contributes no record. -/
theorem ArmOrder.parts {req : InputFile} (v : Valid (ArmOrder.graphOfFor req o q b) req.key src) (n : Int) :
    (o.steps q b).map (action src.layout true 15 (receiver "n" n)) =
      (o.pair (n+q) b).map Order.raw := by
  have fq := (ArmOrder.fits v).1
  have fields := (Witness.select_methods (i := implementation [] (choice (o.steps q b))) (template v)).fields
  have sum := shift_value (s := src.layout) 11 n o.base fq
  have lit : value src.layout true 14 (receiver "n" n) (some .int)
      (.mk (.int b) ⟨o.sibling+7,o.sibling+8⟩) = checked b := rfl
  cases o <;> simp only [steps,pair,List.map_cons,List.map_nil,shifted,result,
    emit fields sum,emit fields lit,Order.raw]

theorem ArmOrder.raw {req : InputFile} (v : Valid (ArmOrder.graphOfFor req o q b) req.key src) (n : Int) :
    successors src (row "n" n) = ((o.outputs q b n).1.map (row "n"),(o.outputs q b n).2) := by
  have fb := (ArmOrder.fits v).2
  rw [selected_execute (ss := []) (e := choice (o.steps q b)) v]
  have eq := congrArg (List.foldr combine ([],false)) (ArmOrder.parts v n)
  rw [List.foldr_map] at eq
  refine eq.trans ?_
  cases o <;> simp only [pair,List.map_cons,List.map_nil,Order.raw,fb,↓reduceIte,outputs]
    <;> cases i64 (n+q) <;> rfl

theorem raw {req : InputFile} (v : Valid (requestFor req q b) req.key src) (n : Int) :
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

private theorem same_one {i out} (same : Same "n" (Order.raw i) out) : out = Order.typed i := by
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

/-- Use each arm's preservation proof before the aggregate loses the
index of an error. This also works for a direct receiver return, where
the closed-label scan has no result. -/
private theorem branch_results {α : Type} (source : α → Raw) (target : α → List Val × Bool)
    (convert : ∀ {i out}, Same "n" (source i) out → out = target i)
    {cx} {es : List SExpr} (layout : Layout s id cx "n")
    (forms : ∀ a ∈ es, Body id "n" cx Γ 15 998 [] a) :
    ∃ ts : List Step, es.mapM (stepTr Γ cx 997) = .ok ts ∧
      ∀ {ρ η}, RelatedEnv "n" cx ρ η → ∀ is : List α,
        es.map (action s true 15 ρ) = is.map source →
        (Ta.branches ts).val.map (evalActionM elabCfg η) = is.map target := by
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
      have one := convert same
      simp only [Ta.branches,List.map_cons,one,hs env tail more]

private theorem retained_choice {req : InputFile} {t : TFull} {es ps} (P : TypedTLA.Action → Cfg → Prop)
    (v : Valid (graphAt req [] (choice es)) req.key src)
    (trace : Trace [] (choice es) ps)
    (c : Corresponds (name := req.key) (graphAt req [] (choice es)) src ps t)
    (build : ∀ {last id}, Layout src.layout id (Capture.stepCx last) "n" →
      (∀ a ∈ es, Body id "n" (Capture.stepCx last) Γ 15 998 [] a) →
      ∃ ts : List Step, es.mapM (stepTr Γ (Capture.stepCx last) 997) = .ok ts ∧
        P (Ta.any ts).a elabCfg) : P t.model.M.next t.model.M.cfg := by
  obtain ⟨last,id,front,_,layout,reads,_,_,_,dispatch,locals,_⟩ := trace.front v
  obtain ⟨other,_,run,_,_,_,_,_,_,kept,ty,_⟩ := c
  obtain rfl := Except.ok.inj (front.symm.trans run)
  have sel := Witness.select_methods (i := implementation [] (choice es)) (template v)
  have l : Layout src.layout id (Capture.stepCx last) "n" := by
    refine ⟨sel.fields,⟨layout.plain,?_⟩,rfl⟩
    rw [sel.state]
    exact layout.slot
  have forms : ∀ a ∈ es, Body id "n" (Capture.stepCx last) Γ 15 998 [] a := by
    cases trace.form reads.1 dispatch locals with | any _ _ hs => exact hs
  obtain ⟨ts,tr,parts⟩ := build l forms
  have built : stepActOf last .int src.next.resolved Γ true = .ok (Ta.any ts) := by
    have decl := next_decl (ss := []) (e := choice es) v
    rw [selected_block (st := last) (i := implementation [] (choice es))
      (ss := []) (e := choice es) (sp := ⟨112,233⟩) (template v) (by rw [decl]; rfl)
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
  exact parts

private theorem retained_parts {req : InputFile} {α : Type} (source : α → Raw) (target : α → List Val × Bool)
    (convert : ∀ {i out}, Same "n" (source i) out → out = target i)
    {t : TFull} {es ps} {labels : Int → List α}
    (v : Valid (graphAt req [] (choice es)) req.key src)
    (trace : Trace [] (choice es) ps)
    (out : ∀ n, es.map (action src.layout true 15 (receiver "n" n)) = (labels n).map source)
    (c : Corresponds (name := req.key) (graphAt req [] (choice es)) src ps t) :
    ∃ as, t.model.M.next = .any as ∧ ∀ n : Int,
      as.map (t.model.M.evA (targetEnv n)) = (labels n).map target := by
  refine retained_choice (fun next cfg => ∃ as, next = .any as ∧ ∀ n : Int,
    as.map (evalActionM cfg (targetEnv n)) = (labels n).map target) v trace c ?_
  intro last id l forms
  obtain ⟨ts,tr,parts⟩ := branch_results source target convert l forms
  exact ⟨ts,tr,_,rfl,fun n => parts (RelatedEnv.start "n" n last) _ (out n)⟩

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

def modelAtFile (req : InputFile) (xs : List Arm) := graphAt req [] (choice (xs.map Arm.code))
def modelOf (xs : List Arm) := modelAtFile .demo xs

def recordings : List Arm → TypeWrites
  | [] => []
  | a :: xs => recordings xs ++ a.marks

variable {xs : List Arm} {lo : Nat}

/-- A syntax-only description of a list of direct returns and choices.
The second index lists the returns in source order, without grouping. -/
inductive Forest : List SExpr → List Arm → Prop where
  | nil : Forest [] []
  | leaf {es xs} (a : Arm) (rest : Forest es xs) : Forest (a.code :: es) (a :: xs)
  | fork {cs ys es xs} (p : Span) (children : Forest cs ys) (rest : Forest es xs) :
      Forest (anyAt p cs :: es) (ys ++ xs)

variable {es : List SExpr} {d j k m : Nat} {p : Span}

private theorem plain (xs : List Arm) : Forest (xs.map Arm.code) xs := by
  induction xs with
  | nil => exact .nil
  | cons a _ ih => exact .leaf a ih

/-- Widths are indexed by the start of each receiver return. The
index stores the number of literal bytes beyond the first. -/
def codeAt (w : Nat → Nat) : Arm → SExpr
  | .lit p b => result p b
  | .shift p q => shiftSite p (w p) q

def marksAt (w : Nat → Nat) : Arm → TypeWrites
  | .lit p _ => returned p
  | .shift p _ => (⟨p,p+19+w p⟩,.state) :: shiftMarksAt p (w p)

def recordingsAt (w : Nat → Nat) : List Arm → TypeWrites
  | [] => []
  | a :: xs => recordingsAt w xs ++ marksAt w a

/-- Describe only the syntax. Independent validity supplies placement,
non-overlap, integer range, depth and the arity of every choice. -/
inductive ForestAt (w : Nat → Nat) : List SExpr → List Arm → Prop where
  | nil : ForestAt w [] []
  | leaf {es : List SExpr} {xs : List Arm} (a : Arm) (rest : ForestAt w es xs) :
      ForestAt w (codeAt w a :: es) (a :: xs)
  | fork {cs es : List SExpr} {ys xs : List Arm} (p : Span) (children : ForestAt w cs ys) (rest : ForestAt w es xs) :
      ForestAt w (anyAt p cs :: es) (ys ++ xs)

private def standard (_ : Nat) := 19

private theorem standard_code (a : Arm) : codeAt standard a = a.code := by
  cases a <;> rfl

private theorem standard_recordings (xs : List Arm) : recordingsAt standard xs = recordings xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [recordingsAt,recordings,ih]
    cases a <;> rfl

private theorem Forest.atStandard (shape : Forest es xs) : ForestAt standard es xs := by
  induction shape with
  | nil => exact .nil
  | leaf a _ ih => rw [← standard_code]; exact .leaf a ih
  | fork p _ _ l r => exact .fork p l r

variable {w : Nat → Nat}

private theorem recorded_append (ys xs : List Arm) :
    recordingsAt w (ys ++ xs) = recordingsAt w xs ++ recordingsAt w ys := by
  induction ys <;> simp_all [recordingsAt,List.append_assoc]

/-- The independent source budget pays for one descent per choice
and at least four levels at each receiver return. -/
private inductive Sized (w : Nat → Nat) : Nat → List SExpr → List Arm → Prop where
  | nil {d : Nat} : Sized w d [] []
  | leaf {es : List SExpr} {xs : List Arm} {d : Nat} (a : Arm)
      (fit : i64 a.literal = true) (rest : Sized w (d+4) es xs) :
      Sized w (d+4) (codeAt w a :: es) (a :: xs)
  | fork {cs es : List SExpr} {ys xs : List Arm} {d : Nat} (p : Span)
      (pos : 1 ≤ cs.length) (cap : cs.length ≤ 8)
      (children : Sized w d cs ys) (rest : Sized w (d+1) es xs) :
      Sized w (d+1) (anyAt p cs :: es) (ys ++ xs)

private theorem size_walk (shape : ForestAt w es xs) (fields : s.fields = [("n",.int)])
    (inputs : ∀ e ∈ es, InputIn s [("self",.state)] j d e)
    (depth : 15 ≤ d+j) : Sized w d es xs := by
  induction shape generalizing j d with
  | nil => exact .nil
  | leaf a rest ih =>
    obtain ⟨_,read,size⟩ := inputs _ (.head _)
    obtain ⟨d,rfl⟩ : ∃ x, d = x+4 := ⟨d-4,by omega⟩
    refine .leaf a ?_ (ih (fun e m => inputs e (.tail _ m)) depth)
    cases a with
    | lit p b =>
      obtain ⟨_,lit⟩ := field_input fields read
      exact literal_fit lit
    | shift p q =>
      obtain ⟨_,sum⟩ := field_input fields read
      obtain ⟨_,_,_,_,_,operand,_⟩ := sum_input (.inl rfl) sum
      exact literal_fit operand
  | fork p children rest inner ih =>
    have first := inputs _ (.head _)
    have bound : j ≤ 11 := by obtain ⟨_,_,size⟩ := first; omega
    obtain ⟨d,rfl⟩ : ∃ x, d = x+1 := ⟨d-1,by omega⟩
    obtain ⟨pos,cap,each⟩ := first.children
    exact .fork p pos cap (inner each (by omega)) (ih (fun e m => inputs e (.tail _ m)) depth)

private theorem root_inputs {req : InputFile} (v : Valid (graphAt req [] (choice es)) req.key src) :
    1 ≤ es.length ∧ es.length ≤ 8 ∧
    ∀ e ∈ es, InputIn src.layout [("self",.state)] 0 15 e := by
  obtain ⟨_,_,run,size⟩ := step_depth v
  simp only [block,List.forIn_nil,pure,Option.bind_eq_bind,Option.bind_some,
    Option.bind_eq_some_iff,Option.some.injEq] at run
  obtain ⟨t,arms,rfl⟩ := run
  have child := child_depth (x := t.size) (.head [])
  change (node [t.size]).depth + 3 ≤ 16 at size
  exact choice_children (p := ⟨114,230⟩) (es := es) (r := 0) arms (by omega)

private theorem sized {req : InputFile} (shape : Forest es xs) (v : Valid (graphAt req [] (choice es)) req.key src) :
    1 ≤ es.length ∧ es.length ≤ 8 ∧ Sized standard 15 es xs := by
  have fields := (Witness.select_methods (i := implementation [] (choice es)) (template v)).fields
  obtain ⟨pos,cap,each⟩ := root_inputs v
  exact ⟨pos,cap,size_walk (j := 0) shape.atStandard fields each (by decide)⟩

private theorem Sized.bounds (h : Sized w d es xs) :
    (1 ≤ es.length → 1 ≤ xs.length) ∧ ∀ a ∈ xs, i64 a.literal = true := by
  induction h with
  | nil => simp
  | leaf a fit _ ih => exact ⟨by simp,List.forall_mem_cons.mpr ⟨fit,ih.2⟩⟩
  | fork p pos _ _ _ left right =>
    refine ⟨fun _ => ?_,List.forall_mem_append.mpr ⟨left.2,right.2⟩⟩
    have := left.1 pos
    rw [List.length_append]
    omega

/-- Arity bounds apply per choice. A nonempty choice always reaches
at least one return, even under a chain of singleton choices. -/
theorem Forest.fits {req : InputFile} (shape : Forest es xs) (v : Valid (graphAt req [] (choice es)) req.key src) :
    1 ≤ es.length ∧ es.length ≤ 8 ∧ 1 ≤ xs.length ∧ ∀ a ∈ xs, i64 a.literal = true := by
  obtain ⟨pos,cap,h⟩ := sized shape v
  exact ⟨pos,cap,h.bounds.1 pos,h.bounds.2⟩

private theorem leaf_sites (w : Nat → Nat) (a : Arm) : Fits (codeAt w a).sp ⟨marksAt w a,[]⟩ := by
  cases a <;> constructor <;> constructor <;>
    simp [codeAt,marksAt,shiftSite,shiftMarksAt,result,returned,
      Witness.ret,Expr.sp,Syntax.Inside,Mixed.Distinct,List.pairwise_cons,Span.mk.injEq] <;> omega

private theorem placed (shape : Sized w d es xs) (ranges : OrderedIn p lo es) :
    Fits ⟨lo,p.hi⟩ ⟨recordingsAt w xs,[]⟩ := by
  induction shape generalizing p lo with
  | nil => exact ⟨⟨by simp [recordingsAt],by simp [recordingsAt,Mixed.Distinct]⟩,
      by simp [Mixed.LocalRange]⟩
  | leaf a _ _ ih =>
    obtain ⟨_,site,room,next⟩ := ranges.cons
    have first : Fits (codeAt w a).sp ⟨marksAt w a,[]⟩ := leaf_sites w a
    exact first.concat (ih next) site
      ⟨Nat.le_trans site.1 (Nat.le_of_lt site.2.1),room,Nat.le_refl _⟩ (Nat.le_refl _)
  | fork q pos _ _ _ inner ih =>
    obtain ⟨loc,site,room,next⟩ := ranges.cons
    have children := choice_ranges loc
    obtain ⟨e,mem⟩ := List.exists_mem_of_length_pos pos
    obtain ⟨a,b,c⟩ := children.1 e mem
    have := (Mixed.within a).2.1
    have first := Sequential.widen (outer := q) (inner children)
      ⟨Nat.le_succ _,by dsimp; omega,Nat.le_refl _⟩
    rw [recorded_append]
    exact first.concat (ih next) site
      ⟨Nat.le_trans site.1 (Nat.le_of_lt site.2.1),room,Nat.le_refl _⟩ (Nat.le_refl _)

private def VisitWrites (m : Nat) (es : List SExpr) (ps : TypeWrites) : Prop :=
  ∀ {s h id st}, Slots s h id st ps → h.2.selfParam.isSome = true →
    (visitAt m id es).run st = .ok ((),save id (headerKey h) st ps)

private abbrev Visit (w : Nat → Nat) (m : Nat) (es : List SExpr) (xs : List Arm) :=
  VisitWrites m es (recordingsAt w xs)

private theorem visit_choice {ps} (run : VisitWrites m es ps) (p : Span)
    (slots : Slots s h id st ps) (self : h.2.selfParam.isSome = true) :
    (stepAt (m+31) (anyAt p es) (.def_ id)).run st =
      .ok ((),save id (headerKey h) st ps) := by
  have hit := run slots.pushScope self
  rw [Recording.save_scope] at hit
  have empty (t : St) : (bindersAt (m+30) [] false).run t = .ok (([],[]),t) := by
    rw [bindersAt]
    simp only [List.forIn_nil,StateT.run_pure,pure_bind]
    rfl
  rw [stepAt]
  simp only [anyAt,Expr.k]
  rw [arm_scope]
  unfold visitAt at hit
  unfold inScope at hit
  simp only [StateT.run_bind] at hit
  simp only [StateT.run_bind,empty,ok_bind]
  rw [hit]
  rfl

private theorem visit_branch (run : Visit w m es xs) (p : Span)
    (slots : Slots s h id st (recordingsAt w xs)) (self : h.2.selfParam.isSome = true) :
    (stepBranchAt (m+2+30) (anyAt p es) (.def_ id)).run st =
      .ok ((),save id (headerKey h) st (recordingsAt w xs)) := by
  rw [stepBranchAt]
  exact visit_choice run p slots self

private theorem leaf_run (w : Nat → Nat) (a : Arm) : BranchRun (codeAt w a) (marksAt w a) := by
  cases a with
  | lit p b => exact literal_run p b
  | shift p q =>
    intro s h id st d slots self
    rw [stepBranchAt]
    exact return_run (d+19) p (p+19+w p) (site_run p (w p) q self slots.fields)
      (by omega) slots

private theorem visit (shape : Sized w d es xs) (fuel : 2*d ≤ m) : Visit w m es xs := by
  induction shape generalizing m with
  | nil =>
    intro s h id st slots self
    simp only [visitAt,List.forIn_nil,Check.M]; rfl
  | leaf a _ _ ih =>
    intro s h id st slots self
    rw [recordingsAt] at slots ⊢
    obtain ⟨before,after⟩ := slots.split
    have run : BranchRun (codeAt w a) (marksAt w a) := leaf_run w a
    have head := run (m+2) before self
    have tail := ih fuel after self
    unfold visitAt at tail ⊢
    simp only [List.forIn_cons,StateT.run_bind,head,ok_bind]
    simp only [Mixed.save,List.foldr_append] at tail ⊢
    exact tail
  | fork q _ _ _ _ inner ih =>
    intro s h id st slots self
    rw [recorded_append] at slots ⊢
    obtain ⟨before,after⟩ := slots.split
    obtain ⟨m,rfl⟩ : ∃ x, m = x+2 := ⟨m-2,by omega⟩
    have head := visit_branch (inner (m := m) (by omega)) q before self
    have tail := ih fuel after self
    unfold visitAt at tail ⊢
    simp only [List.forIn_cons,StateT.run_bind,head,ok_bind]
    simp only [Mixed.save,List.foldr_append] at tail ⊢
    exact tail

private theorem forms (shape : Sized w d es xs) (ranges : OrderedIn p lo es)
    (left : 115 ≤ lo) (right : p.hi ≤ 230) (fuel : 2*d+10 ≤ k)
    (hits : Mixed.Reads id (Capture.stepCx st) (recordingsAt w xs)) (disp : Dispatch st) :
    ∀ e ∈ es, Body id "n" (Capture.stepCx st) Γ d k [] e := by
  induction shape generalizing lo p k with
  | nil => simp
  | leaf a _ _ ih =>
    obtain ⟨_,site,room,next⟩ := ranges.cons
    rw [recordingsAt] at hits
    obtain ⟨later,earlier⟩ := List.forall_mem_append.mp hits
    intro e mem
    rcases List.mem_cons.mp mem with rfl | m
    · have low := Nat.le_trans left site.1
      have high := Nat.lt_of_lt_of_le room right
      obtain ⟨k,rfl⟩ : ∃ x, k = x+12 := ⟨k-12,by omega⟩
      cases a with
      | lit p b =>
        change 115 ≤ p at low
        change p+10 < 230 at high
        refine .ret _ _ rfl (earlier _ (.head _)) (.lit b (disp _ ?_))
        unfold Syntax.Inside; dsimp; omega
      | shift p q =>
        change 115 ≤ p at low
        change p+19+w p < 230 at high
        have baseHit := earlier _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
        refine .ret _ _ rfl (earlier _ (.head _))
          (.op _ true (.field (Δ := Γ) (Witness.ident "n" (p+12)) rfl rfl baseHit)
            (.lit q ?_) ?_ ?_)
        all_goals apply disp; simp [Syntax.Inside,Expr.sp,Witness.field] <;> omega
    · exact ih next (Nat.le_trans left (Nat.le_trans site.1 (Nat.le_of_lt site.2.1)))
        right fuel later e m
  | fork q _ _ _ _ inner ih =>
    obtain ⟨loc,site,room,next⟩ := ranges.cons
    rw [recorded_append] at hits
    obtain ⟨later,earlier⟩ := List.forall_mem_append.mp hits
    intro e mem
    rcases List.mem_cons.mp mem with rfl | m
    · obtain ⟨k,rfl⟩ : ∃ x, k = x+3 := ⟨k-3,by omega⟩
      have l : lo ≤ q.lo := site.1
      have r : q.hi < p.hi := room
      exact .any q _ (inner (choice_ranges loc) (by omega) (by omega) (by omega) earlier)
    · exact ih next (Nat.le_trans left (Nat.le_trans site.1 (Nat.le_of_lt site.2.1)))
        right fuel later e m

theorem Forest.traversal {req : InputFile} (shape : Forest es xs) (v : Valid (graphAt req [] (choice es)) req.key src) :
    Trace [] (choice es) (recordings xs) := by
  rw [← standard_recordings]
  have walk := (sized shape v).2.2
  have located := (header_ranges v.2.1 (f := sourceAt req (implementation [] (choice es))) rfl).1
    (stepHeader [] (choice es)) (.tail _ (.head _))
  have ranges := choice_ranges (p := ⟨114,230⟩) (es := es)
    (located.tail (stmts := []) (b := ⟨112,233⟩) rfl)
  have fit := Sequential.widen (outer := ⟨89,233⟩) (placed walk ranges) (by unfold Syntax.Inside; decide)
  refine ⟨fit.1,fit.2,?_,?_⟩
  · intro s id st slots
    have run := visit_choice (visit (m := 99968) walk (by decide)) ⟨114,230⟩ slots.pushScope rfl
    rw [Recording.save_scope] at run
    unfold inScope at run
    change (stepBlockAt 100000 (.mk [] (anyAt ⟨114,230⟩ es) ⟨112,233⟩) (.def_ id)).run st = _
    rw [stepBlockAt,arm_scope,List.forIn_nil,StateT.run_bind,StateT.run_pure,pure_bind,run]
    rfl
  · intro id st hits disp _
    exact .any _ es (forms walk ranges (by decide) (by decide) (by decide) hits disp)

theorem traversal {req : InputFile} (v : Valid (modelAtFile req xs) req.key src) :
    Trace [] (choice (xs.map Arm.code)) (recordings xs) := (plain xs).traversal v

theorem fits {req : InputFile} (v : Valid (modelAtFile req xs) req.key src) :
    1 ≤ xs.length ∧ xs.length ≤ 8 ∧ ∀ a ∈ xs, i64 a.literal = true := by
  obtain ⟨_,cap,pos,bounds⟩ := (plain xs).fits v
  rw [List.length_map] at cap
  exact ⟨pos,cap,bounds⟩

def labels (xs : List Arm) (n : Int) := xs.map (Arm.atState n)

private theorem leaf_result_at (w : Nat → Nat) (a : Arm) (n : Int) (d : Nat) (fields : s.fields = [("n",.int)])
    (fit : i64 a.literal = true) :
    action s true (d+4) (receiver "n" n) (codeAt w a) = Order.raw (a.atState n) := by
  cases a with
  | lit p b =>
    have lit : value s true (d+3) (receiver "n" n) (some .int)
        (.mk (.int b) ⟨p+7,p+8⟩) = checked b := rfl
    exact emit (lo := p) (hi := p+10) fields lit
  | shift p q => exact emit (lo := p) (hi := p+19+w p) fields (site_value (w p) d n p fit)

private theorem leaf_result (a : Arm) (n : Int) (d : Nat) (fields : s.fields = [("n",.int)])
    (fit : i64 a.literal = true) :
    action s true (d+4) (receiver "n" n) a.code = Order.raw (a.atState n) := by
  rw [← standard_code]
  exact leaf_result_at standard a n d fields fit

theorem parts {req : InputFile} (v : Valid (modelAtFile req xs) req.key src) (n : Int) :
    (xs.map Arm.code).map (action src.layout true 15 (receiver "n" n)) =
      (labels xs n).map Order.raw := by
  have fields := (Witness.select_methods (i := implementation [] (choice (xs.map Arm.code))) (template v)).fields
  unfold labels
  rw [List.map_map,List.map_map]
  apply List.map_congr_left
  intro a mem
  exact leaf_result a n 11 fields ((fits v).2.2 a mem)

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

/-- Open only direct choices. Use the actual remaining source fuel
when evaluating each return, before combining successes and errors. -/
def events (s : Schema) (n : Int) : Nat → List SExpr → List Raw
  | 0, es => es.map (action s true 0 (receiver "n" n))
  | d+1, es => es.flatMap fun e => match e with
    | .mk (.any [] (.arms children)) _ => events s n d children
    | _ => [action s true (d+1) (receiver "n" n) e]

private theorem fold_append (xs ys : List Raw) :
    (xs ++ ys).foldr combine ([],false) =
      combine (xs.foldr combine ([],false)) (ys.foldr combine ([],false)) := by
  induction xs with
  | nil => simp [combine]
  | cons a xs ih =>
    rw [List.cons_append,List.foldr_cons,List.foldr_cons,ih]
    simp [combine,List.append_assoc,Bool.or_assoc]

private theorem execute_forest (walk : Sized w d es xs) (fields : s.fields = [("n",.int)]) (n : Int) :
    events s n d es = (labels xs n).map Order.raw ∧
    es.foldr (fun a r => combine (action s true d (receiver "n" n) a) r) ([],false) =
      ((labels xs n).map Order.raw).foldr combine ([],false) := by
  induction walk with
  | @nil fuel => cases fuel <;> exact ⟨rfl,rfl⟩
  | @leaf es xs d a fit _ ih =>
    have front := leaf_result_at w a n d fields fit
    constructor
    · have split : events s n (d+4) ((codeAt w a) :: es) =
          action s true (d+4) (receiver "n" n) (codeAt w a) :: events s n (d+4) es := by
        cases a <;> rfl
      rw [split,front,ih.1]; rfl
    · rw [List.foldr_cons,front,ih.2]; rfl
  | @fork cs es ys xs d p _ _ _ _ inner ih =>
    have app : labels (ys ++ xs) n = labels ys n ++ labels xs n := List.map_append
    rw [app,List.map_append,fold_append,← inner.1,← ih.1]
    constructor
    · rw [events,List.flatMap_cons]
      rfl
    · rw [List.foldr_cons,inner.1,ih.1,← inner.2,← ih.2]
      rfl

theorem Forest.parts {req : InputFile} (shape : Forest es xs) (v : Valid (graphAt req [] (choice es)) req.key src) (n : Int) :
    events src.layout n 15 es = (labels xs n).map Order.raw :=
  (execute_forest (sized shape v).2.2
    (Witness.select_methods (i := implementation [] (choice es)) (template v)).fields n).1

theorem Forest.raw {req : InputFile} (shape : Forest es xs) (v : Valid (graphAt req [] (choice es)) req.key src) (n : Int) :
    successors src (row "n" n) = ((outputs xs n).1.map (row "n"),(outputs xs n).2) := by
  rw [selected_execute (ss := []) (e := choice es) v]
  exact (execute_forest (sized shape v).2.2
    (Witness.select_methods (i := implementation [] (choice es)) (template v)).fields n).2.trans (collect _)

theorem raw {req : InputFile} (v : Valid (modelAtFile req xs) req.key src) (n : Int) :
    successors src (row "n" n) = ((outputs xs n).1.map (row "n"),(outputs xs n).2) :=
  (plain xs).raw v n

private theorem complete_outputs {n : Int} {rows} :
    expansion ((outputs xs n).1.map (row "n"),(outputs xs n).2) = some rows ↔
      (∀ a ∈ xs, i64 (a.atState n) = true) ∧ rows = (labels xs n).map (row "n") := by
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

private theorem complete {req : InputFile} {n : Int} {rows} (shape : Forest es xs)
    (v : Valid (graphAt req [] (choice es)) req.key src) :
    expansion (successors src (row "n" n)) = some rows ↔
      (∀ a ∈ xs, i64 (a.atState n) = true) ∧ rows = (labels xs n).map (row "n") := by
  rw [shape.raw v]
  exact complete_outputs

def Arm.safe : Arm → Prop
  | .lit _ b => b < 2
  | .shift _ q => q = 0

private theorem closed_safe (active : Int → List Arm)
    (reset : initial src = ([row "n" 0],false))
    (pred : ∀ n, predicate src.layout src.invariant (row "n" n) = some (decide (n < 2)))
    (complete : ∀ {n rows}, i64 n = true → n < 2 →
      (expansion (successors src (row "n" n)) = some rows ↔
        (∀ a ∈ active n, i64 (a.atState n) = true) ∧ rows = (labels (active n) n).map (row "n")))
    (nonempty : ∀ n, active n ≠ [])
    (step : ∀ {n}, i64 n = true → n < 2 → ∀ a ∈ active n,
      i64 (a.atState n) = true ∧ a.atState n < 2) :
    ∀ r, sourceReach src r → predicate src.layout src.invariant r = some true ∧
      ∃ rows, expansion (successors src r) = some rows ∧ rows ≠ [] := by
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
        obtain ⟨_,rfl⟩ := (complete fit ok).mp done
        obtain ⟨i,hit,rfl⟩ := List.mem_map.mp mem
        obtain ⟨a,inside,rfl⟩ := List.mem_map.mp hit
        exact ⟨_,rfl,step fit ok a inside⟩
      · exact ih
  intro r reach
  obtain ⟨n,rfl,fit,ok⟩ := closed r reach
  rw [pred n,decide_eq_true ok]
  refine ⟨rfl,_,(complete fit ok).mpr ⟨fun a m => (step fit ok a m).1,rfl⟩,?_⟩
  simpa [labels] using nonempty n

/-- Each present shift must preserve a bounded orbit from reset.
A dirty expansion cannot be used to add even its successful siblings. -/
private theorem forest_safe {req : InputFile} (shape : Forest es xs) (v : Valid (graphAt req [] (choice es)) req.key src) :
    (∀ r, sourceReach src r →
      predicate src.layout src.invariant r = some true ∧
      ∃ rows, expansion (successors src r) = some rows ∧ rows ≠ []) ↔
    ∀ a ∈ xs, a.safe := by
  obtain ⟨reset,_,_,pred⟩ := ScalarDemo.fixed (ss := []) (e := choice es) v
  have zero : sourceReach src (row "n" 0) := by
    apply Reachable.init
    rw [reset]
    exact ⟨⟨_,rfl,.head _⟩,(pred 0).1⟩
  constructor
  · intro safe a mem
    have next (n : Int) (r : sourceReach src (row "n" n)) :
        sourceReach src (row "n" (a.atState n)) ∧ i64 (a.atState n) = true := by
      obtain ⟨_,rows,done,_⟩ := safe _ r
      obtain ⟨all,rfl⟩ := (complete shape v).mp done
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
    obtain ⟨_,_,pos,bounds⟩ := shape.fits v
    have step {n} (fit : i64 n = true) (ok : n < 2) (a : Arm) (mem : a ∈ xs) :
        i64 (a.atState n) = true ∧ a.atState n < 2 := by
      have h := good a mem
      cases a with
      | lit p b => exact ⟨bounds _ mem,h⟩
      | shift p q =>
        change q = 0 at h
        subst q
        simpa only [Arm.atState,Int.add_zero] using And.intro fit ok
    exact closed_safe (fun _ => xs) reset (fun n => (pred n).2)
      (fun _ _ => complete shape v) (fun _ => List.ne_nil_of_length_pos pos) step

private theorem source_safe {req : InputFile} (v : Valid (modelAtFile req xs) req.key src) :
    (∀ r, sourceReach src r →
      predicate src.layout src.invariant r = some true ∧
      ∃ rows, expansion (successors src r) = some rows ∧ rows ≠ []) ↔
    ∀ a ∈ xs, a.safe := forest_safe (plain xs) v

/-- No supplied trace, layout, arity or bounds. Each failed addition
keeps its position before aggregation, even with duplicate siblings. -/
theorem safety {req : InputFile} (v : Valid (modelAtFile req xs) req.key src) :
    ∃ t, Corresponds (name := req.key) (modelAtFile req xs) src (recordings xs) t ∧ t.model.M.GlobalC ∧
      ReachTransport src t.model.M ∧
      (∀ n, t.model.M.evA (targetEnv n) t.model.M.next =
        ((outputs xs n).1.map Val.int,(outputs xs n).2)) ∧
      (∃ as, t.model.M.next = .any as ∧ ∀ n : Int,
        as.map (t.model.M.evA (targetEnv n)) = (labels xs n).map Order.typed) ∧
      (SafeC t.model.M ↔ ∀ a ∈ xs, a.safe) := by
  have trace := traversal v
  obtain ⟨t,c,global,paths,iff⟩ := trace.scalar_safety v
  exact ⟨t,c,global,paths,fun n => c.outcome (raw v n),
    retained_parts Order.raw Order.typed same_one (labels := labels xs) v trace (parts v) c,
    iff.symm.trans (source_safe v)⟩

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

/-- Open only actual typed choices, preserving the exact return
actions in left-to-right order. There is no rule for skipping an arm. -/
inductive Returns : List TypedTLA.Action → List TypedTLA.Action → Prop where
  | nil : Returns [] []
  | ret {e as bs} (tail : Returns as bs) : Returns (.ret e :: as) (.ret e :: bs)
  | fork {cs ds as bs} (inner : Returns cs ds) (tail : Returns as bs) :
      Returns (.any cs :: as) (ds ++ bs)

private theorem returned_step {cx d k p x e sp} {t : Step}
    (layout : Layout s id cx "n")
    (form : Body id "n" cx Γ d k [] (.mk (.struct p [] [(x,some e)] none) sp))
    (tr : blockTr Γ cx k [] (.mk (.struct p [] [(x,some e)] none) sp) = .ok t) :
    ∃ v, t.a = .ret v := by
  cases form with
  | ret p x label hit num =>
    have actual := Witness.Action.return_field _ p layout.target label hit (num.term layout)
    obtain rfl := Except.ok.inj (tr.symm.trans actual)
    exact ⟨_,rfl⟩

private theorem typed_walk {cx} (walk : Sized w d es xs) (layout : Layout s id cx "n")
    (fuel : 2*d + 9 ≤ k) (forms : ∀ e ∈ es, Body id "n" cx Γ d (k+1) [] e) :
    ∃ ts : List Step, es.mapM (stepTr Γ cx k) = .ok ts ∧
      ∃ leaves, Returns (Ta.branches ts).val leaves ∧
      ∀ n, RelatedEnv "n" cx (receiver "n" n) (targetEnv n) →
        leaves.map (evalActionM elabCfg (targetEnv n)) = (labels xs n).map Order.typed := by
  induction walk generalizing k with
  | nil => exact ⟨[],rfl,[],.nil,fun _ _ => rfl⟩
  | @leaf es xs d a fit rest ih =>
    have first := forms _ (.head _)
    obtain ⟨t,hit,eval⟩ := first.preserves layout
    have ret : ∃ v, t.a = .ret v := by
      cases a <;> exact returned_step layout first hit
    obtain ⟨v,hv⟩ := ret
    obtain ⟨ts,tr,leaves,seq,results⟩ := ih fuel (fun e m => forms e (.tail _ m))
    refine ⟨t::ts,?_,t.a::leaves,?_,?_⟩
    · unfold blockTr at hit
      rw [trBlockA.eq_def] at hit
      rw [List.mapM_cons,show stepTr Γ cx k (codeAt w a) = .ok t from hit,tr]
      rfl
    · simp only [Ta.branches,hv]
      exact .ret seq
    · intro n env
      have one := eval env
      change Same "n" (action s true (d+4) (receiver "n" n) (codeAt w a)) _ at one
      rw [leaf_result_at w a n d layout.fields fit] at one
      rw [List.map_cons,same_one one,results n env]
      rfl
  | @fork cs es ys xs d p _ _ _ _ inner ih =>
    obtain ⟨k,rfl⟩ : ∃ j, k = j+2 := ⟨k-2,by omega⟩
    have children : ∀ e ∈ cs, Body id "n" cx Γ d (k+1) [] e := by
      cases forms _ (.head _) with | any _ _ hs => exact hs
    obtain ⟨us,sub,inside,seq,each⟩ := inner (k := k) (by omega) children
    obtain ⟨ts,tr,leaves,rest,results⟩ := ih fuel (fun e m => forms e (.tail _ m))
    have build : stepTr Γ cx (k+2) (anyAt p cs) = .ok (Ta.any us) := by
      unfold stepTr anyAt
      simp only [trA.eq_def,trAny.eq_def]
      unfold stepTr at sub
      rw [sub]
      rfl
    refine ⟨Ta.any us :: ts,?_,inside ++ leaves,.fork seq rest,?_⟩
    · rw [List.mapM_cons,build,tr]; rfl
    · intro n env
      rw [List.map_append,each n env,results n env]
      simp only [labels,List.map_append]

/-- The ordered leaf evaluations are taken from the retained nested
action. The aggregate forgets only failed entries and their positions. -/
theorem Forest.safety {req : InputFile} (shape : Forest es xs) (v : Valid (graphAt req [] (choice es)) req.key src) :
    ∃ t, Corresponds (name := req.key) (graphAt req [] (choice es)) src (recordings xs) t ∧ t.model.M.GlobalC ∧
      ReachTransport src t.model.M ∧
      (∀ n, t.model.M.evA (targetEnv n) t.model.M.next =
        ((outputs xs n).1.map Val.int,(outputs xs n).2)) ∧
      (∃ as leaves, t.model.M.next = .any as ∧ Returns as leaves ∧ ∀ n : Int,
        leaves.map (t.model.M.evA (targetEnv n)) = (labels xs n).map Order.typed) ∧
      (SafeC t.model.M ↔ ∀ a ∈ xs, a.safe) := by
  have trace := shape.traversal v
  obtain ⟨t,c,global,paths,iff⟩ := trace.scalar_safety v
  refine ⟨t,c,global,paths,fun n => c.outcome (shape.raw v n),?_,iff.symm.trans (forest_safe shape v)⟩
  refine retained_choice (fun next cfg => ∃ as leaves, next = .any as ∧ Returns as leaves ∧
    ∀ n : Int, leaves.map (evalActionM cfg (targetEnv n)) = (labels xs n).map Order.typed) v trace c ?_
  intro last id l forms
  obtain ⟨ts,tr,leaves,seq,results⟩ := typed_walk (k := 997) (sized shape v).2.2 l (by decide) forms
  exact ⟨ts,tr,_,leaves,rfl,seq,fun n => results n (RelatedEnv.start "n" n last)⟩

def nested (q : Int) : List SExpr :=
  [result 115 1,anyAt ⟨125,175⟩ [shifted 126 q,result 164 1],result 175 0]

def nestedLeaves (q : Int) : List Arm :=
  [.lit 115 1,.shift 126 q,.lit 164 1,.lit 175 0]

private theorem nested_shape (q : Int) : Forest (nested q) (nestedLeaves q) :=
  .leaf (.lit 115 1) (.fork ⟨125,175⟩
    (.leaf (.shift 126 q) (.leaf (.lit 164 1) .nil)) (.leaf (.lit 175 0) .nil))

/-- The failing nested arm has a successful sibling within the
choice and two outside it. All three survive only as raw results. -/
theorem Forest.control :
    ∃ src t as leaves, Valid (graph [] (choice (nested i64min))) "demo" src ∧
      Corresponds (graph [] (choice (nested i64min))) src (recordings (nestedLeaves i64min)) t ∧
      sourceReach src (row "n" i64min) ∧
      events src.layout i64min 15 (nested i64min) =
        [([row "n" 1],false),([],true),([row "n" 1],false),([row "n" 0],false)] ∧
      expansion (successors src (row "n" i64min)) = none ∧
      t.model.M.next = .any as ∧ Returns as leaves ∧
      leaves.map (t.model.M.evA (targetEnv i64min)) =
        [([.int 1],false),([],true),([.int 1],false),([.int 0],false)] ∧
      t.model.M.evA (targetEnv i64min) t.model.M.next = ([.int 1,.int 1,.int 0],true) ∧
      ¬ SafeC t.model.M := by
  have start : observed (graph [] (choice (nested i64min))) 0
      ([row "n" 1,row "n" i64min,row "n" 1,row "n" 0],false) := by
    rw [observed_iff]
    decide +kernel
  obtain ⟨src,v,first⟩ := start
  have shape := nested_shape i64min
  obtain ⟨t,c,_,_,out,⟨as,leaves,actual,seq,each⟩,iff⟩ := shape.safety v
  obtain ⟨reset,_,_,pred⟩ := ScalarDemo.fixed v
  refine ⟨src,t,as,leaves,v,c,?_,shape.parts v i64min,?_,actual,seq,each i64min,out i64min,?_⟩
  · have zero : sourceReach src (row "n" 0) := by
      apply Reachable.init
      rw [reset]
      exact ⟨⟨_,rfl,.head _⟩,(pred 0).1⟩
    refine .step zero (.inl ?_)
    rw [first]
    exact ⟨⟨_,rfl,.tail _ (.head _)⟩,(pred _).1⟩
  · rw [shape.raw v]
    rfl
  · exact fun h => (by decide : i64min ≠ 0) (iff.mp h _ (.tail _ (.head _)))

end Flat

/-- Both legal orders retain the specified recordings and the position
of each success or error in the accepted action. Only the combined
result forgets which arm failed. -/
theorem ArmOrder.safety {req : InputFile} (v : Valid (ArmOrder.graphOfFor req o q b) req.key src) :
    ∃ t, Corresponds (name := req.key) (ArmOrder.graphOfFor req o q b) src o.recordings t ∧ t.model.M.GlobalC ∧
      ReachTransport src t.model.M ∧
      (∀ n, t.model.M.evA (targetEnv n) t.model.M.next =
        ((o.outputs q b n).1.map Val.int,(o.outputs q b n).2)) ∧
      (∃ as, t.model.M.next = .any as ∧ ∀ n : Int,
        as.map (t.model.M.evA (targetEnv n)) = (o.pair (n+q) b).map Order.typed) ∧
      (SafeC t.model.M ↔ q = 0 ∧ b < 2) := by
  obtain ⟨t,c,global,paths,iff⟩ := (o.traversal q b).scalar_safety v
  refine ⟨t,c,global,paths,fun n => c.outcome (ArmOrder.raw v n),
    retained_parts Order.raw Order.typed same_one (labels := fun n => o.pair (n+q) b)
      v (o.traversal q b) (ArmOrder.parts v) c,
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
theorem safety {req : InputFile} (v : Valid (requestFor req q b) req.key src) :
    ∃ t, Corresponds (name := req.key) (requestFor req q b) src writes t ∧ t.model.M.GlobalC ∧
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

namespace Gate
open ChoiceList LocalTail

/-- The body can have many leaves. Keep both siblings outside the guard. -/
def wrap (p : Nat) (e : SExpr) := ChoiceList.blockAt ⟨125,p⟩ ([.require chainGuard ⟨127,150⟩],e)
def arms (p : Nat) (e : SExpr) := [result 115 (-3),wrap p e,result p 1]
def logs (p : Nat) (ps : TypeWrites) := (returned p ++ (ps ++ guardWrites)) ++ returned 115

variable {p : Nat} {e : SExpr} {ps : TypeWrites}

private def Run (e : SExpr) (ps : TypeWrites) : Prop :=
  ∀ {s h id st}, Slots s h id st ps → h.2.selfParam.isSome = true →
    (stepAt 99996 e (.def_ id)).run st = .ok ((),save id (headerKey h) st ps)

private theorem guarded_run (run : Run e ps) (a : Slots s h id st (ps ++ guardWrites))
    (self : h.2.selfParam.isSome = true) :
    (stepBranchAt 99998 (wrap p e) (.def_ id)).run st =
      .ok ((),save id (headerKey h) st (ps ++ guardWrites)) := by
  obtain ⟨before,after⟩ := a.pushScope.split
  have req : (stepStmtAt 99996 (.require chainGuard ⟨127,150⟩)).run (inScope [] st) =
      .ok ((),save id (headerKey h) (inScope [] st) guardWrites) := by
    rw [stepStmtAt]
    simp only [StateT.run_bind,Recording.chain_test 99962 before self]
    rfl
  have tail := run after self
  rw [Recording.save_scope] at req tail
  rw [Recording.save_scope] at tail
  rw [stepBranchAt]
  change (stepBlockAt 99997 (.mk [.require chainGuard ⟨127,150⟩] e
    ⟨125,p⟩) (.def_ id)).run st = _
  rw [stepBlockAt,arm_scope]
  unfold inScope at req tail
  simp only [List.forIn_cons,List.forIn_nil,StateT.run_bind,StateT.run_pure,
    req,ok_bind,pure_bind,tail]
  rw [show save id (headerKey h) st (ps ++ guardWrites) =
    save id (headerKey h) (save id (headerKey h) st guardWrites) ps by
      simp only [Mixed.save,List.foldr_append]]
  rfl

private theorem visit (run : Run e ps) : Flat.VisitWrites 99968 (arms p e) (logs p ps) := by
  intro s h id st slots self
  unfold logs at slots ⊢
  obtain ⟨first,rest⟩ := slots.split
  obtain ⟨second,third⟩ := rest.split
  have x := literal_run 115 (-3) 99970 first self
  have y := guarded_run (p := p) run second self
  have z := literal_run p 1 99970 third self
  simp only [arms,visitAt,List.forIn_cons,List.forIn_nil,StateT.run_bind,x,y,z,
    ok_bind,StateT.run_pure,pure_bind]
  simp only [Mixed.save,List.foldr_append]
  rfl

private theorem trace (limit : p + 10 < 230)
    (fit : Fits ⟨151,p⟩ ⟨ps,[]⟩) (room : 151 < p) (run : Run e ps)
    (form : ∀ {id st}, Mixed.Reads id (Capture.stepCx st) ps → Dispatch st →
      Body id "n" (Capture.stepCx st) Γ 14 995 [] e) :
    Trace [] (choice (arms p e)) (logs p ps) := by
  have first : Fits ⟨115,151⟩ ⟨guardWrites ++ returned 115,[]⟩ := by
    constructor <;> constructor <;> simp [guardWrites,sumWrites,flatWrites,returned,
      Mixed.Distinct,List.pairwise_cons,Syntax.Inside,Span.mk.injEq]
  have last : Fits ⟨p,p+10⟩ ⟨returned p,[]⟩ := by
    constructor <;> constructor <;> simp [returned,Mixed.Distinct,List.pairwise_cons,
      Syntax.Inside,Span.mk.injEq]
  have mid := fit.concat (outer := ⟨151,233⟩) last
    (by unfold Syntax.Inside; dsimp; omega) (by unfold Syntax.Inside; dsimp; omega) (Nat.le_refl _)
  have total := first.concat (outer := ⟨89,233⟩) mid
    (by unfold Syntax.Inside; decide) (by unfold Syntax.Inside; decide) (Nat.le_refl _)
  constructor
  · simpa only [logs,LocalTail.Writes.thenWrite,List.append_assoc] using total.1
  · constructor <;> simp
  · intro s id st slots
    have run := Flat.visit_choice (visit run) ⟨114,230⟩ slots.pushScope rfl
    rw [Recording.save_scope] at run
    unfold inScope at run
    change (stepBlockAt 100000 (.mk [] (anyAt ⟨114,230⟩ (arms p e)) ⟨112,233⟩) (.def_ id)).run st = _
    rw [stepBlockAt,arm_scope,List.forIn_nil,StateT.run_bind,StateT.run_pure,pure_bind,run]
    rfl
  · intro id st hits disp _
    obtain ⟨rest,left⟩ := List.forall_mem_append.mp hits
    obtain ⟨right,mid⟩ := List.forall_mem_append.mp rest
    obtain ⟨ret,test⟩ := List.forall_mem_append.mp mid
    apply Body.any
    intro a mem
    simp only [arms,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl
    · exact .ret _ _ rfl (left _ (.head _)) (.lit (-3) (disp _ (by unfold Syntax.Inside; decide)))
    · have base := test (⟨128,132⟩,.state) (by simp [guardWrites,sumWrites,flatWrites])
      obtain ⟨_,sum⟩ := sum_form 9 982 (id := id) base disp
      refine .block _ _ (.require _ (.lt _ sum (.lit 0 ?_) ?_ ?_) (form ret disp))
      all_goals apply disp; unfold Syntax.Inside; decide
    · exact .ret _ _ rfl (right _ (.head _)) (.lit 1 (disp _ (by unfold Syntax.Inside; dsimp; omega)))

private theorem input {req : InputFile} (v : Valid (graphAt req [] (choice (arms p e))) req.key src) :
    InputIn src.layout [("self",.state)] 1 14 e := by
  have start := (Flat.root_inputs v).2.2 (wrap p e) (.tail _ (.head _))
  obtain ⟨_,check,size⟩ := InputIn.block (p := ⟨125,p⟩)
    (b := ([.require chainGuard ⟨127,150⟩],e)) start
  obtain ⟨_,_,_,req,loop,_,t,tail,smaller⟩ := statement_loop_tail check
  simp only [List.forIn_cons,Option.bind_eq_bind,Option.bind_eq_some_iff] at loop
  obtain ⟨_,hit,rest⟩ := loop
  obtain ⟨_,_,rfl⟩ := req _ _ _ _ _ hit
  simp only [List.forIn_nil,pure,Option.some.injEq] at rest
  subst_vars
  exact ⟨t,tail,by omega⟩

def status (n : Int) : Option Bool :=
  if i64 (n+1) && i64 (n+1+1) then some (decide (n+1+1 < 0)) else none

private theorem test (s : Schema) (n : Int) :
    value s true 14 (receiver "n" n) (some .bool) chainGuard =
      (status n).map (fun b => Value.scalar (.bool b)) := by
  simp only [chainGuard,outerSum,firstSum,Witness.field,Witness.ident,
    value,receiver,row,List.lookup]
  simp only [List.lookup,beq_self_eq_true,Option.bind_eq_bind,Option.bind_some,pure,
    show (_root_.Surface.BinaryOp.add == .and) = false by rfl,
    show (_root_.Surface.BinaryOp.lt == .and) = false by rfl,
    Bool.false_and,Bool.false_eq_true,↓reduceIte,applyBinary,
    show checked 1 = some (.scalar (.int 1)) by rfl,
    show checked 0 = some (.scalar (.int 0)) by rfl]
  cases a : i64 (n+1) <;> simp [checked,status,a]
  cases i64 (n+1+1) <;> simp

private theorem shift_range {src : Source} {q : Int} (start : sourceReach src (row "n" (-3)))
    (next : ∀ n, sourceReach src (row "n" n) → i64 n = true → n ≤ -3 →
      sourceReach src (row "n" (n+q)) ∧ i64 (n+q) = true)
    (upper : -3 + q < 2) : 0 ≤ q ∧ q ≤ 4 := by
  by_cases neg : q < 0
  · have stuck := stationary (q := q) (P := fun i =>
        sourceReach src (row "n" (-3+i)) ∧ i ≤ 0 ∧ i64 (-3+i) = true)
      ⟨by simpa using start,by decide,rfl⟩
      (by
        rintro i ⟨r,le,fit⟩
        obtain ⟨succ,bound⟩ := next _ r fit (by omega)
        rw [← Int.add_assoc]
        exact ⟨succ,by omega,bound⟩)
      (by
        rintro i ⟨_,le,fit⟩
        simp only [i64,Bool.and_eq_true,decide_eq_true_eq] at fit ⊢
        omega)
    omega
  · omega

end Gate

namespace GuardedShift
open ChoiceList

/-- A single receiver shift behind a strict, checked receiver guard.
At reset only the two literals run. The first reaches an enabled state. -/
def middle (q : Int) : SExpr :=
  .mk (.block (.mk [.require chainGuard ⟨127,150⟩] (shifted 153 q) ⟨125,194⟩)) ⟨125,194⟩

def steps (q : Int) := [result 115 (-3),middle q,result 194 1]
def modelAtFile (req : InputFile) (q : Int) := graphAt req [] (choice (steps q))
def modelOf (q : Int) := modelAtFile .demo q
def marks := shiftedWrites 153 ++ guardWrites
def writes := (returned 194 ++ marks) ++ returned 115

theorem traversal (q : Int) : Trace [] (choice (steps q)) writes := by
  refine Gate.trace (p := 194) (e := shifted 153 q) (ps := shiftedWrites 153)
    (by decide) ?_ (by decide) ?_ ?_
  · constructor <;> constructor <;> simp [shiftedWrites,shiftMarks,
      Mixed.Distinct,List.pairwise_cons,Syntax.Inside,Span.mk.injEq]
  · intro s h id st slots self
    exact return_run 99988 153 191 (shift_run 153 q self slots.fields) (by decide) slots
  · intro id st ret disp
    have state := ret _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    refine .ret _ _ rfl (ret _ (.head _))
      (.op _ true (.field (Δ := Γ) (Witness.ident "n" 165) rfl rfl state)
        (.lit q ?_) ?_ ?_)
    all_goals apply disp; simp [Syntax.Inside,Expr.sp,Witness.field]

theorem fits {req : InputFile} (v : Valid (modelAtFile req q) req.key src) : i64 q = true := by
  have fields := (Witness.select_methods (i := implementation [] (choice (steps q))) (template v)).fields
  obtain ⟨_,tail,_⟩ := Gate.input (p := 194) (e := shifted 153 q) v
  obtain ⟨_,sum⟩ := field_input fields tail
  obtain ⟨_,_,_,_,_,operand,_⟩ := sum_input (.inl rfl) sum
  exact literal_fit operand

/-- None is disabled. A checked failure is represented by the first
out-of-range sum, so both additions in the guard precede the body. -/
def attempt (q n : Int) : Option Int :=
  if i64 (n+1) then
    if i64 (n+1+1) then
      if n+1+1 < 0 then some (n+q) else none
    else some (n+1+1)
  else some (n+1)

def labels (q n : Int) := [some (-3),attempt q n,some 1]
def before : Option Int → Raw
  | none => ([],false)
  | some i => Order.raw i

def after : Option Int → List Val × Bool
  | none => ([],false)
  | some i => Order.typed i

private theorem convert {i out} (h : Same "n" (before i) out) : out = after i := by
  cases i with
  | some i => exact same_one (i := i) h
  | none =>
    obtain ⟨xs,rows,vals,err⟩ := h
    simp [before] at rows
    subst xs
    exact Prod.ext vals err.symm

private theorem evaluate (fields : s.fields = [("n",.int)]) (fq : i64 q = true) (n : Int) :
    action s true 15 (receiver "n" n) (middle q) = before (attempt q n) := by
  have tail : action s true 14 (receiver "n" n) (shifted 153 q) = Order.raw (n+q) :=
    emit fields (shift_value 10 n 153 fq)
  unfold middle
  rw [action,statements,Gate.test]
  cases a : i64 (n+1) <;> simp [Gate.status,attempt,a,before,Order.raw]
  cases b : i64 (n+1+1) <;> simp [b]
  by_cases c : n+1+1 < 0 <;> simp [c]
  exact tail

theorem parts {req : InputFile} (v : Valid (modelAtFile req q) req.key src) (n : Int) :
    (steps q).map (action src.layout true 15 (receiver "n" n)) = (labels q n).map before := by
  have fields := (Witness.select_methods (i := implementation [] (choice (steps q))) (template v)).fields
  have lit (p : Nat) (b : Int) : action src.layout true 15 (receiver "n" n) (result p b) =
      Order.raw b := emit (e := .mk (.int b) ⟨p+7,p+8⟩) fields rfl
  simp only [steps,labels,List.map_cons,List.map_nil,lit,evaluate fields (fits v) n,before]

def outputs (q n : Int) : List Int × Bool :=
  match attempt q n with
  | none => ([-3,1],false)
  | some i => if i64 i then ([-3,i,1],false) else ([-3,1],true)

theorem raw {req : InputFile} (v : Valid (modelAtFile req q) req.key src) (n : Int) :
    successors src (row "n" n) = ((outputs q n).1.map (row "n"),(outputs q n).2) := by
  rw [selected_execute (ss := []) (e := choice (steps q)) v]
  have eq := congrArg (List.foldr combine ([],false)) (parts v n)
  rw [List.foldr_map] at eq
  refine eq.trans ?_
  unfold labels outputs
  cases attempt q n with
  | none => rfl
  | some i =>
    simp only [List.map_cons,List.map_nil,before,Order.raw]
    cases i64 i <;> rfl

private theorem enabled {n : Int} (fit : i64 n = true) (low : n ≤ -3) :
    attempt q n = some (n+q) := by
  have both : i64 (n+1) = true ∧ i64 (n+1+1) = true := by
    simp only [i64,Bool.and_eq_true,decide_eq_true_eq] at fit ⊢
    omega
  simp [attempt,both.1,both.2,show n+1+1 < 0 by omega]

private theorem first {req : InputFile} (v : Valid (modelAtFile req q) req.key src) : sourceReach src (row "n" (-3)) := by
  obtain ⟨reset,_,_,pred⟩ := ScalarDemo.fixed (ss := []) (e := choice (steps q)) v
  have zero : sourceReach src (row "n" 0) := by
    apply Reachable.init
    rw [reset]
    exact ⟨⟨_,rfl,.head _⟩,(pred 0).1⟩
  refine .step zero (.inl ?_)
  rw [raw v]
  exact ⟨⟨[row "n" (-3),row "n" 1],rfl,.head _⟩,(pred _).1⟩

private theorem interval (good : 0 ≤ q ∧ q ≤ 4) {n : Int} (lo : -3 ≤ n) (hi : n ≤ 1) :
    (outputs q n).2 = false ∧ (outputs q n).1 ≠ [] ∧
      ∀ i ∈ (outputs q n).1, -3 ≤ i ∧ i ≤ 1 := by
  by_cases edge : n = -3
  · subst n
    have fits : i64 (-3+q) = true := by
      simp only [i64,Bool.and_eq_true,decide_eq_true_eq]
      omega
    simp [outputs,enabled (n := -3) rfl (by decide),fits]
    omega
  · have closed : attempt q n = none := by
      have both : i64 (n+1) = true ∧ i64 (n+1+1) = true := by
        simp only [i64,Bool.and_eq_true,decide_eq_true_eq]
        omega
      simp [attempt,both.1,both.2,show ¬ n+1+1 < 0 by omega]
    simp [outputs,closed]

/-- Negative shifts stay enabled until arithmetic fails. For positive
shifts the guard cuts the orbit short, so stationarity is unnecessary. -/
private theorem source_safe {req : InputFile} (v : Valid (modelAtFile req q) req.key src) :
    (∀ r, sourceReach src r →
      predicate src.layout src.invariant r = some true ∧
      ∃ rows, expansion (successors src r) = some rows ∧ rows ≠ []) ↔
    0 ≤ q ∧ q ≤ 4 := by
  obtain ⟨reset,_,_,pred⟩ := ScalarDemo.fixed (ss := []) (e := choice (steps q)) v
  constructor
  · intro safe
    have next (n : Int) (r : sourceReach src (row "n" n)) (fit : i64 n = true) (low : n ≤ -3) :
        sourceReach src (row "n" (n+q)) ∧ i64 (n+q) = true := by
      obtain ⟨_,rows,done,_⟩ := safe _ r
      rw [raw v,outputs,enabled fit low] at done
      cases add : i64 (n+q) with
      | false => simp [add,expansion] at done
      | true =>
        refine ⟨.step r (.inl ?_),rfl⟩
        simp only [raw v,outputs,enabled fit low,add,↓reduceIte]
        exact ⟨⟨[row "n" (-3),row "n" (n+q),row "n" 1],rfl,.tail _ (.head _)⟩,(pred _).1⟩
    have start := first v
    have inv := (safe _ (next (-3) start rfl (by decide)).1).1
    have upper := of_decide_eq_true (Option.some.inj ((pred _).2.symm.trans inv))
    exact Gate.shift_range start next upper
  · intro good
    have closed (r) (reach : sourceReach src r) : ∃ n, r = row "n" n ∧ -3 ≤ n ∧ n ≤ 1 := by
      induction reach with
      | init init =>
        obtain ⟨⟨_,done,mem⟩,_⟩ := init
        rw [reset] at done
        cases done
        exact ⟨0,List.mem_singleton.mp mem,by decide,by decide⟩
      | step _ edge ih =>
        rcases edge with ⟨⟨_,done,mem⟩,_⟩ | rfl
        · obtain ⟨n,rfl,lo,hi⟩ := ih
          obtain ⟨clean,_,bounds⟩ := interval good lo hi
          rw [raw v] at done
          simp [expansion,clean] at done
          cases done
          obtain ⟨i,inside,rfl⟩ := List.mem_map.mp mem
          exact ⟨i,rfl,bounds i inside⟩
        · exact ih
    intro r reach
    obtain ⟨n,rfl,lo,hi⟩ := closed r reach
    obtain ⟨clean,nonempty,_⟩ := interval good lo hi
    rw [(pred n).2,decide_eq_true (by omega),raw v]
    exact ⟨rfl,(outputs q n).1.map (row "n"),by simp [expansion,clean],by simp [nonempty]⟩

theorem safety {req : InputFile} (v : Valid (modelAtFile req q) req.key src) :
    ∃ t, Corresponds (name := req.key) (modelAtFile req q) src writes t ∧ t.model.M.GlobalC ∧
      ReachTransport src t.model.M ∧
      (∀ n, t.model.M.evA (targetEnv n) t.model.M.next =
        ((outputs q n).1.map Val.int,(outputs q n).2)) ∧
      (∃ as, t.model.M.next = .any as ∧ ∀ n : Int,
        as.map (t.model.M.evA (targetEnv n)) = (labels q n).map after) ∧
      (SafeC t.model.M ↔ 0 ≤ q ∧ q ≤ 4) := by
  have trace := traversal q
  obtain ⟨t,c,global,paths,iff⟩ := trace.scalar_safety v
  exact ⟨t,c,global,paths,fun n => c.outcome (raw v n),
    retained_parts before after convert (labels := labels q) v trace (parts v) c,
    iff.symm.trans (source_safe v)⟩

/-- Reset is clean in both models. A nonstationary shift is safe and
duplicates the last literal. Underflow at the same reachable input
keeps both siblings in the raw list but rules out expansion. -/
theorem control :
    (∃ src t, Valid (modelOf 4) "demo" src ∧ Corresponds (modelOf 4) src writes t ∧
      sourceReach src (row "n" (-3)) ∧
      t.model.M.evA (targetEnv (-3)) t.model.M.next = ([.int (-3),.int 1,.int 1],false) ∧
      SafeC t.model.M) ∧
    (∃ src t as, Valid (modelOf i64min) "demo" src ∧ Corresponds (modelOf i64min) src writes t ∧
      sourceReach src (row "n" (-3)) ∧ t.model.M.next = .any as ∧
      as.map (t.model.M.evA (targetEnv 0)) = [([.int (-3)],false),([],false),([.int 1],false)] ∧
      as.map (t.model.M.evA (targetEnv (-3))) = [([.int (-3)],false),([],true),([.int 1],false)] ∧
      successors src (row "n" (-3)) = ([row "n" (-3),row "n" 1],true) ∧
      expansion (successors src (row "n" (-3))) = none ∧ ¬ SafeC t.model.M) := by
  constructor
  · have start : observed (modelOf 4) 0 ([row "n" (-3),row "n" 1],false) := by
      rw [observed_iff]
      decide +kernel
    obtain ⟨src,v,_⟩ := start
    obtain ⟨t,c,_,_,out,_,iff⟩ := safety v
    exact ⟨src,t,v,c,first v,out (-3),iff.mpr (by decide)⟩
  · have start : observed (modelOf i64min) 0 ([row "n" (-3),row "n" 1],false) := by
      rw [observed_iff]
      decide +kernel
    obtain ⟨src,v,_⟩ := start
    obtain ⟨t,c,_,_,_,⟨as,actual,each⟩,iff⟩ := safety v
    refine ⟨src,t,as,v,c,first v,actual,each 0,each (-3),raw v (-3),?_,
      fun h => (by decide : ¬ 0 ≤ i64min) (iff.mp h).1⟩
    rw [raw v]
    rfl

end GuardedShift

namespace Flat.Gated
open ChoiceList LocalTail

def tree (es : List SExpr) := anyAt ⟨151,218⟩ es
def steps (es : List SExpr) := Gate.arms 219 (tree es)
def modelAtFile (req : InputFile) (es : List SExpr) := graphAt req [] (choice (steps es))
def modelOf (es : List SExpr) := modelAtFile .demo es
def writes (xs : List Arm) := Gate.logs 219 (recordings xs)

def writesAt (w : Nat → Nat) (xs : List Arm) := Gate.logs 219 (recordingsAt w xs)

variable {w : Nat → Nat} {es : List SExpr} {xs : List Arm}

private theorem walk {req : InputFile} (shape : ForestAt w es xs) (v : Valid (modelAtFile req es) req.key src) :
    Sized w 13 es xs ∧ OrderedIn ⟨151,218⟩ 152 es := by
  have fields := (Witness.select_methods (i := implementation [] (choice (steps es))) (template v)).fields
  have input := Gate.input (p := 219) (e := tree es) v
  have children := (InputIn.children (p := ⟨151,218⟩) (es := es) input).2.2
  have located := (header_ranges v.2.1 (f := sourceAt req (implementation [] (choice (steps es)))) rfl).1
    (stepHeader [] (choice (steps es))) (.tail _ (.head _))
  have ranges := choice_ranges (p := ⟨114,230⟩) (es := steps es)
    (located.tail (stmts := []) (b := ⟨112,233⟩) rfl)
  have sub := ranges.block (b := ⟨125,219⟩) (ss := [.require chainGuard ⟨127,150⟩])
    (e := tree es) (.tail _ (.head _))
  exact ⟨size_walk (j := 2) shape fields children (by decide),choice_ranges sub.1⟩

theorem traversalAt {req : InputFile} (shape : ForestAt w es xs) (v : Valid (modelAtFile req es) req.key src) :
    Trace [] (choice (steps es)) (writesAt w xs) := by
  obtain ⟨size,ranges⟩ := walk shape v
  refine Gate.trace (p := 219) (e := tree es) (ps := recordingsAt w xs)
    (by decide) ?_ (by decide) ?_ ?_
  · exact Sequential.widen (placed size ranges) (by unfold Syntax.Inside; decide)
  · intro s h id st slots self
    exact visit_choice (visit (m := 99965) size (by decide)) _ slots self
  · intro id st hits disp
    exact .any _ es (forms size ranges (by decide) (by decide) (by decide) hits disp)

def select {α} (failure : α) (body : List α) : Option Bool → List α
  | none => [failure]
  | some false => []
  | some true => body

/-- Expose the leaves only on a successful guard. A failed guard
occupies one position, independently of the number of children. -/
def sourceEvents (s : Schema) (es : List SExpr) (n : Int) :=
  select ([],true) (events s n 13 es)
    (match value s true 14 (receiver "n" n) (some .bool) chainGuard with
     | some (.scalar (.bool b)) => some b
     | _ => none)

def targetEvents (cfg : Cfg) (g : TypedTLA.Expr) (leaves : List TypedTLA.Action) (n : Int) :=
  select ([],true) (leaves.map (evalActionM cfg (targetEnv n)))
    (match evalM cfg .empty (targetEnv n) g with
     | .ok (.bool b) => some b
     | _ => none)

theorem partsAt {req : InputFile} (shape : ForestAt w es xs) (v : Valid (modelAtFile req es) req.key src) (n : Int) :
    sourceEvents src.layout es n =
      select ([],true) ((labels xs n).map Order.raw) (Gate.status n) := by
  have fields := (Witness.select_methods (i := implementation [] (choice (steps es))) (template v)).fields
  rw [sourceEvents,Gate.test,(execute_forest (walk shape v).1 fields n).1]
  cases Gate.status n <;> rfl

def inner (xs : List Arm) (n : Int) : List Int × Bool :=
  match Gate.status n with
  | none => ([],true)
  | some false => ([],false)
  | some true => Flat.outputs xs n

def outputs (xs : List Arm) (n : Int) :=
  ((-3) :: (inner xs n).1 ++ [1],(inner xs n).2)

private theorem middle {req : InputFile} (shape : ForestAt w es xs) (v : Valid (modelAtFile req es) req.key src) (n : Int) :
    action src.layout true 15 (receiver "n" n) (Gate.wrap 219 (tree es)) =
      ((inner xs n).1.map (row "n"),(inner xs n).2) := by
  have fields := (Witness.select_methods (i := implementation [] (choice (steps es))) (template v)).fields
  have run : action src.layout true 14 (receiver "n" n) (tree es) =
      ((Flat.outputs xs n).1.map (row "n"),(Flat.outputs xs n).2) :=
    (execute_forest (walk shape v).1 fields n).2.trans (collect _)
  unfold Gate.wrap ChoiceList.blockAt inner
  rw [action,statements,Gate.test]
  cases Gate.status n with
  | none => rfl
  | some b => cases b; rfl; exact run

theorem rawAt {req : InputFile} (shape : ForestAt w es xs) (v : Valid (modelAtFile req es) req.key src) (n : Int) :
    successors src (row "n" n) = ((outputs xs n).1.map (row "n"),(outputs xs n).2) := by
  have fields := (Witness.select_methods (i := implementation [] (choice (steps es))) (template v)).fields
  have left := leaf_result (.lit 115 (-3)) n 11 fields rfl
  have right := leaf_result (.lit 219 1) n 11 fields rfl
  rw [selected_execute (ss := []) (e := choice (steps es)) v]
  change combine (action src.layout true 15 (receiver "n" n) (Arm.lit 115 (-3)).code)
    (combine (action src.layout true 15 (receiver "n" n) (Gate.wrap 219 (tree es)))
      (combine (action src.layout true 15 (receiver "n" n) (Arm.lit 219 1).code) ([],false))) = _
  rw [left,right,middle shape v n]
  simp [combine,outputs,Arm.atState,Order.raw,show i64 (-3) = true by rfl,show i64 1 = true by rfl]

theorem retainedAt {req : InputFile} {t : TFull} (shape : ForestAt w es xs)
    (v : Valid (modelAtFile req es) req.key src) (c : Corresponds (name := req.key) (modelAtFile req es) src (writesAt w xs) t) :
    ∃ a g as z leaves, t.model.M.next = .any [a,.req g (.any as),z] ∧ Returns as leaves ∧
      ∀ n, evalActionM t.model.M.cfg (targetEnv n) a = ([.int (-3)],false) ∧
        evalActionM t.model.M.cfg (targetEnv n) z = ([.int 1],false) ∧
        targetEvents t.model.M.cfg g leaves n =
          select ([],true) ((labels xs n).map Order.typed) (Gate.status n) := by
  refine retained_choice (fun next cfg =>
    ∃ a g as z leaves, next = .any [a,.req g (.any as),z] ∧ Returns as leaves ∧
      ∀ n, evalActionM cfg (targetEnv n) a = ([.int (-3)],false) ∧
        evalActionM cfg (targetEnv n) z = ([.int 1],false) ∧
        targetEvents cfg g leaves n =
          select ([],true) ((labels xs n).map Order.typed) (Gate.status n))
    v (traversalAt shape v) c ?_
  intro last id layout form
  obtain ⟨a,left,pre⟩ := (form _ (.head _)).preserves layout
  obtain ⟨z,right,post⟩ := (form _ (.tail _ (.tail _ (.head _)))).preserves layout
  have mid := form _ (.tail _ (.head _))
  unfold Gate.wrap ChoiceList.blockAt at mid
  cases mid with
  | block _ _ body =>
    cases body with
    | require _ test tail =>
      cases tail with
      | any _ _ children =>
        obtain ⟨ts,sub,leaves,seq,each⟩ :=
          typed_walk (k := 992) (walk shape v).1 layout (by decide) children
        rename_i guardTerm
        have guarded : stepTr Γ (Capture.stepCx last) 997 (Gate.wrap 219 (tree es)) =
            .ok (Ta.req guardTerm (Ta.any ts)) := by
          unfold stepTr Gate.wrap ChoiceList.blockAt tree anyAt
          simp only [trA.eq_def,trBlockA.eq_def,trAny.eq_def,test.translate layout]
          unfold stepTr at sub
          rw [sub]
          rfl
        refine ⟨[a,Ta.req guardTerm (Ta.any ts),z],?_,a.a,guardTerm.e,_,z.a,leaves,rfl,seq,?_⟩
        · unfold blockTr at left right
          rw [trBlockA.eq_def] at left right
          simp only [steps,Gate.arms,List.mapM_cons,List.mapM_nil,guarded]
          change stepTr Γ (Capture.stepCx last) 997 (result 115 (-3)) = .ok a at left
          change stepTr Γ (Capture.stepCx last) 997 (result 219 1) = .ok z at right
          rw [left,right]
          rfl
        · intro n
          have env := RelatedEnv.start "n" n last
          have x := pre env
          have y := post env
          change Same "n" (action _ true 15 _ (Arm.lit 115 (-3)).code) _ at x
          change Same "n" (action _ true 15 _ (Arm.lit 219 1).code) _ at y
          rw [leaf_result _ _ 11 layout.fields rfl] at x y
          refine ⟨same_one x,same_one y,?_⟩
          have cond := test.evaluate src.layout env
          rw [Gate.test] at cond
          rw [targetEvents,each n env]
          generalize evalM elabCfg .empty (targetEnv n) guardTerm.e = resultGuard at cond ⊢
          cases h : Gate.status n with
          | none => rw [h] at cond; cases cond; rfl
          | some b => rw [h] at cond; cases cond; rfl

/-- Under the invariant, the guard sums always fit. The active
subtree is exactly the one entered at origins at most -3. -/
private def active (xs : List Arm) (n : Int) :=
  Arm.lit 115 (-3) :: ((if n ≤ -3 then xs else []) ++ [.lit 219 1])

private theorem complete {req : InputFile} {n : Int} {rows} (shape : ForestAt w es xs)
    (v : Valid (modelAtFile req es) req.key src) (fit : i64 n = true) (ok : n < 2) :
    expansion (successors src (row "n" n)) = some rows ↔
      (∀ a ∈ active xs n, i64 (a.atState n) = true) ∧
        rows = (labels (active xs n) n).map (row "n") := by
  have both : i64 (n+1) = true ∧ i64 (n+1+1) = true := by
    simp only [i64,Bool.and_eq_true,decide_eq_true_eq] at fit ⊢
    omega
  have agree : outputs xs n = Flat.outputs (active xs n) n := by
    by_cases low : n ≤ -3
    · simp [outputs,inner,Gate.status,both.1,both.2,show n+1+1 < 0 by omega,
        active,low,Flat.outputs,labels,Arm.atState,show i64 (-3) = true by rfl,
        show i64 1 = true by rfl,List.filter_append]
    · simp [outputs,inner,Gate.status,both.1,both.2,show ¬ n+1+1 < 0 by omega,
        active,low,Flat.outputs,labels,Arm.atState,show i64 (-3) = true by rfl,
        show i64 1 = true by rfl]
  rw [rawAt shape v,agree]
  exact complete_outputs

def allowed : Arm → Prop
  | .lit _ b => b < 2
  | .shift _ q => 0 ≤ q ∧ q ≤ 4

private theorem first {req : InputFile} (v : Valid (modelAtFile req es) req.key src) (shape : ForestAt w es xs) :
    sourceReach src (row "n" (-3)) := by
  obtain ⟨reset,_,_,pred⟩ := ScalarDemo.fixed (ss := []) (e := choice (steps es)) v
  have zero : sourceReach src (row "n" 0) := by
    apply Reachable.init
    rw [reset]
    exact ⟨⟨_,rfl,.head _⟩,(pred 0).1⟩
  refine .step zero (.inl ?_)
  rw [rawAt shape v]
  exact ⟨⟨[row "n" (-3),row "n" 1],rfl,.head _⟩,(pred _).1⟩

private theorem source_safe {req : InputFile} (shape : ForestAt w es xs) (v : Valid (modelAtFile req es) req.key src) :
    (∀ r, sourceReach src r →
      predicate src.layout src.invariant r = some true ∧
      ∃ rows, expansion (successors src r) = some rows ∧ rows ≠ []) ↔
    ∀ a ∈ xs, allowed a := by
  obtain ⟨reset,_,_,pred⟩ := ScalarDemo.fixed (ss := []) (e := choice (steps es)) v
  constructor
  · intro safe a mem
    have next (n : Int) (r : sourceReach src (row "n" n)) (fit : i64 n = true) (low : n ≤ -3) :
        sourceReach src (row "n" (a.atState n)) ∧ i64 (a.atState n) = true := by
      obtain ⟨_,rows,done,_⟩ := safe _ r
      obtain ⟨all,rfl⟩ := (complete shape v fit (by omega)).mp done
      have hit : a ∈ active xs n := by simp [active,low,mem]
      refine ⟨.step r (.inl ⟨⟨_,done,?_⟩,(pred _).1⟩),all a hit⟩
      exact List.mem_map_of_mem (List.mem_map_of_mem hit)
    have start := first v shape
    have inv := (safe _ (next (-3) start rfl (by decide)).1).1
    have upper := of_decide_eq_true (Option.some.inj ((pred _).2.symm.trans inv))
    cases a with
    | lit => exact upper
    | shift p q => exact Gate.shift_range (q := q) start next upper
  · intro good
    have step {n} (fit : i64 n = true) (ok : n < 2) (a : Arm) (mem : a ∈ active xs n) :
        i64 (a.atState n) = true ∧ a.atState n < 2 := by
      simp only [active,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at mem
      rcases mem with rfl | sub | rfl
      · exact ⟨rfl,by simp [Arm.atState]⟩
      · split at sub
        · have h := good a sub
          cases a with
          | lit p b => exact ⟨(walk shape v).1.bounds.2 _ sub,h⟩
          | shift p q =>
            change 0 ≤ q ∧ q ≤ 4 at h
            change i64 (n+q) = true ∧ n+q < 2
            simp only [i64,Bool.and_eq_true,decide_eq_true_eq] at fit ⊢
            constructor <;> omega
        · contradiction
      · exact ⟨rfl,by simp [Arm.atState]⟩
    exact closed_safe (active xs) reset (fun n => (pred n).2)
      (complete shape v) (by intro n; simp [active]) step

theorem safetyAt {req : InputFile} (shape : ForestAt w es xs) (v : Valid (modelAtFile req es) req.key src) :
    ∃ t, Corresponds (name := req.key) (modelAtFile req es) src (writesAt w xs) t ∧ t.model.M.GlobalC ∧
      ReachTransport src t.model.M ∧
      (∀ n, t.model.M.evA (targetEnv n) t.model.M.next =
        ((outputs xs n).1.map Val.int,(outputs xs n).2)) ∧
      (∃ a g as z leaves, t.model.M.next = .any [a,.req g (.any as),z] ∧ Returns as leaves ∧
        ∀ n, evalActionM t.model.M.cfg (targetEnv n) a = ([.int (-3)],false) ∧
          evalActionM t.model.M.cfg (targetEnv n) z = ([.int 1],false) ∧
          targetEvents t.model.M.cfg g leaves n =
            select ([],true) ((labels xs n).map Order.typed) (Gate.status n)) ∧
      (SafeC t.model.M ↔ ∀ a ∈ xs, allowed a) := by
  obtain ⟨t,c,global,paths,iff⟩ := (traversalAt shape v).scalar_safety v
  exact ⟨t,c,global,paths,fun n => c.outcome (rawAt shape v n),retainedAt shape v c,
    iff.symm.trans (source_safe shape v)⟩

theorem traversal {req : InputFile} (shape : Forest es xs) (v : Valid (modelAtFile req es) req.key src) :
    Trace [] (choice (steps es)) (writes xs) := by
  simpa only [writesAt,standard_recordings,writes] using traversalAt shape.atStandard v

theorem parts {req : InputFile} (shape : Forest es xs) (v : Valid (modelAtFile req es) req.key src) (n : Int) :
    sourceEvents src.layout es n =
      select ([],true) ((labels xs n).map Order.raw) (Gate.status n) := by
  exact partsAt shape.atStandard v n

theorem raw {req : InputFile} (shape : Forest es xs) (v : Valid (modelAtFile req es) req.key src) (n : Int) :
    successors src (row "n" n) = ((outputs xs n).1.map (row "n"),(outputs xs n).2) := by
  exact rawAt shape.atStandard v n

theorem retained {req : InputFile} {t : TFull} (shape : Forest es xs)
    (v : Valid (modelAtFile req es) req.key src) (c : Corresponds (name := req.key) (modelAtFile req es) src (writes xs) t) :
    ∃ a g as z leaves, t.model.M.next = .any [a,.req g (.any as),z] ∧ Returns as leaves ∧
      ∀ n, evalActionM t.model.M.cfg (targetEnv n) a = ([.int (-3)],false) ∧
        evalActionM t.model.M.cfg (targetEnv n) z = ([.int 1],false) ∧
        targetEvents t.model.M.cfg g leaves n =
          select ([],true) ((labels xs n).map Order.typed) (Gate.status n) := by
  apply retainedAt shape.atStandard v
  simpa only [writesAt,standard_recordings,writes] using c

theorem safety {req : InputFile} (shape : Forest es xs) (v : Valid (modelAtFile req es) req.key src) :
    ∃ t, Corresponds (name := req.key) (modelAtFile req es) src (writes xs) t ∧ t.model.M.GlobalC ∧
      ReachTransport src t.model.M ∧
      (∀ n, t.model.M.evA (targetEnv n) t.model.M.next =
        ((outputs xs n).1.map Val.int,(outputs xs n).2)) ∧
      (∃ a g as z leaves, t.model.M.next = .any [a,.req g (.any as),z] ∧ Returns as leaves ∧
        ∀ n, evalActionM t.model.M.cfg (targetEnv n) a = ([.int (-3)],false) ∧
          evalActionM t.model.M.cfg (targetEnv n) z = ([.int 1],false) ∧
          targetEvents t.model.M.cfg g leaves n =
            select ([],true) ((labels xs n).map Order.typed) (Gate.status n)) ∧
      (SafeC t.model.M ↔ ∀ a ∈ xs, allowed a) := by
  simpa only [writesAt,standard_recordings,writes] using safetyAt shape.atStandard v


def exampleTree (q : Int) :=
  [result 152 1,anyAt ⟨162,215⟩ [shifted 163 q,result 201 1]]

def exampleLeaves (q : Int) : List Arm := [.lit 152 1,.shift 163 q,.lit 201 1]

private theorem example_shape (q : Int) : Forest (exampleTree q) (exampleLeaves q) :=
  .leaf (.lit 152 1) (.fork _ (.leaf (.shift 163 q) (.leaf (.lit 201 1) .nil)) .nil)

/-- The reachable underflow is surrounded by equal successes inside
the guard. A failed guard instead yields one error with no leaf events. -/
theorem control :
    ∃ src t a g as z leaves, Valid (modelOf (exampleTree i64min)) "demo" src ∧
      Corresponds (modelOf (exampleTree i64min)) src (writes (exampleLeaves i64min)) t ∧
      sourceReach src (row "n" (-3)) ∧ t.model.M.next = .any [a,.req g (.any as),z] ∧
      Returns as leaves ∧ targetEvents t.model.M.cfg g leaves 0 = [] ∧
      targetEvents t.model.M.cfg g leaves (-3) =
        [([.int 1],false),([],true),([.int 1],false)] ∧
      targetEvents t.model.M.cfg g leaves SpockIR.i64max = [([],true)] ∧
      successors src (row "n" (-3)) = ([row "n" (-3),row "n" 1,row "n" 1,row "n" 1],true) ∧
      expansion (successors src (row "n" (-3))) = none ∧
      t.model.M.evA (targetEnv (-3)) t.model.M.next = ([.int (-3),.int 1,.int 1,.int 1],true) ∧
      ¬ SafeC t.model.M := by
  have start : observed (modelOf (exampleTree i64min)) 0 ([row "n" (-3),row "n" 1],false) := by
    rw [observed_iff]
    decide +kernel
  obtain ⟨src,v,_⟩ := start
  have shape := example_shape i64min
  obtain ⟨t,c,_,_,out,⟨a,g,as,z,leaves,actual,seq,each⟩,iff⟩ := safety shape v
  refine ⟨src,t,a,g,as,z,leaves,v,c,first v shape.atStandard,actual,seq,(each 0).2.2,(each (-3)).2.2,
    (each SpockIR.i64max).2.2,raw shape v (-3),?_,out (-3),?_⟩
  · rw [raw shape v]
    rfl
  · intro safe
    have bounds := iff.mp safe (.shift 163 i64min) (.tail _ (.head _))
    exact (by decide : ¬ 0 ≤ i64min) bounds.1


def extraBytes (p : Nat) := if p = 152 then 0 else 19

def twins (q : Int) := [shiftSite 152 0 4,anyAt ⟨171,217⟩ [shifted 172 q]]

def pair (q : Int) : List Arm := [.shift 152 4,.shift 172 q]

private theorem pair_shape (q : Int) : ForestAt extraBytes (twins q) (pair q) :=
  .leaf (.shift 152 4) (.fork ⟨171,217⟩ (.leaf (.shift 172 q) .nil) .nil)

/-- The first return touches the nested choice boundary. At a reachable origin the
first shift succeeds, the nested one fails, and expansion refuses the row. -/
theorem twins_control :
    ∃ src t a g as z leaves, Valid (modelOf (twins i64min)) "demo" src ∧
      Corresponds (modelOf (twins i64min)) src (writesAt extraBytes (pair i64min)) t ∧
      sourceReach src (row "n" (-3)) ∧ t.model.M.next = .any [a,.req g (.any as),z] ∧
      Returns as leaves ∧ targetEvents t.model.M.cfg g leaves 0 = [] ∧
      sourceEvents src.layout (twins i64min) (-3) = [([row "n" 1],false),([],true)] ∧
      targetEvents t.model.M.cfg g leaves (-3) = [([.int 1],false),([],true)] ∧
      targetEvents t.model.M.cfg g leaves SpockIR.i64max = [([],true)] ∧
      successors src (row "n" (-3)) = ([row "n" (-3),row "n" 1,row "n" 1],true) ∧
      expansion (successors src (row "n" (-3))) = none ∧
      t.model.M.evA (targetEnv (-3)) t.model.M.next = ([.int (-3),.int 1,.int 1],true) ∧
      ¬ SafeC t.model.M := by
  have start : observed (modelOf (twins i64min)) 0 ([row "n" (-3),row "n" 1],false) := by
    rw [observed_iff]
    decide +kernel
  obtain ⟨src,v,_⟩ := start
  have shape := pair_shape i64min
  obtain ⟨t,c,_,_,out,⟨a,g,as,z,leaves,actual,seq,each⟩,iff⟩ := safetyAt shape v
  refine ⟨src,t,a,g,as,z,leaves,v,c,first v shape,actual,seq,(each 0).2.2,
    partsAt shape v (-3),(each (-3)).2.2,(each SpockIR.i64max).2.2,
    rawAt shape v (-3),?_,out (-3),?_⟩
  · rw [rawAt shape v]
    rfl
  · intro safe
    have bounds := iff.mp safe (.shift 172 i64min) (.tail _ (.head _))
    exact (by decide : ¬ 0 ≤ i64min) bounds.1

end Flat.Gated

namespace Flat.Recursive
open ChoiceList LocalTail

def cutoff (p : Nat) (b : Int) : FieldLt :=
  ⟨⟨p+2,p+6⟩, Witness.ident "n" (p+7), ⟨p+2,p+8⟩, b, ⟨p+11,p+13⟩, ⟨p+2,p+13⟩⟩

def nest (p r : Nat) (b : Int) (cs : List SExpr) :=
  blockAt ⟨p,r+1⟩ ([.require ((cutoff p b).term .selfValue) ⟨p+1,p+14⟩],
    anyAt ⟨p+15,r⟩ cs)

abbrev Labels := Int → List Int

/-- The indices describe syntax, reverse checker visits and source-order
candidate expressions. Guarded children run only at their own origins.
No validity, lookup, execution or safety premise occurs in this grammar. -/
inductive Branches (w : Nat → Nat) : List SExpr → TypeWrites → Labels → Prop where
  | nil : Branches w [] [] (fun _ => [])
  | leaf {es ps f} (a : Arm) (rest : Branches w es ps f) :
      Branches w (codeAt w a :: es) (ps ++ marksAt w a) (fun n => a.atState n :: f n)
  | guard {cs es qs ps g f} (p r : Nat) (b : Int)
      (inside : Branches w cs qs g) (rest : Branches w es ps f) :
      Branches w (nest p r b cs :: es) (ps ++ (qs ++ (cutoff p b).marks))
        (fun n => (if n < b then g n else []) ++ f n)

/-- Legacy layouts and a recursive comparison with absolute operand sites.
The width reserves the require statement before the choice tail.
Validity checks the placement of every operand within that statement. -/
inductive Limit where
  | direct (bound : Int)
  | add (offset bound : Int)
  | sub (offset bound : Int)
  | nested (width : Nat) (g : GuardPair)

private def comparison (p : Nat) (op : _root_.Surface.BinaryOp) (q b : Int) : SExpr :=
  .mk (.binary .lt (operandAt p 19 op q) (.mk (.int b) ⟨p+39,p+40⟩)) ⟨p+7,p+40⟩

private def comparisonMarks (p : Nat) : TypeWrites :=
  (⟨p+7,p+40⟩,.flag) :: (⟨p+39,p+40⟩,.number) :: shiftMarksAt p 19

def Limit.term (p : Nat) : Limit → SExpr
  | .direct b => (cutoff p b).term .selfValue
  | .add q b => comparison p .add q b
  | .sub q b => comparison p .sub q b
  | .nested _ g => g.code

def Limit.marks (p : Nat) : Limit → TypeWrites
  | .direct b => (cutoff p b).marks
  | .add _ _ | .sub _ _ => comparisonMarks p
  | .nested _ g => g.marks

def Limit.width : Limit → Nat
  | .direct _ => 14
  | .add _ _ | .sub _ _ => 41
  | .nested width _ => width

def guardedAt (p r : Nat) (c : Limit) (cs : List SExpr) :=
  blockAt ⟨p,r+1⟩ ([.require (c.term p) ⟨p+1,p+c.width⟩],anyAt ⟨p+c.width+1,r⟩ cs)

def Limit.status (n : Int) : Limit → Option Bool
  | .direct b => some (decide (n < b))
  | .add q b => if i64 (n+q) then some (decide (n+q < b)) else none
  | .sub q b => if i64 (n-q) then some (decide (n-q < b)) else none
  | .nested _ g => (g.eval n).toOption

/-- On failure retain exactly one out-of-range arithmetic result in the ordered
labels. Order.raw and Order.typed both turn this into a single error. -/
def Limit.sum (n : Int) : Limit → Int
  | .direct _ => n
  | .add q _ => n+q
  | .sub q _ => n-q
  | .nested _ g => match g.eval n with | .error i => i | .ok _ => 0

def Limit.choose (n : Int) (cs : List Int) (c : Limit) :=
  Gated.select (c.sum n) cs (c.status n)

private theorem failed {n : Int} {c : Limit} (h : c.status n = none) :
    i64 (c.sum n) = false := by
  cases c with
  | direct => contradiction
  | add q b | sub q b =>
    simp only [Limit.status,Limit.sum] at h ⊢
    split at h <;> simp_all
  | nested _ g =>
    simp only [Limit.status,Limit.sum] at h ⊢
    cases eq : g.eval n with
    | error i => exact GuardPair.failed eq
    | ok v => rw [eq] at h; contradiction

private def Limit.fits (d : Nat) : Limit → Prop
  | .direct b => i64 b = true
  | .add q b | .sub q b => i64 q = true ∧ i64 b = true
  | .nested _ g => g.depth ≤ d ∧ g.depth ≤ 16

/-- Each guard, including one in a nested choice, can use any supported
comparison. No recording or execution hypothesis is required. -/
inductive CheckedBranches (w : Nat → Nat) : List SExpr → TypeWrites → Labels → Prop where
  | nil : CheckedBranches w [] [] (fun _ => [])
  | leaf {es ps f} (a : Arm) (rest : CheckedBranches w es ps f) :
      CheckedBranches w (codeAt w a :: es) (ps ++ marksAt w a) (fun n => a.atState n :: f n)
  | guard {cs es qs ps g f} (p r : Nat) (c : Limit)
      (inside : CheckedBranches w cs qs g) (rest : CheckedBranches w es ps f) :
      CheckedBranches w (guardedAt p r c cs :: es) (ps ++ (qs ++ c.marks p))
        (fun n => c.choose n (g n) ++ f n)

private inductive Walk (w : Nat → Nat) : Nat → List SExpr → TypeWrites → Labels → Prop where
  | nil {d : Nat} : Walk w d [] [] (fun _ => [])
  | leaf {es ps f d} (a : Arm) (fit : i64 a.literal = true) (rest : Walk w (d+4) es ps f) :
      Walk w (d+4) (codeAt w a :: es) (ps ++ marksAt w a) (fun n => a.atState n :: f n)
  | guard {cs es qs ps g f d} (p r : Nat) (b : Limit) (fit : b.fits (d+4)) (pos : 1 ≤ cs.length)
      (inside : Walk w (d+3) cs qs g) (rest : Walk w (d+5) es ps f) :
      Walk w (d+5) (guardedAt p r b cs :: es) (ps ++ (qs ++ b.marks p))
        (fun n => b.choose n (g n) ++ f n)

variable {w : Nat → Nat} {es cs : List SExpr} {ps qs : TypeWrites} {f : Labels}
  {j d k lo m p r : Nat} {outer : Span}

private theorem Branches.promote (shape : Branches w es ps f) : CheckedBranches w es ps f := by
  induction shape with
  | nil => exact .nil
  | leaf a _ ih => exact .leaf a ih
  | @guard cs es qs ps g f p r b _ _ l h =>
    have eq : (fun n => (if n < b then g n else []) ++ f n) =
        (fun n => (Limit.direct b).choose n (g n) ++ f n) := by
      funext n
      by_cases low : n < b <;> simp [Limit.choose,Limit.status,Gated.select,low]
    rw [eq]
    exact .guard p r (.direct b) l h

private theorem guard_fit {c : Limit} {t} (cap : d+4 ≤ 16)
    (read : expr s true (d+4) [("self",.state)] false (some .bool) (c.term p) = some t) : c.fits (d+4) := by
  cases c
  case nested width g =>
    have small : g.depth ≤ d+4 := (Mixed.arith_bound (s := s) (h := stepHeader [] g.code)
      (d := d+4) (action := false) (want := some .bool) (t := t) g.condition.tree read).1
    exact ⟨small,by omega⟩
  all_goals simp only [Limit.term,comparison,FieldLt.term] at read <;> rw [expr] at read <;>
    simp only [show (_root_.Surface.BinaryOp.lt == .eq) = false from rfl,Bool.false_and,
      Bool.false_eq_true,↓reduceIte,Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at read
  · obtain ⟨_,_,_,rhs,_⟩ := read
    exact literal_fit rhs
  · obtain ⟨_,lhs,_,rhs,_⟩ := read
    obtain ⟨_,_,_,_,_,arg,_⟩ := sum_input (.inl rfl) lhs
    exact ⟨literal_fit arg,literal_fit rhs⟩
  · obtain ⟨_,lhs,_,rhs,_⟩ := read
    obtain ⟨_,_,_,_,_,arg,_⟩ := sum_input (.inr rfl) lhs
    exact ⟨literal_fit arg,literal_fit rhs⟩

private theorem descend (shape : CheckedBranches w es ps f) (fields : s.fields = [("n",.int)])
    (inputs : ∀ e ∈ es, InputIn s [("self",.state)] j d e)
    (depth : 15 ≤ d+j) (cap : d ≤ 15) : Walk w d es ps f := by
  induction shape generalizing j d with
  | nil => exact .nil
  | leaf a rest ih =>
    have first := inputs _ (.head _)
    have bound : j ≤ 11 := by obtain ⟨_,_,size⟩ := first; omega
    obtain ⟨d,rfl⟩ : ∃ x, d = x+4 := ⟨d-4,by omega⟩
    have one := size_walk (j := j) (d := d+4) (ForestAt.leaf (w := w) a .nil) fields
      (by simpa only [List.forall_mem_singleton] using first) depth
    exact .leaf a (one.bounds.2 a (.head _)) (ih (fun e m => inputs e (.tail _ m)) depth cap)
  | @guard cs es qs ps g f p r b inside rest child ih =>
    have first := inputs _ (.head _)
    have bound : j ≤ 11 := by obtain ⟨_,_,size⟩ := first; omega
    obtain ⟨d,rfl⟩ : ∃ x, d = x+4 := ⟨d-4,by omega⟩
    unfold guardedAt at first
    obtain ⟨_,check,size⟩ := InputIn.block first
    obtain ⟨d,rfl⟩ : ∃ x, d = x+1 := ⟨d-1,by omega⟩
    obtain ⟨_,_,_,req,loop,_,t,tail,smaller⟩ := statement_loop_tail check
    simp only [List.forIn_cons,Option.bind_eq_bind,Option.bind_eq_some_iff] at loop
    obtain ⟨_,hit,rest⟩ := loop
    obtain ⟨_,read,rfl⟩ := req _ _ _ _ _ hit
    simp only [List.forIn_nil,pure,Option.some.injEq] at rest
    subst_vars
    have sub : InputIn s [("self",.state)] (j+1) (d+4) (anyAt ⟨p+b.width+1,r⟩ cs) :=
      ⟨t,tail,by omega⟩
    obtain ⟨pos,_,each⟩ := sub.children
    refine .guard p r b ?_ pos (child each (by omega) (by omega)) (ih (fun e m => inputs e (.tail _ m)) depth cap)
    exact guard_fit (by omega) read

private theorem root {req : InputFile} (shape : CheckedBranches w es ps f) (v : Valid (graphAt req [] (choice es)) req.key src) :
    Walk w 15 es ps f ∧ OrderedIn ⟨114,230⟩ 115 es := by
  have located := (header_ranges v.2.1 (f := sourceAt req (implementation [] (choice es))) rfl).1
    (stepHeader [] (choice es)) (.tail _ (.head _))
  exact ⟨descend shape (Witness.select_methods (i := implementation [] (choice es)) (template v)).fields
    (root_inputs v).2.2 (by decide) (by decide),choice_ranges
      (located.tail (stmts := []) (b := ⟨112,233⟩) rfl)⟩

private theorem child_ranges {b : Limit} (ranges : OrderedIn outer lo (guardedAt p r b cs :: es)) (pos : 1 ≤ cs.length) :
    p+b.width+2 < r ∧ OrderedIn ⟨p+b.width+1,r⟩ (p+b.width+2) cs := by
  have inner := choice_ranges (es := cs) (p := ⟨p+b.width+1,r⟩)
    (ranges.block (b := ⟨p,r+1⟩) (ss := [.require (b.term p) ⟨p+1,p+b.width⟩])
      (e := anyAt ⟨p+b.width+1,r⟩ cs) (.head _)).1
  obtain ⟨e,mem⟩ := List.exists_mem_of_length_pos pos
  obtain ⟨a,l,u⟩ := inner.1 e mem
  exact ⟨Nat.lt_trans (Nat.lt_of_le_of_lt l (Mixed.within a).2.1) u,inner⟩

private theorem test_loc {b : Limit} (ranges : OrderedIn outer lo (guardedAt p r b cs :: es)) :
    Syntax.Located ⟨p,p+b.width+1⟩ (b.term p) :=
  (prefix_sites (p := ⟨p,r+1⟩) (ss := [.require (b.term p) ⟨p+1,p+b.width⟩])
    (e := anyAt ⟨p+b.width+1,r⟩ cs) (ranges.1 _ (.head _)).1).check.1

private theorem guard_sites {b : Limit} (loc : Syntax.Located ⟨p,p+b.width+1⟩ (b.term p)) :
    Fits ⟨p,p+b.width+2⟩ ⟨b.marks p,[]⟩ := by
  cases b
  case nested width g =>
    have fit : Fits g.code.sp ⟨g.marks,[]⟩ :=
      ⟨(Mixed.arith_positions g.condition.tree loc).1,by simp [Mixed.LocalRange]⟩
    have sub : Syntax.Inside ⟨p,p+width+1⟩ g.code.sp := Mixed.within loc
    exact Sequential.widen fit (Syntax.Inside.trans (b := ⟨p,p+width+1⟩)
      (by unfold Syntax.Inside; simp [Limit.width] <;> omega) sub)
  all_goals constructor <;> constructor <;>
    simp [Limit.marks,comparisonMarks,Limit.width,cutoff,FieldLt.marks,shiftMarksAt,Syntax.Inside,
      Mixed.Distinct,List.pairwise_cons,Span.mk.injEq]

private theorem sites (walk : Walk w d es ps f) (ranges : OrderedIn outer lo es) :
    Fits ⟨lo,outer.hi⟩ ⟨ps,[]⟩ := by
  induction walk generalizing outer lo with
  | nil => exact ⟨⟨by simp,by simp [Mixed.Distinct]⟩,by simp [Mixed.LocalRange]⟩
  | leaf a _ _ ih =>
    obtain ⟨_,site,room,next⟩ := ranges.cons
    have first : Fits (codeAt w a).sp ⟨marksAt w a,[]⟩ := leaf_sites w a
    exact first.concat (ih next) site
      ⟨Nat.le_trans site.1 (Nat.le_of_lt site.2.1),room,Nat.le_refl _⟩ (Nat.le_refl _)
  | guard p r b _ pos _ _ child ih =>
    obtain ⟨_,site,room,next⟩ := ranges.cons
    obtain ⟨space,inner⟩ := child_ranges ranges pos
    have test := guard_sites (test_loc ranges)
    have all := test.concat (outer := ⟨p,r+1⟩) (child inner)
      (by unfold Syntax.Inside; dsimp; omega) (by unfold Syntax.Inside; dsimp; omega) (Nat.le_refl _)
    exact all.concat (ih next) site
      ⟨Nat.le_trans site.1 (Nat.le_of_lt site.2.1),room,Nat.le_refl _⟩ (Nat.le_refl _)

private theorem comparison_run (m p : Nat) (op : _root_.Surface.BinaryOp)
    (arith : op = .add ∨ op = .sub) (q b : Int) (a : Slots s h id st (comparisonMarks p)) (self : h.2.selfParam.isSome = true) :
    (exprAt (m+30) (comparison p op q b) (some .bool)).run st =
      .ok ({ty := .bool},save id (headerKey h) st (comparisonMarks p)) := by
  have left : ArithOperand (operandAt p 19 op q) (shiftMarksAt p 19)
      (shiftMarksAt p 19).tail [] 3 := by
    rcases arith with rfl | rfl <;> exact .pair _ (by simp) rfl (.field .receiver _ _ _) (.lit q _)
  have slots : Mixed.Scoped s h id st (comparisonMarks p) [] := ⟨a.ready,by simp⟩
  refine (fresh_bool_step (d := m+27) (e := comparison p op q b) slots.cons.1
    (by simp [comparison,Expr.k]) (.inr rfl) ?_).1
  exact Mixed.arith_test_body (d := m+21) _ (.inl rfl) left (.lit b _)
    (operand_run p 19 op arith q self a.fields) (Mixed.number b _) slots.cons.2 (by omega)

private theorem guard_run (m p : Nat) (c : Limit) {d : Nat}
    (fit : c.fits (d+4)) (fuel : 96 ≤ m) (a : Slots s h id st (c.marks p))
    (self : h.2.selfParam.isSome = true) :
    (exprAt (m+30) (c.term p) (some .bool)).run st =
      .ok ({ty := .bool},save id (headerKey h) st (c.marks p)) := by
  cases c with
  | direct b =>
    have fresh := a.ready.fresh
    exact (cutoff p b).expr_ok (m+17) (a.ready.self self)
      (a.ready.scalar.slot a.fields) rfl
      ⟨fresh _ (.tail _ (.tail _ (.tail _ (.head _)))), fresh _ (.tail _ (.tail _ (.head _))),
       fresh _ (.tail _ (.head _)), fresh _ (.head _), by simp [cutoff], by simp [cutoff],
       by simp [cutoff], by simp [cutoff]⟩
  | add q b => exact comparison_run m p .add (.inl rfl) q b a self
  | sub q b => exact comparison_run m p .sub (.inr rfl) q b a self
  | nested _ g =>
    exact g.condition.run (d := m+21) a self fit.2 (by have h := fit.2; omega)

private theorem enter {b : Limit} (fit : b.fits (d+4)) (fuel : 96 ≤ m) (run : VisitWrites m cs qs)
    (a : Slots s h id st (qs ++ b.marks p)) (self : h.2.selfParam.isSome = true) :
    (stepBranchAt (m+33) (guardedAt p r b cs) (.def_ id)).run st =
      .ok ((),save id (headerKey h) st (qs ++ b.marks p)) := by
  obtain ⟨before,after⟩ := a.pushScope.split
  have req : (stepStmtAt (m+31) (.require (b.term p) ⟨p+1,p+b.width⟩)).run
      (inScope [] st) = .ok ((),save id (headerKey h) (inScope [] st) (b.marks p)) := by
    have test := guard_run m p b fit fuel before self
    rw [stepStmtAt]
    simp only [StateT.run_bind,test]
    rfl
  have tail := visit_choice run ⟨p+b.width+1,r⟩ after self
  rw [Recording.save_scope] at req tail
  rw [Recording.save_scope] at tail
  rw [stepBranchAt]
  change (stepBlockAt (m+32) (.mk [.require (b.term p) ⟨p+1,p+b.width⟩]
    (anyAt ⟨p+b.width+1,r⟩ cs) ⟨p,r+1⟩) (.def_ id)).run st = _
  rw [stepBlockAt,arm_scope]
  unfold inScope at req tail
  simp only [List.forIn_cons,List.forIn_nil,StateT.run_bind,StateT.run_pure,req,ok_bind,pure_bind,tail]
  simp only [Mixed.save,List.foldr_append]
  rfl

private theorem scan (walk : Walk w d es ps f) (fuel : 3*d+96 ≤ m) : VisitWrites m es ps := by
  induction walk generalizing m with
  | nil =>
    intro s h id st slots self
    simp only [visitAt,List.forIn_nil,Check.M]; rfl
  | leaf a _ _ ih =>
    intro s h id st slots self
    obtain ⟨before,after⟩ := slots.split
    have head := leaf_run w a (m+2) before self
    have tail := ih fuel after self
    unfold visitAt at tail ⊢
    simp only [List.forIn_cons,StateT.run_bind,head,ok_bind]
    simp only [Mixed.save,List.foldr_append] at tail ⊢
    exact tail
  | guard p r b fit _ _ _ child ih =>
    intro s h id st slots self
    obtain ⟨before,after⟩ := slots.split
    obtain ⟨m,rfl⟩ : ∃ x, m = x+3 := ⟨m-3,by omega⟩
    have head := enter (b := b) (r := r) fit (by omega) (child (m := m) (by omega)) before self
    have tail := ih fuel after self
    unfold visitAt at tail ⊢
    simp only [List.forIn_cons,StateT.run_bind,head,ok_bind]
    simp only [Mixed.save,List.foldr_append] at tail ⊢
    exact tail

private theorem comparison_form (add : Bool) (q b : Int)
    (low : 115 ≤ p) (high : p+41+2 ≤ 230)
    (hits : Mixed.Reads id (Capture.stepCx st) (comparisonMarks p)) (disp : Dispatch st) :
    ∃ t, Guard id (Capture.stepCx st) "n" Γ (d+4) (k+9)
      (comparison p (if add then .add else .sub) q b) t := by
  have base := hits _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
  refine ⟨_,.lt _ (.op _ add (.field (Δ := Γ) (Witness.ident "n" (p+12)) rfl rfl base)
    (.lit q ?_) ?_ ?_) (.lit b ?_) ?_ ?_⟩
  all_goals apply disp; simp [Syntax.Inside,Expr.sp,operandAt,Witness.field] <;> omega

private theorem guard_form {c : Limit}
    (fit : c.fits (d+4)) (fuel : 3*(d+4) ≤ k+9)
    (loc : Syntax.Located ⟨p,p+c.width+1⟩ (c.term p))
    (low : 115 ≤ p) (high : p+c.width+2 ≤ 230)
    (hits : Mixed.Reads id (Capture.stepCx st) (c.marks p)) (disp : Dispatch st) :
    ∃ t, Guard id (Capture.stepCx st) "n" Γ (d+4) (k+9) (c.term p) t := by
  cases c with
  | direct b =>
    have base := hits _ (.tail _ (.tail _ (.tail _ (.head _))))
    refine ⟨_,.lt _ (.field (Δ := Γ) (Witness.ident "n" (p+7)) rfl rfl base) (.lit b ?_) ?_ ?_⟩
    all_goals apply disp; simp [Syntax.Inside,cutoff,Expr.sp,Limit.width] at high ⊢ <;> omega
  | add q b => exact comparison_form true q b low high hits disp
  | sub q b => exact comparison_form false q b low high hits disp
  | nested width g =>
    obtain ⟨n,q,visit,sub⟩ := loc
    have full : Syntax.Located ⟨89,233⟩ g.code :=
      ⟨n,q,visit,Syntax.Inside.trans (b := ⟨p,p+width+1⟩)
        (by unfold Syntax.Inside; simp [Limit.width] at high ⊢ <;> omega) sub⟩
    exact g.condition.form fit.1 fuel full hits disp

private theorem bodies (walk : Walk w d es ps f) (ranges : OrderedIn outer lo es)
    (left : 115 ≤ lo) (right : outer.hi ≤ 230) (fuel : 3*d+10 ≤ k)
    (hits : Mixed.Reads id (Capture.stepCx st) ps) (disp : Dispatch st) :
    ∀ e ∈ es, Body id "n" (Capture.stepCx st) Γ d k [] e := by
  induction walk generalizing lo outer k with
  | nil => simp
  | @leaf es ps f d a fit _ ih =>
    obtain ⟨_,site,room,next⟩ := ranges.cons
    obtain ⟨later,earlier⟩ := List.forall_mem_append.mp hits
    intro e mem
    rcases List.mem_cons.mp mem with rfl | m
    · have one : OrderedIn outer lo [codeAt w a] :=
        ⟨by simpa using ranges.1 _ (.head _),by simp⟩
      exact forms (w := w) (d := d+4) (.leaf a fit .nil) one left right (by omega)
        earlier disp _ (.head _)
    · exact ih next (Nat.le_trans left (Nat.le_trans site.1 (Nat.le_of_lt site.2.1)))
        right fuel later e m
  | @guard cs es qs ps g f d p r b fit pos _ _ child ih =>
    obtain ⟨_,site,room,next⟩ := ranges.cons
    obtain ⟨space,inner⟩ := child_ranges ranges pos
    obtain ⟨later,earlier⟩ := List.forall_mem_append.mp hits
    obtain ⟨sub,test⟩ := List.forall_mem_append.mp earlier
    have l : lo ≤ p := site.1
    have u : r+1 < outer.hi := room
    intro e mem
    rcases List.mem_cons.mp mem with rfl | m
    · obtain ⟨k,rfl⟩ : ∃ x, k = x+13 := ⟨k-13,by omega⟩
      obtain ⟨_,form⟩ := guard_form (c := b) (p := p) (k := k) (d := d) fit (by omega)
        (test_loc ranges) (by omega) (by omega) test disp
      exact .block _ _ (.require _ form (.any _ _
        (child inner (by omega) (by dsimp; omega) (by omega) sub)))
    · exact ih next (Nat.le_trans left (Nat.le_trans site.1 (Nat.le_of_lt site.2.1)))
        right fuel later e m

theorem checked_traversal {req : InputFile} (shape : CheckedBranches w es ps f) (v : Valid (graphAt req [] (choice es)) req.key src) :
    Trace [] (choice es) ps := by
  obtain ⟨walk,ranges⟩ := root shape v
  have fit := Sequential.widen (outer := ⟨89,233⟩) (sites walk ranges) (by unfold Syntax.Inside; decide)
  refine ⟨fit.1,fit.2,?_,?_⟩
  · intro s id st slots
    have run := visit_choice (scan (m := 99968) walk (by decide)) ⟨114,230⟩ slots.pushScope rfl
    rw [Recording.save_scope] at run
    unfold inScope at run
    change (stepBlockAt 100000 (.mk [] (anyAt ⟨114,230⟩ es) ⟨112,233⟩) (.def_ id)).run st = _
    rw [stepBlockAt,arm_scope,List.forIn_nil,StateT.run_bind,StateT.run_pure,pure_bind,run]
    rfl
  · intro id st hits disp _
    exact .any _ es (bodies walk ranges (by decide) (by decide) (by decide) hits disp)

/-- Observe the individual source actions before combine loses positions.
Opening a require block and its tail choice consumes two source levels. -/
def sourceEvents (s : Schema) (n : Int) : Nat → List SExpr → List Raw
  | d+2, es => es.flatMap fun e => match e with
    | .mk (.block (.mk [.require c _] (.mk (.any [] (.arms cs)) _) _)) _ =>
      match value s true (d+1) (receiver "n" n) (some .bool) c with
      | some (.scalar (.bool true)) => sourceEvents s n d cs
      | some (.scalar (.bool false)) => []
      | _ => [([],true)]
    | _ => [action s true (d+2) (receiver "n" n) e]
  | d, es => es.map (action s true d (receiver "n" n))


private theorem direct_value (s : Schema) (p d : Nat) (n : Int) (fit : i64 b = true) :
    value s true (d+3) (receiver "n" n) (some .bool) ((cutoff p b).term .selfValue) =
      some (.scalar (.bool (decide (n < b)))) := by
  simp only [cutoff,FieldLt.term,Witness.ident,value,receiver,row,List.lookup]
  simp only [List.lookup,beq_self_eq_true,Option.bind_eq_bind,Option.bind_some,pure,
    show (_root_.Surface.BinaryOp.lt == .and) = false by rfl,
    Bool.false_and,Bool.false_eq_true,↓reduceIte,applyBinary,
    show checked b = some (.scalar (.int b)) by simp [checked,fit]]

private theorem test_value (s : Schema) (p d : Nat) (n : Int) {b : Limit} (fit : b.fits (d+4)) :
    value s true (d+4) (receiver "n" n) (some .bool) (b.term p) =
      (b.status n).map (fun v => Value.scalar (.bool v)) := by
  cases b with
  | nested _ g => exact g.evaluate s n fit.1
  | direct b => exact direct_value s p (d+1) n fit
  | add q b | sub q b =>
    change i64 q = true ∧ i64 b = true at fit
    simp only [Limit.term,comparison,operandAt,Witness.field,Witness.ident,value,receiver,row,List.lookup]
    simp only [List.lookup,beq_self_eq_true,Option.bind_eq_bind,Option.bind_some,pure,
      show (_root_.Surface.BinaryOp.add == .and) = false by rfl,
      show (_root_.Surface.BinaryOp.sub == .and) = false by rfl,
      show (_root_.Surface.BinaryOp.lt == .and) = false by rfl,
      Bool.false_and,Bool.false_eq_true,↓reduceIte,applyBinary,
      show checked q = some (.scalar (.int q)) by simp [checked,fit.1],
      show checked b = some (.scalar (.int b)) by simp [checked,fit.2]]
    simp only [checked,Limit.status]
    split <;> rfl

private theorem execute_walk (walk : Walk w d es ps f) (fields : s.fields = [("n",.int)]) (n : Int) :
    sourceEvents s n d es = (f n).map Order.raw ∧
    es.foldr (fun a r => combine (action s true d (receiver "n" n) a) r) ([],false) =
      ((f n).map Order.raw).foldr combine ([],false) := by
  induction walk with
  | @nil fuel =>
    match fuel with
    | 0 | 1 | _+2 => exact ⟨rfl,rfl⟩
  | @leaf es ps f d a fit _ ih =>
    have front := leaf_result_at w a n d fields fit
    have eq : sourceEvents s n (d+4) (codeAt w a :: es) =
        action s true (d+4) (receiver "n" n) (codeAt w a) :: sourceEvents s n (d+4) es := by
      cases a <;> rfl
    rw [eq,front,ih.1,List.foldr_cons,front,ih.2,List.map_cons,List.foldr_cons]
    exact ⟨rfl,rfl⟩
  | @guard cs es qs ps g f d p r b fit _ _ _ child ih =>
    have eq : sourceEvents s n (d+5) (guardedAt p r b cs :: es) =
        Gated.select ([],true) (sourceEvents s n (d+3) cs) (b.status n) ++
          sourceEvents s n (d+5) es := by
      rw [sourceEvents,List.flatMap_cons]
      unfold guardedAt ChoiceList.blockAt anyAt
      simp only [test_value s p d n fit]
      cases b.status n with
      | none => rfl
      | some v => cases v <;> rfl
    rw [eq,child.1,ih.1,List.foldr_cons,ih.2,List.map_append,fold_append]
    unfold guardedAt ChoiceList.blockAt Limit.choose
    rw [action,statements,test_value s p d n fit]
    cases h : b.status n with
    | none => simp [Gated.select,Order.raw,failed h,combine]
    | some v =>
      cases v
      · exact ⟨rfl,rfl⟩
      · simp only [Gated.select,Option.map_some]
        rw [← child.2]
        exact ⟨trivial,rfl⟩

def outputs (xs : List Int) := (xs.filter i64,xs.any fun i => !i64 i)

/-- The source and the checker traverse the same branches at an arbitrary
selected method. No fixed file, header key or outer span is needed. -/
theorem CheckedBranches.method_walk {sp : Span}
    (shape : CheckedBranches w es ps f) (fields : s.fields = [("n",.int)])
    (inputs : ∀ e ∈ es, InputIn s [("self",.state)] 0 15 e)
    (loc : Syntax.Located h.2.span (anyAt sp es))
    (recv : h.2.selfParam.isSome = true) :
    Mixed.Range h.2.span ps ∧
    (∀ (outer : Span) {id st}, Slots s h id st ps →
      (Check.stepBlock (.mk [] (anyAt sp es) outer) (.def_ id)).run st =
        .ok ((),save id (headerKey h) st ps)) ∧
    ∀ n, sourceEvents s n 15 es = (f n).map Order.raw ∧
      es.foldr (fun a r => combine (action s true 15 (receiver "n" n) a) r) ([],false) =
        ((outputs (f n)).1.map (row "n"),(outputs (f n)).2) := by
  have walk := descend shape fields inputs (by decide) (by decide)
  have fit : Mixed.Range ⟨sp.lo+1,sp.hi⟩ ps := (sites walk (choice_ranges loc)).1
  refine ⟨⟨?_,fit.unique⟩,?_,?_⟩
  · intro mark mem
    obtain ⟨left,ordered,right⟩ := fit.inside mark mem
    unfold anyAt at loc
    exact loc.span.trans ⟨Nat.le_trans (Nat.le_succ _) left,ordered,right⟩
  · intro outer id st slots
    have run := visit_choice (scan (m := 99968) walk (by decide)) sp slots.pushScope recv
    rw [Recording.save_scope] at run
    unfold inScope at run
    change (stepBlockAt 100000 (.mk [] (anyAt sp es) outer) (.def_ id)).run st = _
    rw [stepBlockAt,arm_scope,List.forIn_nil,StateT.run_bind,StateT.run_pure,pure_bind,run]
    rfl
  · intro n
    obtain ⟨each,total⟩ := execute_walk walk fields n
    exact ⟨each,total.trans (collect _)⟩

theorem checked_raw {req : InputFile} (shape : CheckedBranches w es ps f) (v : Valid (graphAt req [] (choice es)) req.key src) (n : Int) :
    sourceEvents src.layout n 15 es = (f n).map Order.raw ∧
    successors src (row "n" n) = ((outputs (f n)).1.map (row "n"),(outputs (f n)).2) := by
  have fields := (Witness.select_methods (i := implementation [] (choice es)) (template v)).fields
  obtain ⟨parts,total⟩ := execute_walk (root shape v).1 fields n
  rw [selected_execute (ss := []) (e := choice es) v]
  exact ⟨parts,total.trans (collect _)⟩

/-- Follow actual retained guards. A failed test contributes one event,
a false one contributes none, and a true one opens its ordered choice. -/
def targetEvents (cfg : Cfg) (n : Int) : Nat → List TypedTLA.Action → List (List Val × Bool)
  | d+2, as => as.flatMap fun a => match a with
    | .req guard (.any cs) =>
      match evalM cfg .empty (targetEnv n) guard with
      | .ok (.bool true) => targetEvents cfg n d cs
      | .ok (.bool false) => []
      | _ => [([],true)]
    | _ => [evalActionM cfg (targetEnv n) a]
  | _, as => as.map (evalActionM cfg (targetEnv n))

private theorem translate_walk {cx} (walk : Walk w d es ps f) (layout : Layout s id cx "n")
    (fuel : 3*d+9 ≤ k) (forms : ∀ e ∈ es, Body id "n" cx Γ d (k+1) [] e) :
    ∃ ts : List Step, es.mapM (stepTr Γ cx k) = .ok ts ∧
      ∀ n, RelatedEnv "n" cx (receiver "n" n) (targetEnv n) →
        targetEvents elabCfg n d (Ta.branches ts).val = (f n).map Order.typed := by
  induction walk generalizing k with
  | @nil d =>
    refine ⟨[],rfl,fun n _ => ?_⟩
    match d with
    | 0 | 1 | _+2 => rfl
  | @leaf es ps f d a fit _ ih =>
    have first := forms _ (.head _)
    obtain ⟨t,hit,eval⟩ := first.preserves layout
    have ret : ∃ v, t.a = .ret v := by
      cases a <;> exact returned_step layout first hit
    obtain ⟨v,hv⟩ := ret
    obtain ⟨ts,tr,results⟩ := ih fuel (fun e m => forms e (.tail _ m))
    refine ⟨t::ts,?_,?_⟩
    · unfold blockTr at hit
      rw [trBlockA.eq_def] at hit
      rw [List.mapM_cons,show stepTr Γ cx k (codeAt w a) = .ok t from hit,tr]
      rfl
    intro n env
    have one := eval env
    change Same "n" (action s true (d+4) (receiver "n" n) (codeAt w a)) _ at one
    rw [leaf_result_at w a n d layout.fields fit] at one
    have eq : targetEvents elabCfg n (d+4) (Ta.branches (t::ts)).val =
        evalActionM elabCfg (targetEnv n) t.a :: targetEvents elabCfg n (d+4) (Ta.branches ts).val := by
      simp only [Ta.branches,hv]
      rfl
    rw [eq,same_one one,results n env]
    rfl
  | @guard cs es qs ps g f d p r b fit _ _ _ child ih =>
    obtain ⟨k,rfl⟩ : ∃ j, k = j+5 := ⟨k-5,by omega⟩
    obtain ⟨ts,tr,results⟩ := ih fuel (fun e m => forms e (.tail _ m))
    have first := forms _ (.head _)
    unfold guardedAt ChoiceList.blockAt at first
    cases first with
    | block _ _ body =>
      cases body with
      | require _ test tail =>
        cases tail with
        | any _ _ children =>
          obtain ⟨us,sub,each⟩ := child (k := k) (by omega) children
          rename_i guardTerm
          have build : stepTr Γ cx (k+5) (guardedAt p r b cs) =
              .ok (Ta.req guardTerm (Ta.any us)) := by
            unfold stepTr guardedAt ChoiceList.blockAt anyAt
            simp only [trA.eq_def,trBlockA.eq_def,trAny.eq_def,test.translate layout]
            unfold stepTr at sub
            rw [sub]
            rfl
          refine ⟨Ta.req guardTerm (Ta.any us) :: ts,?_,?_⟩
          · rw [List.mapM_cons,build,tr]; rfl
          intro n env
          have cond := test.evaluate s env
          rw [test_value s p d n fit] at cond
          change targetEvents elabCfg n (d+5)
            (.req guardTerm.e (.any (Ta.branches us).val) :: (Ta.branches ts).val) = _
          rw [targetEvents,List.flatMap_cons]
          rw [List.map_append,← results n env]
          dsimp only [Limit.choose]
          generalize evalM elabCfg .empty (targetEnv n) guardTerm.e = out at cond ⊢
          cases h : b.status n with
          | none =>
            rw [h] at cond
            cases cond
            simp [Gated.select,Order.typed,failed h]
            rfl
          | some v =>
            rw [h] at cond
            cases cond
            cases v
            · rfl
            · simp only [Gated.select]
              rw [← each n env]
              rfl

theorem checked_retained {req : InputFile} {t : TFull} (shape : CheckedBranches w es ps f)
    (v : Valid (graphAt req [] (choice es)) req.key src) (c : Corresponds (name := req.key) (graphAt req [] (choice es)) src ps t) :
    ∃ as, t.model.M.next = .any as ∧
      ∀ n, targetEvents t.model.M.cfg n 15 as = (f n).map Order.typed := by
  refine retained_choice (fun next cfg => ∃ as, next = .any as ∧
    ∀ n, targetEvents cfg n 15 as = (f n).map Order.typed) v (checked_traversal shape v) c ?_
  intro last id layout forms
  obtain ⟨ts,tr,each⟩ := translate_walk (k := 997) (root shape v).1 layout (by decide) forms
  exact ⟨ts,tr,_,rfl,fun n => each n (RelatedEnv.start "n" n last)⟩

private theorem expansion_ok (xs : List Int) :
    (∃ rows, expansion ((outputs xs).1.map (row "n"),(outputs xs).2) = some rows ∧ rows ≠ []) ↔
      xs ≠ [] ∧ ∀ x ∈ xs, i64 x = true := by
  have clean : (xs.any fun x => !i64 x) = false ↔ ∀ x ∈ xs, i64 x = true := by
    simp [List.any_eq_false]
  unfold expansion outputs
  dsimp only
  cases err : xs.any (fun i => !i64 i) with
  | true => simp [← clean,err]
  | false =>
    have ok := clean.mp err
    rw [List.filter_eq_self.mpr ok]
    simp
    exact fun _ => ok

/-- Safety checks ordered labels at source-reachable rows, including failed arithmetic guards.
An unreachable or disabled bad return need not satisfy any output bound. -/
theorem checked_safety {req : InputFile} (shape : CheckedBranches w es ps f) (v : Valid (graphAt req [] (choice es)) req.key src) :
    ∃ t, Corresponds (name := req.key) (graphAt req [] (choice es)) src ps t ∧ t.model.M.GlobalC ∧
      ReachTransport src t.model.M ∧
      (∀ n, t.model.M.evA (targetEnv n) t.model.M.next =
        ((outputs (f n)).1.map Val.int,(outputs (f n)).2)) ∧
      (∃ as, t.model.M.next = .any as ∧
        ∀ n, targetEvents t.model.M.cfg n 15 as = (f n).map Order.typed) ∧
      (SafeC t.model.M ↔ ∀ n, sourceReach src (row "n" n) →
        n < 2 ∧ f n ≠ [] ∧ ∀ x ∈ f n, i64 x = true) := by
  obtain ⟨t,c,global,paths,iff⟩ := (checked_traversal shape v).scalar_safety v
  refine ⟨t,c,global,paths,fun n => c.outcome (checked_raw shape v n).2,checked_retained shape v c,
    iff.symm.trans ?_⟩
  obtain ⟨_,_,_,pred⟩ := ScalarDemo.fixed (ss := []) (e := choice es) v
  constructor
  · intro safe n reach
    have ok := safe _ reach
    rw [(pred n).2,(checked_raw shape v n).2,expansion_ok] at ok
    exact ⟨of_decide_eq_true (Option.some.inj ok.1),ok.2⟩
  · intro good r reach
    obtain ⟨n,rfl,_⟩ := paths.forward r reach
    rw [(pred n).2,(checked_raw shape v n).2,expansion_ok]
    exact ⟨by simp [(good n reach).1],(good n reach).2⟩

theorem traversal {req : InputFile} (shape : Branches w es ps f) (v : Valid (graphAt req [] (choice es)) req.key src) :
    Trace [] (choice es) ps :=
  checked_traversal shape.promote v

theorem raw {req : InputFile} (shape : Branches w es ps f) (v : Valid (graphAt req [] (choice es)) req.key src) (n : Int) :
    sourceEvents src.layout n 15 es = (f n).map Order.raw ∧
    successors src (row "n" n) = ((outputs (f n)).1.map (row "n"),(outputs (f n)).2) :=
  checked_raw shape.promote v n

theorem retained {req : InputFile} {t : TFull} (shape : Branches w es ps f)
    (v : Valid (graphAt req [] (choice es)) req.key src) (c : Corresponds (name := req.key) (graphAt req [] (choice es)) src ps t) :
    ∃ as, t.model.M.next = .any as ∧
      ∀ n, targetEvents t.model.M.cfg n 15 as = (f n).map Order.typed :=
  checked_retained shape.promote v c

theorem safety {req : InputFile} (shape : Branches w es ps f) (v : Valid (graphAt req [] (choice es)) req.key src) :
    ∃ t, Corresponds (name := req.key) (graphAt req [] (choice es)) src ps t ∧ t.model.M.GlobalC ∧
      ReachTransport src t.model.M ∧
      (∀ n, t.model.M.evA (targetEnv n) t.model.M.next =
        ((outputs (f n)).1.map Val.int,(outputs (f n)).2)) ∧
      (∃ as, t.model.M.next = .any as ∧
        ∀ n, targetEvents t.model.M.cfg n 15 as = (f n).map Order.typed) ∧
      (SafeC t.model.M ↔ ∀ n, sourceReach src (row "n" n) →
        n < 2 ∧ f n ≠ [] ∧ ∀ x ∈ f n, i64 x = true) :=
  checked_safety shape.promote v

end Flat.Recursive

end Pipeline.Surface.Tr.Fragment.Preservation.Cases.ReceiverSafety
