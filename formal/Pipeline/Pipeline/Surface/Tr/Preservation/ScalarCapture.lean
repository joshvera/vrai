import Pipeline.Surface.Tr.Preservation.ScalarLift

/-! # Experimental #249, the three-arm export

The captured initializer ends in Unary Neg (Int 1). The reviewed source
graph uses Int (-1). Keep both encodings and use the actual F0020 check.

The kernel checks the whole decoded program pattern and the verdict on
the recognized program. The production decoder uses partial functions.
Execution on the two captures is a separate experimental observation.
-/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases.LexicalGuard.ThreeArm.Dump
open ScalarDemo.Export (int self state context decode)
open Pipeline.Lowering

/-- The two 3265-byte outputs of tools/spock/ir_dump.rs on capture.spock.
The second spelling consumes a space after < to keep all spans fixed.
Only the first comparison changes. -/
def bytes (strict : Bool) : String :=
  r##"{"actions":[{"body":{"Yield":{"kind":{"Struct":[1,[{"kind":{"Int":0},"span":{"file":0,"hi":80,"lo":79},"## ++
  r##""ty":1}]]},"span":{"file":0,"hi":82,"lo":72},"ty":2}},"locals":[],"name":"S::start","params":0,"## ++
  r##""span":{"file":0,"hi":84,"lo":50}},{"body":{"Let":{"local":1,"then":{"Any":[{"Yield":{"kind":{"Struct":[1,"## ++
  r##"[{"kind":{"Int":1},"span":{"file":0,"hi":181,"lo":180},"ty":1}]]},"span":{"file":0,"hi":183,"lo":173},"## ++
  r##""ty":2}},{"If":{"cond":{"kind":{"Binary":["## ++
  (if strict then "\"Lt\"" else "\"Le\"") ++
  r##",{"kind":{"Let":{"body":{"kind":{"Local":2},"span":{"file":0,"hi":225,"lo":224},"ty":1},"local":2,"## ++
  r##""value":{"kind":{"Binary":["Add",{"kind":{"Local":1},"span":{"file":0,"hi":218,"lo":217},"ty":1},"## ++
  r##"{"kind":{"Int":1},"span":{"file":0,"hi":222,"lo":221},"ty":1}]},"span":{"file":0,"hi":222,"lo":217},"## ++
  r##""ty":1}}},"span":{"file":0,"hi":225,"lo":224},"ty":1},{"kind":{"Int":2},"span":{"file":0,"hi":231,"## ++
  r##""lo":230},"ty":1}]},"span":{"file":0,"hi":231,"lo":207},"ty":0},"otherwise":"Stop","## ++
  r##""then":{"Yield":{"kind":{"Struct":[1,[{"kind":{"Local":1},"span":{"file":0,"hi":241,"lo":240},"ty":1}]]},"## ++
  r##""span":{"file":0,"hi":243,"lo":233},"ty":2}}}},{"Yield":{"kind":{"Struct":[1,[{"kind":{"Local":1},"## ++
  r##""span":{"file":0,"hi":267,"lo":266},"ty":1}]]},"span":{"file":0,"hi":269,"lo":259},"ty":2}}]},"## ++
  r##""value":{"kind":{"Binary":["Add",{"kind":{"Binary":["Add",{"kind":{"Field":[{"kind":{"Local":0},"## ++
  r##""span":{"file":0,"hi":134,"lo":130},"ty":2},0]},"span":{"file":0,"hi":136,"lo":130},"ty":1},"## ++
  r##"{"kind":{"Int":1},"span":{"file":0,"hi":140,"lo":139},"ty":1}]},"span":{"file":0,"hi":140,"lo":130},"## ++
  r##""ty":1},{"kind":{"Unary":["Neg",{"kind":{"Int":1},"span":{"file":0,"hi":145,"lo":144},"ty":1}]},"## ++
  r##""span":{"file":0,"hi":145,"lo":143},"ty":1}]},"span":{"file":0,"hi":145,"lo":130},"ty":1}}},"## ++
  r##""locals":[{"name":"self","span":{"file":0,"hi":105,"lo":101},"ty":2},{"name":"x","span":{"file":0,"## ++
  r##""hi":127,"lo":126},"ty":1},{"name":"x","span":{"file":0,"hi":214,"lo":213},"ty":1}],"name":"S::step","## ++
  r##""params":1,"span":{"file":0,"hi":286,"lo":89}}],"consts":[],"files":["capture.spock"],"## ++
  r##""fns":[{"body":{"kind":{"Bool":true},"span":{"file":0,"hi":322,"lo":318},"ty":0},"locals":[{"name":"self","## ++
  r##""span":{"file":0,"hi":306,"lo":302},"ty":2}],"name":"S::allowed","params":1,"recursive":false,"ret":0,"## ++
  r##""span":{"file":0,"hi":324,"lo":291}},{"body":{"kind":{"Binary":["Lt","## ++
  r##"{"kind":{"Field":[{"kind":{"Local":0},"span":{"file":0,"hi":357,"lo":353},"ty":2},0]},"span":{"file":0,"## ++
  r##""hi":359,"lo":353},"ty":1},{"kind":{"Int":2},"span":{"file":0,"hi":363,"lo":362},"ty":1}]},"## ++
  r##""span":{"file":0,"hi":363,"lo":353},"ty":0},"locals":[{"name":"self","span":{"file":0,"hi":341,"lo":337},"## ++
  r##""ty":2}],"name":"S::safe","params":1,"recursive":false,"ret":0,"span":{"file":0,"hi":365,"lo":329}}],"## ++
  r##""model":{"assumptions":[],"constraints":[0],"deadlock":true,"fairness":[],"init":0,"invariants":[1],"## ++
  r##""name":"demo","next":1,"properties":[],"span":{"file":0,"hi":535,"lo":419},"step_constraints":[],"## ++
  r##""step_properties":[],"symmetry":[],"view":null},"state":1,"types":[{"kind":{"Variant":[{"fields":[],"## ++
  r##""name":"A","span":{"file":0,"hi":12,"lo":11}},{"fields":[],"name":"B","span":{"file":0,"hi":16,"## ++
  r##""lo":15}}]},"name":"E","span":{"file":0,"hi":16,"lo":0}},{"kind":{"Struct":[{"name":"n","span":{"file":0,"## ++
  r##""hi":34,"lo":28},"ty":1}]},"name":"S","span":{"file":0,"hi":36,"lo":17}}],"tys":["Bool","Int",{"Def":1}]}"##


@[match_pattern] private def x : SpockIR.Expr := .mk (.local_ 1) 1
@[match_pattern] private def init (k : Int) : SpockIR.Expr :=
  .mk (.binary .add (.mk (.binary .add self (int 1)) 1) (.mk (.unary .neg (int k)) 1)) 1
@[match_pattern] private def test (op : SpockIR.BinOp) : SpockIR.Expr :=
  .mk (.binary op (.mk (.let_ 2 (.mk (.binary .add x (int 1)) 1) (.mk (.local_ 2) 1)) 1)
    (int 2)) 0

/-- Match every field kept by SpockIR.decodeProgram, including the
constraint, type tables and both x slots. Spans and files are discarded
by that decoder. -/
@[match_pattern] private def frame (body : SpockIR.Step) : SpockIR.Program where
  tys := ⟨[.bool,.int,.defn 1]⟩
  types := ⟨[⟨"E",.variant [⟨"A",[]⟩,⟨"B",[]⟩]⟩,⟨"S",.struct [⟨"n",1⟩]⟩]⟩
  consts := ⟨[]⟩
  fns := ⟨[⟨"S::allowed",1,[⟨"self",2⟩],0,.mk (.bool true) 0,false⟩,
    ⟨"S::safe",1,[⟨"self",2⟩],0,.mk (.binary .lt self (int 2)) 0,false⟩]⟩
  actions := ⟨[⟨"S::start",0,[],ScalarDemo.Export.record (int 0)⟩,
    ⟨"S::step",1,[⟨"self",2⟩,⟨"x",1⟩,⟨"x",1⟩],
      body⟩]⟩
  state := 1
  model := ⟨"demo",0,1,[],none,[],[1],[],[],[0],[],.arr ⟨[]⟩,.arr ⟨[]⟩,[],none,true,none,[],[]⟩

@[match_pattern] private def branchesAt (k : Int) (g : SpockIR.Expr) : SpockIR.Step :=
  .let_ 1 (init k) (.any [ScalarDemo.Export.record (int 1),
    .ite g (ScalarDemo.Export.record x) .stop,ScalarDemo.Export.record x])

@[match_pattern] private def branches (g : SpockIR.Expr) := branchesAt 1 g

def tree (op : SpockIR.BinOp) := frame (branches (test op))

private def body? : SpockIR.Program → Option SpockIR.Step
  | frame b => some b
  | _ => none

private def condition? : SpockIR.Step → Option SpockIR.Expr
  | branches g => some g
  | _ => none

private def op? : SpockIR.Expr → Option SpockIR.BinOp
  | test op => some op
  | _ => none

private theorem body_iff {p b} : body? p = some b ↔ p = frame b := by
  constructor
  · intro h
    unfold body? at h
    split at h
    · cases h; rfl
    · contradiction
  · rintro rfl
    rfl

private theorem condition_iff {b g} : condition? b = some g ↔ b = branches g := by
  constructor
  · intro h
    unfold condition? at h
    split at h
    · cases h; rfl
    · contradiction
  · rintro rfl
    rfl

private theorem op_iff {g op} : op? g = some op ↔ g = test op := by
  constructor
  · intro h
    unfold op? at h
    split at h
    · cases h; rfl
    · contradiction
  · rintro rfl
    rfl

def operator (p : SpockIR.Program) := ((body? p).bind condition?).bind op?

theorem exact_tree {p op} : operator p = some op ↔ p = tree op := by
  simp [operator,Option.bind_eq_some_iff,op_iff,condition_iff,body_iff,tree]

def recognize (s : String) := (decode s).toOption.bind operator

theorem exact_decode {s op} : recognize s = some op ↔ decode s = .ok (tree op) := by
  unfold recognize
  cases decode s with
  | error => simp [Except.toOption]
  | ok p => simp [Except.toOption,exact_tree]

def ctx (op : SpockIR.BinOp) := context (tree op)

theorem loaded (op) : SpockIR.Ctx.load (tree op) = .ok (ctx op) := rfl

theorem distinct (op) (strict) : tree op ≠ program strict := by
  intro h
  cases h

theorem compared : checkLowering (ctx .lt) target = true := by decide +kernel
theorem refused : checkLowering (ctx .le) target = false := by decide +kernel

private theorem result {α} {v : α} {m : SpockIR.M α}
    (eq : m.toOption = some v) : m = .ok v := by
  cases m <;> simp_all [Except.toOption]

theorem enabled : (ctx .lt).successors (state 0) = .ok [state 1,state 0,state 0] := by
  apply result
  decide +kernel

theorem disabled : (ctx .lt).successors (state 1) = .ok [state 1,state 1] := by
  apply result
  decide +kernel

theorem changed : (ctx .le).successors (state 1) = .ok [state 1,state 1,state 1] := by
  apply result
  decide +kernel

private theorem start : (ctx .lt).initStates = .ok [state 0] := by
  apply result
  decide +kernel

/-- Transfer just the reachable cover. Each step still needs successful
expansion in this IR, with the actual constraint admitted. -/
theorem cover {x} (h : IRReach (ctx .lt) x) : x = state 0 ∨ x = state 1 := by
  induction h with
  | init eq mem _ =>
    obtain rfl := Except.ok.inj (eq.symm.trans start)
    exact .inl (List.mem_singleton.mp mem)
  | step _ eq mem _ ih =>
    rcases ih with rfl | rfl
    · obtain rfl := Except.ok.inj (eq.symm.trans enabled)
      simp only [List.mem_cons,List.not_mem_nil,or_false,or_self] at mem
      exact mem.symm
    · obtain rfl := Except.ok.inj (eq.symm.trans disabled)
      exact .inr (by simpa using mem)

private theorem permit (x : SpockIR.Val) : (ctx .lt).stateIn x = .ok true := by
  have pass : (ctx .lt).predicate 0 x = .ok true := by
    unfold SpockIR.Ctx.predicate SpockIR.eval
    rw [show SpockIR.budget = (SpockIR.budget-1)+1 from rfl]
    simp [ctx,context,tree,frame,SpockIR.evalF]
    rfl
  change SpockIR.holdAll _ [0] = _
  rw [SpockIR.holdAll,pass]
  rfl

theorem both : IRReach (ctx .lt) (state 1) ∧ IRReach (ctx .le) (state 1) := by
  have m : (ctx .le).initStates = .ok [state 0] := by apply result; decide +kernel
  have e : (ctx .le).successors (state 0) = .ok [state 1,state 0,state 0] := by
    apply result
    decide +kernel
  refine ⟨.step (.init start (.head _) (permit _)) enabled (.head _) ?_,
    .step (.init m (.head _) ?_) e (.head _) ?_⟩
  all_goals apply result; decide +kernel

private theorem here {n : Int} {l} (h : (ctx .lt).predicate 1 (state n) = .ok true)
    (live : l ≠ []) : IRLocal (ctx .lt) (state n) l := by
  refine ⟨⟨⟨trivial,trivial⟩,?_⟩,fun _ empty => (live empty).elim,?_⟩
  · intro f hf
    obtain rfl := List.mem_singleton.mp (show f ∈ [1] from hf)
    exact h
  · intro y _
    have ok : (ctx .lt).inModel (state n) y = .ok true := by
      rw [SpockIR.Ctx.inModel,permit]
      rfl
    refine ⟨⟨true,ok⟩,?_,fun _ g mem => False.elim (List.not_mem_nil (a := g) mem)⟩
    rw [ok]
    intro bad
    cases bad

theorem safe_ir : IRSafe (ctx .lt) := by
  constructor
  · intro f mem
    exact False.elim (List.not_mem_nil (a := f) mem)
  · refine ⟨_,start,⟨state 0,.head _,permit _⟩,fun x _ => ⟨⟨true,permit _⟩,?_⟩⟩
    rw [permit]
    intro bad
    cases bad
  · intro x r
    rcases cover r with rfl | rfl
    · exact ⟨_,enabled,here (by apply result; decide +kernel) (by simp)⟩
    · exact ⟨_,disabled,here (by apply result; decide +kernel) (by simp)⟩

theorem checked_at {f : FileSites} {src : Source}
    (v : Valid (inputAt f) f.exterior.selection.key src) :
    ∃ t, accept (inputAt f) f.exterior.selection.key = .ok t ∧ t.invNames = ["safe"] ∧
      checkLowering (ctx .lt) t.model.M = true ∧ checkLowering (ctx .le) t.model.M = false ∧
      IRSafe (ctx .lt) ∧ Pipeline.SafeC t.model.M ∧ SourceSafe src := by
  obtain ⟨t,a,label,eq,agreement⟩ := exact_target v
  have pass : checkLowering (ctx .lt) t.model.M = true := by rw [eq]; exact compared
  have safe := checkLowering_sound pass safe_ir
  exact ⟨t,a,label,pass,by rw [eq]; exact refused,safe_ir,safe,agreement.mpr safe⟩

theorem checked :
    ∃ src t, Valid input "demo" src ∧ accept input "demo" = .ok t ∧ t.invNames = ["safe"] ∧
      checkLowering (ctx .lt) t.model.M = true ∧ checkLowering (ctx .le) t.model.M = false ∧
      IRSafe (ctx .lt) ∧ Pipeline.SafeC t.model.M ∧ SourceSafe src := by
  obtain ⟨src,v⟩ := valid
  obtain ⟨t,rest⟩ := checked_at v
  exact ⟨src, t, v, rest⟩

/-- This recognizer checks a fixed dump, including its model name.
Lowering alone (checked_at) does not establish matching names. -/
theorem recognized_at {f : FileSites} {src : Source}
    (v : Valid (inputAt f) f.exterior.selection.key src) (name : (tree .lt).model.name = f.exterior.selection.key)
    {s} (ok : recognize s = some .lt) :
    ∃ p c t, decode s = .ok p ∧ p.model.name = f.exterior.selection.key ∧ SpockIR.Ctx.load p = .ok c ∧
      accept (inputAt f) f.exterior.selection.key = .ok t ∧ t.invNames = ["safe"] ∧ checkLowering c t.model.M = true ∧
      IRSafe c ∧ Pipeline.SafeC t.model.M ∧ SourceSafe src := by
  obtain ⟨t,a,label,pass,_,rest⟩ := checked_at v
  exact ⟨tree .lt,_,t,exact_decode.mp ok,name,loaded .lt,a,label,pass,rest⟩

theorem recognized {s} (ok : recognize s = some .lt) :
    ∃ p c src t, decode s = .ok p ∧ SpockIR.Ctx.load p = .ok c ∧ Valid input "demo" src ∧
      accept input "demo" = .ok t ∧ t.invNames = ["safe"] ∧ checkLowering c t.model.M = true ∧
      IRSafe c ∧ Pipeline.SafeC t.model.M ∧ SourceSafe src := by
  obtain ⟨src,v⟩ := valid
  obtain ⟨p,c,t,decoded,_,loaded,rest⟩ := recognized_at v rfl ok
  exact ⟨p, c, src, t, decoded, loaded, v, rest⟩


/-! Vary only the operand in the strict program term. No decoding or
export claim is made for the parameterized family. -/
namespace Unary

def program (k : Int) := frame (branchesAt k (test .lt))
def run (k : Int) := context (program k)
variable {k : Int}


theorem loaded (k : Int) : SpockIR.Ctx.load (program k) = .ok (run k) := rfl

/-- The lift uses 0 - k while the accepted model has a literal -k.
Checked constant evaluation compares them after checking k itself. -/
theorem compared (fit : i64 k = true) :
    checkLowering (run k) (targetAt (-k)) = true := by
  let receiver : TypedTLA.Expr := .add (.var "self") (.intLit 1)
  let sub : TypedTLA.Expr := .sub (.intLit 0) (.intLit k)
  let lit : TypedTLA.Expr := .intLit (-k)
  -- The direct comparison succeeds before the alias-normalized alternative.
  change ((((ceq cfgE sub lit || ceq cfgE (.add receiver sub) (.add receiver lit)) &&
    true || false || false) || _) && true && true && true && true && true) = true
  suffices h : ceq cfgE sub lit = true by rw [h]; rfl
  unfold ceq
  change decide (TypedTLA.evalM cfgE .empty (fun _ => none) sub =
    TypedTLA.evalM cfgE .empty (fun _ => none) lit) = true
  apply decide_eq_true
  simp [sub,lit,TypedTLA.evalM,cfgE,Pipeline.Surface.elabCfg,TypedTLA.IntMode.chk,
    show TypedTLA.inI64b 0 = true by decide, show TypedTLA.inI64b k = true from fit]

open SpockIR (stepD sem semAt evalF budget maxDepth)
private def env (n : Int) := (SpockIR.Env.new 3).put 0 (state n)

private def yieldN (n : Int) : Option (Composed.Out SpockIR.Val SpockIR.Err Unit) :=
  some (.ok () (state n))

private def fault (n : Int) : Option (Composed.Out SpockIR.Val SpockIR.Err Unit) :=
  some (.err (Ordered.overflow n) default)

/-- The failed initializer preempts the choice. A failed guard instead
leaves one successful outcome on each side of the error. -/
def events (k n : Int) : SpockIR.Outs :=
  let x := n+1 + -k
  if i64 (n+1) then
    if i64 x then
      if i64 (x+1) then
        if x+1 < 2 then [yieldN 1, yieldN x, yieldN x] else [yieldN 1, yieldN x]
      else [yieldN 1, fault (x+1), yieldN x]
    else [fault x]
  else [fault (n+1)]

private theorem init_eval (fit : i64 k = true) (neg : i64 (-k) = true) (n : Int) :
    (sem (run k) maxDepth).eval (env n) (init k) =
      if i64 (n+1) then SpockIR.chk (n+1 + -k) else .error (Ordered.overflow (n+1)) := by
  simp only [init,int,self,sem,show budget - 1 = (budget-5)+4 from rfl,semAt,evalF]
  change (do
    let a ← SpockIR.chk (n+1)
    let b ← (do SpockIR.chk (-(← (← SpockIR.chk k).asInt)))
    SpockIR.binaryVals .add a b) = _
  rw [Ordered.checked_ir k,ite_eq_left fit,Ordered.checked_ir (n+1)]
  split
  · change (do SpockIR.binaryVals .add (.int (n+1)) (← SpockIR.chk (-k))) = _
    rw [Ordered.checked_ir (-k),ite_eq_left neg]
    rfl
  · rfl

private theorem guard_eval (k n m : Int) :
    (sem (run k) maxDepth).eval ((env n).put 1 (.int m)) (test .lt) =
      if i64 (m+1) then .ok (.bool (decide (m+1 < 2))) else .error (Ordered.overflow (m+1)) := by
  simp only [test,int,x,sem,show budget - 1 = (budget-5)+4 from rfl,semAt,evalF]
  change (do
    let i ← ((do
      let z ← SpockIR.chk (m+1)
      match (((env n).put 1 (.int m)).put 2 z)[2]? with
      | some v => pure v
      | none => SpockIR.unsup "no local 2") : SpockIR.M SpockIR.Val)
    SpockIR.binaryVals .lt i (.int 2)) = _
  rw [Ordered.checked_ir]
  split <;> rfl

theorem stream (fit : i64 k = true) (neg : i64 (-k) = true) (n : Int) :
    SpockIR.outs (SpockIR.actionProg (run k) maxDepth (program k).model.next [state n]) =
      events k n := by
  change SpockIR.outs (stepD (sem (run k) maxDepth) (env n) (branchesAt k (test .lt))) = _
  rw [branchesAt,stepD,init_eval fit neg,events]
  dsimp only
  split
  · rw [Ordered.checked_ir]
    split
    · rw [SpockIR.Prog.lift]
      simp only [stepD,SpockIR.anyD,guard_eval]
      simp only [sem,show budget - 1 = (budget-4)+3 from rfl,semAt,evalF,SpockIR.evalsF,
        int,x,List.mapM_nil,List.mapM_cons]
      split
      · by_cases h : n+1 + -k + 1 < 2 <;>
          simp only [h,↓reduceIte,decide_true,decide_false] <;> rfl
      · rfl
    · rfl
  · rfl

theorem successors (fit : i64 k = true) (neg : i64 (-k) = true) (n : Int) :
    (run k).successors (state n) =
      if i64 (n+1) then
        if i64 (n+1 + -k) then
          if i64 (n+1 + -k + 1) then
            .ok ((if n+1 + -k + 1 < 2 then [1,n+1 + -k,n+1 + -k] else [1,n+1 + -k]).map state)
          else .error (Ordered.overflow (n+1 + -k + 1))
        else .error (Ordered.overflow (n+1 + -k))
      else .error (Ordered.overflow (n+1)) := by
  change SpockIR.collect (SpockIR.outs
    (SpockIR.actionProg (run k) maxDepth (program k).model.next [state n])) = _
  rw [stream fit neg,events]
  dsimp only
  repeat' first | rfl | split

theorem permit (k : Int) (v : SpockIR.Val) : (run k).stateIn v = .ok true := by
  have pass : (run k).predicate 0 v = .ok true := by
    unfold SpockIR.Ctx.predicate SpockIR.eval
    rw [show budget = (budget-1)+1 from rfl]
    simp [run,context,program,frame,evalF]
    rfl
  change SpockIR.holdAll _ [0] = _
  rw [SpockIR.holdAll,pass]
  rfl

theorem start (k : Int) : (run k).initStates = .ok [state 0] := by
  change SpockIR.collect (SpockIR.outs (stepD (sem (run k) maxDepth)
    (SpockIR.Env.new 0) (ScalarDemo.Export.record (int 0)))) = _
  simp only [int,stepD,sem,show budget - 1 = (budget-4)+3 from rfl,semAt,evalF,
    SpockIR.evalsF,List.mapM_cons,List.mapM_nil]
  rfl

theorem predicate (k n : Int) : (run k).predicate 1 (state n) = .ok (decide (n < 2)) := by
  unfold SpockIR.Ctx.predicate SpockIR.eval
  rw [show budget = (budget-3)+3 from rfl]
  simp [run,context,program,frame,self,int,evalF]
  rfl

/-- With no adjustment, the two complete steps 0 → 1 → 2 already break
the named invariant. This is independent of the later expansion error. -/
theorem zero : IRReach (run 0) (state 2) ∧ (run 0).predicate 1 (state 2) = .ok false := by
  have a : (run 0).successors (state 0) = .ok [state 1,state 1] :=
    successors (by decide) (by decide) 0
  have b : (run 0).successors (state 1) = .ok [state 1,state 2] :=
    successors (by decide) (by decide) 1
  have edge (n m) : (run 0).inModel (state n) (state m) = .ok true := by
    rw [SpockIR.Ctx.inModel,permit]; rfl
  exact ⟨.step (.step (.init (start 0) (.head _) (permit _ _)) a (.head _) (edge 0 1))
    b (.tail _ (.head _)) (edge 1 2),predicate 0 2⟩

/-- A positive operand bounds every admitted successor above by one.
This says nothing about the existence of a complete next expansion. -/
theorem invariant (lo : 0 ≤ k) (fit : i64 k = true) (neg : i64 (-k) = true) :
    (∀ s, IRReach (run k) s → (run k).predicate 1 s = .ok true) ↔ 0 < k := by
  constructor
  · intro ok
    apply Classical.byContradiction
    intro h
    obtain rfl : k = 0 := by omega
    have bad := ok _ zero.1
    rw [zero.2] at bad
    cases bad
  intro pos s path
  have cover : ∃ n, s = state n ∧ n ≤ 1 := by
    induction path with
    | init eq mem _ =>
      obtain rfl := Except.ok.inj (eq.symm.trans (start k))
      exact ⟨0,List.mem_singleton.mp mem,by decide⟩
    | step _ eq mem _ ih =>
      obtain ⟨n,rfl,hi⟩ := ih
      rw [successors fit neg] at eq
      repeat' first | contradiction | split at eq
      all_goals
        cases eq
        simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false,or_self] at mem
        rcases mem with rfl | rfl
        · exact ⟨1,rfl,by decide⟩
        · exact ⟨n+1 + -k,rfl,by omega⟩
  obtain ⟨n,rfl,hi⟩ := cover
  rw [predicate,decide_eq_true (by omega : n < 2)]

end Unary

/-! The strict k = 2 capture changes just the integer under unary negation.
Reuse the complete program frame and both lexical slots. -/
namespace Descent

def program := frame (branchesAt 2 (test .lt))
def c := context program

private def isStep : SpockIR.Step → Bool
  | branchesAt 2 (test .lt) => true
  | _ => false

/-- Check every retained field after decoding. Byte recognition is tested separately. -/
def matchesIR (p : SpockIR.Program) := (body? p).any isStep

theorem exact_program {p} : matchesIR p = true ↔ p = program := by
  have eq (s) : isStep s = true ↔ s = branchesAt 2 (test .lt) := by
    constructor
    · intro h
      unfold isStep at h
      split at h
      · rfl
      · contradiction
    · rintro rfl
      rfl
  simp [matchesIR,Option.any_eq_true,eq,body_iff,program]

theorem loaded : SpockIR.Ctx.load program = .ok c := rfl

/-- The original strict instance and this one agree only on the diagonal. -/
theorem pairs :
    checkLowering (ctx .lt) target = true ∧ checkLowering c (targetAt (-2)) = true ∧
    checkLowering c target = false ∧ checkLowering (ctx .lt) (targetAt (-2)) = false :=
  ⟨compared,Unary.compared (by decide),by decide +kernel,by decide +kernel⟩

/-- Both additions are checked before the choice. The inner x is n and the
two returns read the outer x, so both copies of n - 1 survive in order. -/
theorem descent (n : Int) (lo : SpockIR.i64min < n) (hi : n ≤ 1) :
    c.successors (state n) = .ok [state 1,state (n-1),state (n-1)] := by
  unfold SpockIR.i64min at lo
  have a : i64 (n+1) = true := by simp [i64]; omega
  have b : i64 (n-1) = true := by simp [i64]; omega
  have d : i64 n = true := by simp [i64]; omega
  change (Unary.run 2).successors (state n) = _
  rw [Unary.successors (by decide) (by decide)]
  simp [a,show n+1 + -2 = n-1 by omega,b,d,show n < 2 by omega]

private theorem permit (v : SpockIR.Val) : c.stateIn v = .ok true := Unary.permit 2 v

private theorem start : c.initStates = .ok [state 0] := Unary.start 2

/-- Follow the second arm from reset for 2^63 admitted edges. -/
theorem hit : IRReach c (state SpockIR.i64min) := by
  have path (i : Nat) (lim : (i:Int) ≤ 9223372036854775808) : IRReach c (state (-(i:Int))) := by
    induction i with
    | zero => exact .init start (.head _) (permit _)
    | succ i ih =>
      rw [show -((i.succ:Nat):Int) = -(i:Int)-1 by omega]
      refine .step (ih (by omega)) (descent _ (by unfold SpockIR.i64min; omega) (by omega))
        (.tail _ (.head _)) ?_
      rw [SpockIR.Ctx.inModel,permit]
      rfl
  exact path 9223372036854775808 (by decide)

theorem failed : c.successors (state SpockIR.i64min) =
    .error (.undefined "integer overflow: -9223372036854775809") := by
  have eq : (match c.successors (state SpockIR.i64min) with
    | .error (.undefined msg) => msg
    | _ => "") = "integer overflow: -9223372036854775809" := by decide +kernel
  split at eq
  · rw [← eq]; assumption
  · contradiction

theorem direct : ¬ IRSafe c := by
  intro ok
  obtain ⟨_,done,_⟩ := ok.local_ _ hit
  rw [failed] at done
  contradiction

/-- The named invariant at function 1 holds even at the failing origin. -/
theorem invariant {v} (h : IRReach c v) : c.predicate 1 v = .ok true := by
  exact (Unary.invariant (k := 2) (by decide) (by decide) (by decide)).mpr (by decide) v h

end Descent

end Pipeline.Surface.Tr.Fragment.Preservation.Cases.LexicalGuard.ThreeArm.Dump
