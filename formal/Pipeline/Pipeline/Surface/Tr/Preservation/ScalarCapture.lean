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
@[match_pattern] private def init : SpockIR.Expr :=
  .mk (.binary .add (.mk (.binary .add self (int 1)) 1) (.mk (.unary .neg (int 1)) 1)) 1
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

@[match_pattern] private def branches (g : SpockIR.Expr) : SpockIR.Step :=
  .let_ 1 init (.any [ScalarDemo.Export.record (int 1),
    .ite g (ScalarDemo.Export.record x) .stop,ScalarDemo.Export.record x])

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

theorem checked :
    ∃ src t, Valid input "demo" src ∧ accept input "demo" = .ok t ∧ t.invNames = ["safe"] ∧
      checkLowering (ctx .lt) t.model.M = true ∧ checkLowering (ctx .le) t.model.M = false ∧
      IRSafe (ctx .lt) ∧ Pipeline.SafeC t.model.M ∧ SourceSafe src := by
  obtain ⟨src,v⟩ := valid
  obtain ⟨t,a,label,eq,agreement⟩ := exact_target v
  have pass : checkLowering (ctx .lt) t.model.M = true := by rw [eq]; exact compared
  have safe := checkLowering_sound pass safe_ir
  exact ⟨src,t,v,a,label,pass,by rw [eq]; exact refused,safe_ir,safe,agreement.mpr safe⟩

theorem recognized {s} (ok : recognize s = some .lt) :
    ∃ p c src t, decode s = .ok p ∧ SpockIR.Ctx.load p = .ok c ∧ Valid input "demo" src ∧
      accept input "demo" = .ok t ∧ t.invNames = ["safe"] ∧ checkLowering c t.model.M = true ∧
      IRSafe c ∧ Pipeline.SafeC t.model.M ∧ SourceSafe src := by
  obtain ⟨src,t,v,a,label,pass,_,rest⟩ := checked
  exact ⟨_,_,src,t,exact_decode.mp ok,loaded .lt,v,a,label,pass,rest⟩

end Pipeline.Surface.Tr.Fragment.Preservation.Cases.LexicalGuard.ThreeArm.Dump
