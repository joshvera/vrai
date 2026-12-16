import Pipeline.Surface.Tr.Preservation.ActionForest

/-! Experimental F0019 / #249. Concrete source declarations and the checker
slots consumed by the translator. No front-end acceptance premise. -/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Composition.Examples
open _root_.Surface TypedTLA ChoiceShape Cases.ChoiceList InlineResolution MixedActuals

def schema : Schema := ⟨"S",[],[("n",.int)]⟩

def offset : MixedActuals.Arg :=
  ⟨Witness.ident "x" 15,18,⟨15,21⟩,none,.shift 120 1 ⟨129,130⟩ ⟨120,130⟩⟩

def seven : MixedActuals.Arg :=
  ⟨Witness.ident "y" 65,68,⟨65,71⟩,none,.literal 7 ⟨150,151⟩⟩

def helper (body : _root_.Surface.Block) : Target :=
  ⟨"S::put",⟨false,.action,Witness.ident "put" 5,Witness.receiver 9,[offset.param],
    Witness.ty "S" 24,body,⟨0,59⟩,[]⟩,0⟩

def reset : Target :=
  ⟨"reset",⟨false,.action,Witness.ident "reset" 60,none,[seven.param],Witness.ty "S" 74,
    .mk [] (Witness.ret 80 90 (Witness.ref "y" 87)) ⟨78,92⟩,⟨60,92⟩,[]⟩,0⟩

def call := methodAt (Witness.ident "put" 116) ⟨111,115⟩ ⟨111,131⟩ [offset]
def other := freeAt (Witness.path "reset" 144) ⟨144,149⟩ ⟨144,152⟩ [seven]

variable (body : _root_.Surface.Block)

def defs : Definitions := fun p =>
  if p.lo == 116 then some (helper body).decl else if p.lo == 144 then some reset.decl else none

def table : Check.St :=
  { units := #[], model := ⟨Witness.model.name,Witness.model.span,Witness.model.entries⟩
    types := #[⟨"E",Capture.tags⟩,⟨"S",Capture.state⟩]
    fnDefs := (∅ : Std.HashMap String (SFn × Nat))
      |>.insert "S::put" ((helper body).decl,0) |>.insert "reset" (reset.decl,0)
    callables := (∅ : Std.HashMap String Check.Callable)
      |>.insert "S::put" (.action [.def_ 1,.int] (.def_ 1)) |>.insert "reset" (.action [.int] (.def_ 1))
    resAt := (∅ : Std.HashMap (Nat × Nat × Nat) Check.Res)
      |>.insert (0,116,119) (.fn "S::put") |>.insert (0,144,149) (.fn "reset")
      |>.insert (0,87,88) (.local_ "y") |>.insert (0,47,48) (.local_ "x")
    tyAt := (∅ : Std.HashMap (Nat × Nat × Nat) Check.Ty)
      |>.insert (0,120,124) (.def_ 1) |>.insert (0,120,126) .int |>.insert (0,129,130) .int
      |>.insert (0,150,151) .int |>.insert (0,80,90) (.def_ 1) |>.insert (0,40,55) (.def_ 1) }

abbrev context := Capture.stepCx (table body)

theorem layout : ChoiceBridge.Layout (context body) 1 :=
  ⟨⟨⟨rfl,rfl,rfl,rfl⟩,rfl⟩,rfl⟩

scoped macro "action_slot" : tactic => `(tactic|
  (simp only [ChoiceBridge.NumberAt, ChoiceBridge.StateAt, context, Capture.stepCx,
    bvAt, _root_.Surface.Expr.sp, Cx.tyAtRec, Cx.resAtRec, Target.context, table, helper, reset, offset, seven,
    scopeAfter, List.foldl_cons, List.foldl_nil, Scope.push, initialScope, Cx.bind, Cx.bindVar,
    Witness.path, Witness.ident, Std.HashMap.get?_insert]
   simp (config := { decide := true }) <;> rfl))

theorem put_site : Resolved (context body) 1 (defs body) (Witness.ident "put" 116).span
    (helper body) [offset] := by
  refine ⟨rfl,⟨by action_slot,rfl⟩,.unitKey (by action_slot) (by action_slot),rfl,rfl,rfl,?_,?_⟩
  · intro a h
    obtain rfl := List.mem_singleton.mp h
    exact ⟨by action_slot,by action_slot,by action_slot⟩
  · intro a h
    obtain rfl := List.mem_singleton.mp h
    decide

theorem reset_leaf : Leaf schema (defs body) (context body) 20 other := by
  have site : Resolved (context body) 1 (defs body) (Witness.path "reset" 144).span reset [seven] := by
    refine ⟨rfl,⟨by action_slot,rfl⟩,.unitKey (by action_slot) (by action_slot),rfl,rfl,rfl,?_,?_⟩
    · intro a h
      obtain rfl := List.mem_singleton.mp h
      change ChoiceBridge.NumberAt _ _
      action_slot
    · intro a h
      obtain rfl := List.mem_singleton.mp h
      decide
  exact free (Witness.path "reset" 144) ⟨144,149⟩ ⟨144,152⟩
    (x := "y") (pos := 87) (lo := 80) (hi := 90) (outer := ⟨78,92⟩)
    (layout body) rfl site (by action_slot) rfl rfl (.head _) (by action_slot) (by action_slot) (by decide)

def scope := scopeAfter (initialScope (context body) (helper body)) [offset]

/-- Adding a new put body needs only its builder evidence. -/
theorem put {ss e p} (shape : body = .mk ss e p)
    (built : (Builder.build 1 "n" (scope body).callee (scope body).env 16 15 ss e).isSome = true) :
    Leaf schema (defs body) (context body) 20 call :=
  method (Witness.ident "put" 116) ⟨111,115⟩ ⟨111,131⟩ (k := 8)
    (param := ⟨.move,9,13⟩) (ss := ss) (tail := e) (outer := p)
    (layout body) rfl rfl (put_site body) (by action_slot) rfl shape built (by decide)

def direct : _root_.Surface.Block := .mk [] (Witness.ret 40 55 (Witness.ref "x" 47)) ⟨27,58⟩

theorem put_leaf : Leaf schema (defs direct) (context direct) 20 call := by
  apply put direct (ss := []) (e := Witness.ret 40 55 (Witness.ref "x" 47)) (p := ⟨27,58⟩) rfl
  apply Builder.complete
  refine .ret _ _ rfl ?_ (.read _ ?_ rfl rfl)
  all_goals unfold scope; action_slot

theorem mismatched :
    ¬ Resolved (context direct) 1 (fun _ => some reset.decl) (Witness.ident "put" 116).span
      (helper direct) [offset] := by
  intro h
  have eq := congrArg (fun f => f.selfParam) (Option.some.inj h.source)
  cases eq

def arms := [call,anyAt ⟨138,159⟩ [other,call]]
def tree := anyAt ⟨106,160⟩ arms

theorem nested (first : Leaf schema (defs body) (context body) 20 call) :
    Sized schema (defs body) (context body) 20 tree := by
  have shape : Forest (fun e => e = call ∨ e = other) anyAt arms :=
    .cons (.inl rfl) (.fork _ (.cons (.inr rfl) (.cons (.inl rfl) .nil)) .nil)
  apply forest _ shape
  rintro _ (rfl | rfl)
  · exact first
  · exact reset_leaf body

/-- Synthetic ASTs retain repeated nodes and reuse their lookup entries. -/
def step (enabled : Bool) : SFn :=
  ⟨false,.action,Witness.ident "step" 170,Witness.receiver 175,[],Witness.ty "S" 182,
    .mk [.require (.mk (.bool enabled) ⟨100,104⟩) ⟨93,105⟩] tree ⟨92,161⟩,⟨91,161⟩,[]⟩

def run (enabled : Bool) :=
  stepActOf (table body) .int (step enabled,0,"S::step") Γ true

theorem running (first : Leaf schema (defs body) (context body) 20 call) (enabled : Bool) :
    ∃ t, run body enabled = .ok t ∧ ∀ n,
      Same "n" (if enabled then expand schema (defs body) n 3 tree else ([],false))
        (evalActionM elabCfg (targetEnv n) t.a) := by
  have fits : Fits 3 tree := by
    simp [tree,arms,Fits,anyAt,call,other,methodAt,freeAt]
  have tail := nested body first 3 998 fits (by decide)
  have lay : Layout schema 1 (context body) "n" := ⟨rfl,⟨(layout body).plain,(layout body).slot⟩,rfl⟩
  have ok := guarded ⟨93,105⟩ lay rfl (.flag ⟨100,104⟩ enabled) (bare tail)
  obtain ⟨t,hit,same⟩ := selected (f := step enabled) (st := table body) (key := "S::step")
    (u := 0) (p := ⟨175,179⟩) (outer := ⟨92,161⟩) rfl rfl rfl rfl ok
  exact ⟨t,hit,fun n => by cases enabled <;> exact same n⟩

theorem observed {r : Raw} {out : List Val × Bool} {ns : List Int} {failed : Bool}
    (eq : Same "n" r out) (src : r = (ns.map (row "n"),failed)) :
    out = (ns.map Val.int,failed) := by
  obtain ⟨vs,rows,values,err⟩ := eq
  rw [src] at rows err
  have inj : ns = vs := by
    let read : Record → Int := fun r => match r with
      | (_, .int i) :: _ => i
      | _ => 0
    have h := congrArg (List.map read) rows
    simpa [List.map_map,Function.comp_def,read,row] using h
  exact Prod.ext (values.trans (congrArg _ inj.symm)) err.symm

theorem outcomes :
    ∃ t, run direct true = .ok t ∧
      evalActionM elabCfg (targetEnv 1) t.a = ([.int 2,.int 7,.int 2],false) ∧
      evalActionM elabCfg (targetEnv 9223372036854775807) t.a = ([.int 7],true) := by
  obtain ⟨t,hit,same⟩ := running direct put_leaf true
  exact ⟨t,hit,observed (ns := [2,7,2]) (same 1) rfl,
    observed (ns := [7]) (same 9223372036854775807) rfl⟩

theorem skipped :
    ∃ t, run direct false = .ok t ∧ ∀ n,
      evalActionM elabCfg (targetEnv n) t.a = ([],false) := by
  obtain ⟨t,hit,same⟩ := running direct put_leaf false
  exact ⟨t,hit,fun n => observed (ns := []) (same n) rfl⟩

theorem insufficient : stepTr Γ (context direct) 2 tree = fuelErr := by
  unfold stepTr tree anyAt
  rw [trA.eq_def]
  simp only [trAny.eq_def,arms,List.mapM_cons,trA.eq_def]
  rfl

end Pipeline.Surface.Tr.Fragment.Preservation.Composition.Examples
