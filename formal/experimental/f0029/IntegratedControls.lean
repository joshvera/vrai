import IntegratedOrder
import LostUpdateDifferential

namespace F0029.Integrated
open Machine Machine.Controls LostUpdate.Differential Surface

def compare (g : Graph) :=
  plain g "checked" && match produce g "checked", reference g "checked" with
    | some c, some (t,m) => decide (c.source.plan.state.core = t) && agree c.model m
    | _,_ => false

def refused (g : Graph) := (produce g "checked").isNone && !plain g "checked" &&
  (reference g "checked").isNone

#guard [graph, inconsistent, negative].all compare
#guard !agree good.model bad.model && !agree good.model fault.model
#guard !Pipeline.replayInv good.model witness 0 && !Pipeline.replayErr good.model stuck
#guard !fault.clean stuck && !Pipeline.replayInv fault.model stuck 0 && bad.clean witness

elab "staged_input%" : term => quoteGraph IntegratedInput.staged
elab "local_input%" : term => quoteGraph IntegratedInput.localValue

def staged : Graph := staged_input%
def localValue : Graph := local_input%

-- Caller p is true on the first step. Binding the callee's p = false
-- before reading that argument would change count from 2 to 0.
#guard [staged, localValue].all fun g =>
  compare g && (produce g "checked").any fun c => agree good.model c.model

-- x is still in the caller. Renaming the callee's formal leaves a free
-- read in its body, which must fail even in this particular caller.
def captured := change staged "select_value" fun f =>
  {f with params := f.params.map fun
    | .mk x t sp => .mk (if x.text == "x" then {x with text := "z"} else x) t sp}

#guard (readSource captured "checked").isSome && refused captured

-- Here the formal itself is T. The instantiated Nat destination must
-- reach the literal, so the method reads an already-natural x.
elab "parametric_input%" : term => quoteGraph IntegratedInput.parametric

def parametric : Graph := parametric_input%

#guard compare parametric && (produce parametric "checked").any fun c =>
  agree good.model c.model && match decisions c.proof.next with
    | [n,i] => n.result == .nat && n.locals[2]? == some (some .nat) &&
      n.casts.isEmpty && i.result == .int && i.locals[2]? == some (some .int) && i.casts.isEmpty
    | _ => false

def badActual := LostUpdate.Controls.changeRecord parametric "tick" "count" fun
  | .mk (.call f [p,q,.mk none (.mk _ s)]) sp =>
    .mk (.call f [p,q,.mk none (.mk (.unary .neg (.mk (.int 1) s)) s)]) sp
  | e => e

#guard (readSource badActual "checked").isSome && refused badActual

-- The action let has a Nat result, but is absent from the method's
-- formal parameter list. The Int arm still determines a scalar join.
elab "joined_input%" : term => quoteGraph IntegratedInput.joined

def joined : Graph := joined_input%

#guard compare joined && (produce joined "checked").any fun c =>
  agree good.model c.model && Pipeline.verifyK c.model 32 && Pipeline.isTraceB c.model path

-- A guard introduced by a model binder need not be a formal. The
-- later singleton seeds the earlier empty arm in this shared subtree.
def laterSeed : Bool := Id.run do
  let l : Layout := {atom := "User", variants := [], owner := "State",
                     outer := none, tags := [], fields := []}
  let b := Raw.path ⟨"b",default⟩ default default
  let last := Expr.mk (.seq [.mk (.int 1) default]) default
  let e := Raw.branch b (.mk (.seq []) default)
    (.mk (.block (.mk [] last default)) default) default default
  let some v := expression l false ["b"] none e | return false
  let Γ := Context.extend (fun _ => none) "b" .bool
  let some c := Machine.expect (.seq .int) (infer Γ v) | return false
  let run := fun x => TypedTLA.evalM cfg .empty (fun _ => some (.bool x)) (c.emit 1)
  return run true == .ok (.seq []) && run false == .ok (.seq [.int 1])

#guard laterSeed

def changeCall (edit : Ident → Ident → List Arg → Ident × Ident × List Arg) :=
  LostUpdate.Controls.changeRecord graph "tick" "count" fun
    | .mk (.call (.mk (.genericPath ⟨[o],p⟩ ts (some m)) u) args) s =>
      let (o',m',args') := edit o m args
      .mk (.call (.mk (.genericPath ⟨[o'],p⟩ ts (some m')) u) args') s
    | e => e

#guard refused (changeCall fun o m a => ({o with text := "State"},m,a))
#guard refused (changeCall fun o m a => (o,{m with text := "missing"},a))
#guard refused (changeCall fun o m a => (o,m,a.tail))
#guard refused (changeCall fun o m a => (o,m,a.reverse))

def negativeLiteral := change graph "select_value" fun f =>
  {f with body := .mk [] (.mk (.unary .neg (.mk (.int 1) ⟨121,122⟩)) ⟨120,122⟩) f.span}

#guard (readSource negativeLiteral "checked").isSome && refused negativeLiteral

-- Swap the two type arguments at the call sites. Neither the shared
-- declaration span nor the identical core result layouts can tell them apart.
def swapped := change graph "tick" fun f =>
  match f.body with
  | .mk [] (.mk (.struct path tys fields base) sp) s =>
    let fs := fields.map fun (id,e) => (id,e.map fun
      | .mk (.call (.mk (.genericPath p [.mk (.path ⟨[x],q⟩ []) r] m) u) args) v =>
        let k := {x with text := if x.text == "Int" then "Nat" else "Int"}
        .mk (.call (.mk (.genericPath p [.mk (.path ⟨[k],q⟩ []) r] m) u) args) v
      | a => a)
    {f with body := .mk [] (.mk (.struct path tys fs base) sp) s}
  | _ => f

#guard compare swapped && (produce swapped "checked").any fun c =>
  !agree good.model c.model && Pipeline.replayErr c.model [state 2 0 false] &&
  decisions c.proof.next == [expected .int [], expected .nat [(143,144)]]

-- Vary both the selected arm and the signed value in the same exported
-- raw AST. Include a negative x in an unselected arm and near the bounds.
def varied (z : Int) (takeX : Bool) :=
  let g := changeCall fun o m args =>
    let args := match args with
      | [a,.mk none (.mk _ sp),b] => [a,.mk none (.mk (.bool takeX) sp),b]
      | _ => args
    (o,m,args)
  LostUpdate.Controls.changeRecord g "init" "count" fun
    | .mk _ s => .mk (.int z) s

def counts : List Int :=
  [-9223372036854775808, 9223372036854775807] ++
    (List.range 31).map fun n => Int.ofNat ((17*n+3)%31) - 15

#guard counts.all fun z => [true,false].all fun q => compare (varied z q)

#guard (produce (varied (-1) false) "checked").any fun c =>
  let tr := state 0 (-1) true :: stuck
  Pipeline.replayInv c.model tr 0 && c.clean tr && !Pipeline.replayErr c.model stuck

-- New mixed Nat/Int comparison, false at equality. Both the selected
-- arm and the call order matter when a numeric conversion can fail.
#guard compare seven && compare eight && !agree strict.model loose.model
#guard !Pipeline.replayInv loose.model path 0 && !Pipeline.replayErr strict.model path

def wrongOperand := change seven "consistent" fun f =>
  match f.body with
  | .mk [] (.mk (.binary .lt a (.mk _ u)) t) s =>
    {f with body := .mk [] (.mk (.binary .lt a (.mk (.bool true) u)) t) s}
  | _ => f

#guard (readSource wrongOperand "checked").isSome && refused wrongOperand

end F0029.Integrated
