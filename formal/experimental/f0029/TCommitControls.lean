import TCommit
import LostUpdateDifferential

namespace F0029.Commit
open Machine Machine.Controls LostUpdate.Differential Pipeline

def weaken (g : _root_.Surface.Graph) :=
  change g "can_commit" fun f => {f with body := .mk [] (.mk (.bool true) f.span) f.span}

#guard (produce (weaken graph) "three_rms").any fun c =>
  let tr := findBad c.model 64
  !verifyK c.model 64 && c.clean tr && replayInv c.model tr 0

#guard (Machine.Controls.result (methods graph (·.filter fun f => f.name.text != "not_committed")) "three_rms").isNone

def compareCommit (g : _root_.Surface.Graph) : Bool :=
  plain g "three_rms" && match produce g "three_rms", reference g "three_rms" with
    | some c, some (t,m) => decide (c.source.plan.state.core = t) && agree c.model m
    | _,_ => false

#guard compareCommit graph
#guard compareCommit (weaken graph)
-- Exercise both sides of short-circuiting and strict checking. An
-- unevaluated operand can fault, but a malformed one still fails checking.
def fault := Machine.Term.eq (.add (.int 9223372036854775807) (.int 1)) (.int 0)
def observe (e : Machine.Term) := (Machine.expect .bool (infer (fun _ => none) e)).map fun v =>
  TypedTLA.evalM F0029.cfg .empty (fun _ => none) (v.emit 3)

#guard observe (.conj (.flag false) fault) == some (.ok (.bool false))
#guard observe (.disj (.flag true) fault) == some (.ok (.bool true))
#guard observe (.conj (.flag true) fault) == some .err
#guard observe (.disj (.flag false) fault) == some .err
#guard observe (.disj (.flag true) (.int 1)) == none
#guard observe (.member (.int 0) (.insert (.flag true) (.emptySet .bool))) == none

def conflicting (g : _root_.Surface.Graph) := methods g fun fs =>
  fs ++ fs.filterMap fun f =>
    if f.name.text == "can_commit" then
      some {f with body := .mk [] (.mk (.bool true) f.span) f.span}
    else none

#guard (Machine.Controls.result (conflicting graph) "three_rms").isNone

-- Delete the second binder. The body must not capture a local from a caller.
def missingBinder := change graph "consistent" fun f =>
  match f.body with
  | .mk [] (.mk (.quant .all [x,_] e) s) b =>
    {f with body := .mk [] (.mk (.quant .all [x] e) s) b}
  | _ => f

#guard (Machine.Controls.result missingBinder "three_rms").isNone

-- Keep the request but replace the helper result with a non-Boolean.
def wrongResult := change graph "can_commit" fun f =>
  {f with body := .mk [] (.mk (.int 1) f.span) f.span}

#guard (readSource wrongResult "three_rms").isSome && (Machine.Controls.result wrongResult "three_rms").isNone

-- Quantified atom locals require the same routing as action parameters.
def managerKey := change graph "consistent" fun f =>
  match f.body with
  | .mk [] (.mk (.quant .all bs (.mk [] (.mk (.unary .not (.mk (.binary .and
      (.mk (.binary .eq (.mk (.index tbl key) ix) tag) eqsp) right) conj)) neg) body)) s) b =>
    let k := Raw.branch (.mk (.bool true) ⟨9001,9002⟩) key
      (.mk (.block (.mk [] (Raw.path ⟨"rm2",⟨9003,9004⟩⟩ ⟨9003,9004⟩ ⟨9003,9004⟩)
        ⟨9003,9005⟩)) ⟨9003,9005⟩) ⟨9006,9007⟩ ⟨9000,9008⟩
    let left := _root_.Surface.Expr.mk (.binary .eq (.mk (.index tbl k) ix) tag) eqsp
    let e := _root_.Surface.Expr.mk (.unary .not (.mk (.binary .and left right) conj)) neg
    {f with body := .mk [] (.mk (.quant .all bs (.mk [] e body)) s) b}
  | _ => f

#guard plain managerKey "three_rms" && (reference managerKey "three_rms").isSome
#guard compareCommit managerKey

end F0029.Commit
