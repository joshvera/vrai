import TwoPhase
import LostUpdateDifferential

namespace F0029.TwoPhase
open Machine Machine.Controls LostUpdate.Differential Pipeline

#guard (produce graph "three_rms").isSome
#guard (produce graph "three_rms").any fun c =>
  verifyK c.model 32 && (SearchK.search c.model 32).toList.length == 288

def compare (g : _root_.Surface.Graph) :=
  plain g "three_rms" && match produce g "three_rms", reference g "three_rms" with
    | some c, some (t,m) => decide (c.source.plan.state.core = t) && agree c.model m
    | _,_ => false

#guard compare graph

-- Releasing commit before all participants have prepared can leave
-- different managers in Aborted and Committed at the same time.
def premature := change graph "tm_commit" fun f =>
  match f.body with
  | .mk [.require (.mk (.binary .and a _) _) s] e sp =>
    {f with body := .mk [.require a s] e sp}
  | _ => f

#guard (produce premature "three_rms").any fun c =>
  let tr := findBad c.model 32
  !verifyK c.model 32 && replayInv c.model tr 0 && c.clean tr

#guard compare premature

-- Flip the commit payload. Safety still holds, but
-- the comparison must detect the change in the state, even if unused.
def decision (v : _root_.Surface.Expr → _root_.Surface.Expr) :=
  LostUpdate.Controls.changeRecord graph "tm_commit" "tm_state" fun
    | .mk (.struct p [] [(k,some e)] none) s => .mk (.struct p [] [(k,some (v e))] none) s
    | e => e

def flipped := decision fun | .mk _ s => .mk (.bool false) s

#guard (Machine.Controls.result flipped "three_rms").any fun m => verifyK m 32 && !agree m checked.model
#guard compare flipped

def wrongType := decision fun | .mk _ s => .mk (.int 1) s
#guard (readSource wrongType "three_rms").isSome && (Machine.Controls.result wrongType "three_rms").isNone &&
  !plain wrongType "three_rms" && (reference wrongType "three_rms").isNone

def wrongField := LostUpdate.Controls.changeRecord graph "tm_commit" "tm_state" fun
  | .mk (.struct p [] [(k,e)] none) s => .mk (.struct p [] [({k with text := "missing"},e)] none) s
  | e => e

#guard (Machine.Controls.result wrongField "three_rms").isNone && !plain wrongField "three_rms"

-- A declaration with the same sum encoding as a different variant
-- must stay distinct until checks finish. The unused declaration is harmless.
def aliasLayout := editItems graph (·.flatMap fun
  | .type t => match t.name.text, t.def_ with
    | "TMState", .variant cs =>
      let renamed := cs.map fun c => {c with name := {c.name with text := "Other" ++ c.name.text}}
      let u := {t with name := {t.name with text := "Other"}, def_ := .variant renamed}
      [.type t,.type u]
    | _, _ => [.type t]
  | x => [x])

def mixed := LostUpdate.Controls.changeRecord aliasLayout "init" "tm_state" fun
  | .mk (.path ⟨[x],p⟩) s => .mk (.path ⟨[{x with text := "OtherInit"}],p⟩) s
  | e => e

#guard plain aliasLayout "three_rms" && !plain mixed "three_rms"
#guard (Machine.Controls.result mixed "three_rms").isNone
#guard compare aliasLayout

-- A wrong payload can otherwise look well typed when both operands
-- of equality use the same erroneous argument type.
def malformed := Machine.Term.inr .bool (.ascribe .bool (.int 1))
#guard (infer (fun _ => none) (.eq malformed malformed)).isNone
#guard (infer (fun _ => none) (.union (.singleton (.int 1)) (.emptySet .bool))).isNone

-- Compare complete output at each of the three supported domain sizes.
-- A single manager cannot disagree with itself, even under the mutant.
#guard [1,2,3].all fun n => [graph,flipped,premature].all fun g =>
  compare (relabel g (·.take n))

#guard [1,2,3].all fun n =>
  (produce (relabel premature (·.take n)) "three_rms").any fun c =>
    let m := c.model
    let tr := findBad m 32
    if n == 1 then verifyK m 32 else replayInv m tr 0 && c.clean tr

-- Add a fault exactly when consistency fails, in a separate next
-- branch. The previously found trace still replays at index zero.
def faultAtViolation := change premature "tm_abort" fun f =>
  match f.body with
  | .mk [.require cond s] e b =>
    let ok := _root_.Surface.Expr.mk (.method (.mk .selfValue s) ⟨"consistent",s⟩ []) s
    let plus := _root_.Surface.Expr.mk (.binary .add
      (.mk (.int 9223372036854775807) s) (.mk (.int 1) s)) s
    let test := _root_.Surface.Expr.mk (.binary .eq plus (.mk (.int 0) s)) s
    let guard' := _root_.Surface.Expr.mk (.binary .and (.mk (.binary .or ok test) s) cond) s
    {f with body := .mk [.require guard' s] e b}
  | _ => f

#guard (Machine.Controls.result (relabel premature (·.take 2)) "three_rms").any fun m =>
  let tr := findBad m 32
  (produce (relabel faultAtViolation (·.take 2)) "three_rms").any fun c =>
    replayInv c.model tr 0 && replayErr c.model tr && !c.clean tr

end F0029.TwoPhase
