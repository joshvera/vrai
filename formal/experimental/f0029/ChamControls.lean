import ChamState
import ModelResolveControls

namespace F0029.Machine
open TypedTLA

/-- An option action runs exactly the chosen arm with the staged
scrutinee. No default payload can leak into the None branch. -/
theorem option_action (t : Shape) (e : Term) (absent : Step) (x : String) (present : Step)
    (n : Nat) (ρ : ValEnv) :
    (optionAction t e absent x present).run n ρ =
    match e.eval n ρ with
    | .ok (.inl v) => absent.run n (ρ.extend "#case" (.inl v))
    | .ok (.inr v) => present.run n ((ρ.extend "#case" (.inr v)).extend x v)
    | _ => ([],true) := by
  simp only [optionAction,Step.run,Term.eval,Term.evalIn]
  cases e.evalIn n (fun _ => none) ρ with
  | err => rfl
  | ok v =>
    cases v <;> try rfl
    rename_i v
    let r := present.run n ((ρ.extend "#case" (.inr v)).extend x v)
    change together r ([],false) = r
    simp [together]

#print axioms option_action
end F0029.Machine

namespace F0029.Cohort.Cham
open Machine TypedTLA Pipeline
set_option maxRecDepth 32768
set_option maxHeartbeats 48000000

def editMatch (edit : List _root_.Surface.Arm → List _root_.Surface.Arm) :=
  Machine.Controls.change chameneos "meet" fun f =>
    match f.body with
    | .mk ss (.mk (.match_ v arms) sp) s =>
      {f with body := .mk ss (.mk (.match_ v (edit arms)) sp) s}
    | _ => f

-- Remove the distinct-partner guard. A player can now meet itself.
-- The second write replaces the first, so each meeting adds only one.
def solo := editMatch (·.map fun
  | .mk p (.mk (.block (.mk (.require .. :: rest) b s)) sp) a =>
    .mk p (.mk (.block (.mk rest b s)) sp) a
  | arm => arm)

def broken : Checked solo "four" := (produce solo "four").get (by decide +kernel)

def roundState (n : Int) (p : Option Who) : Val :=
  enc ⟨fun i => ⟨.blue, if i = .a then n else 0⟩,p,n⟩

def trace := roundState 4 none :: [3,2,1,0].flatMap
  fun n => [roundState n (some .a),roundState n none]

theorem solo_failure :
    Prepared broken ["N","M"] ["n_and_m_are_positive"] ["sum_met"] 1 false ∧
    broken.Violation trace 0 ∧ replayErr broken.model trace = false ∧
    isTraceB game.model trace = false ∧
    broken.source.observations (roundState 4 none) = [.ok (.bool true),.ok (.bool false)] :=
  ⟨prepare _ (by decide +kernel),broken.violation (by decide +kernel) (by decide +kernel),
    by decide +kernel,by decide +kernel,by decide +kernel⟩

def incomplete := editMatch (·.take 1)
def reversed := editMatch List.reverse

-- The recursive call expects a set, even inside its own declaration.
def wrongArgument := Machine.Controls.change chameneos "total_met" fun f =>
  match f.body with
  | .mk ss (.mk (.if_ test base (some (.mk (.block (.mk localDefs
      (.mk (.binary .add x (.mk (.method self m [.mk none (.mk _ p)]) q)) t) u)) v))) w) z =>
    let call : _root_.Surface.Expr := .mk (.method self m [.mk none (.mk (.int 1) p)]) q
    let alt := _root_.Surface.Expr.mk (.block (.mk localDefs (.mk (.binary .add x call) t) u)) v
    {f with body := .mk ss (.mk (.if_ test base (some alt)) w) z}
  | _ => f

theorem refusals :
    (produce incomplete "four").isNone = true ∧
    (readSource wrongArgument "four").isSome = true ∧
    (produce wrongArgument "four").isNone = true ∧
    (infer (fun _ => none) (.invoke "missing" (.int 0))).isNone = true ∧
    (infer (fun _ => none) (.recursive "f" "x" .int .bool (.name "x") (.flag true))).isNone = true :=
  by decide +kernel

def atDepth (d : Nat) :=
  game.model.invs[1]?.map fun e =>
    evalM {game.model.cfg with fuel := d} .empty (Model.env (roundState 4 none)) e

-- The first nonempty set is inlined. Three more plus the base case
-- need four calls. A fault at three cannot be an invariant witness.
theorem depth_matters :
    atDepth 3 = some .err ∧ atDepth 4 = some (.ok (.bool false)) ∧
    runCalls (fun _ v => .ok v) 0 (.int 3) = .err ∧
    runCalls (fun _ v => .ok v) 1 (.int 3) = .ok (.int 3) := by decide +kernel

#print axioms solo_failure
#print axioms refusals
#print axioms depth_matters
#print axioms ValueIn.complete
#print axioms ValueIn.typed
#print axioms ValueIn.preserves
end F0029.Cohort.Cham
