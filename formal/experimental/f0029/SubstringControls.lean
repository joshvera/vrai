import SubstringInput
import CertificatePaths
import ModelResolveControls

namespace F0029.Cohort.Substring
open Machine TypedTLA Pipeline F0029.Certificate
set_option maxRecDepth 32768
set_option maxHeartbeats 48000000

-- Exit at the first loop test even for a nonempty word.
def finishEarly := Machine.Controls.change least_circular_substring "l3" fun f =>
  match f.body with
  | .mk ss (.mk (.struct id ts [(pc,some (.mk (.if_ (.mk _ x) yes no) y))] b) z) sp =>
    let test := _root_.Surface.Expr.mk (.bool false) x
    let v := _root_.Surface.Expr.mk (.if_ test yes no) y
    {f with body := .mk ss (.mk (.struct id ts [(pc,some v)] b) z) sp}
  | _ => f

def early : Checked finishEarly "small" :=
  (produce finishEarly "small").get (by decide +kernel)

def rights : Nat → Val → Val
  | 0, v => v
  | k+1, v => .inr (rights k v)

/-- Word 10, with failure table still NIL and rotation zero. -/
def sample (pc : Val) : Val :=
  let f := (List.range 5).map fun (i : Nat) => (Val.int i, Val.int (-1))
  .pair (.seq [.int 1,.int 0]) (.pair (.int 2) (.pair (.map f)
    (.pair (.int (-1)) (.pair (.int 1) (.pair (.int 0) pc)))))

def start := sample (.inl (.bool false))
def finish := sample (rights 12 (.bool false))
def wrong := [finish,start]

theorem early_failure :
    Prepared early ["CHAR_SET_SIZE","MAX_STRING_LENGTH","NIL"]
      [] ["type_invariant","correctness"] 1 true ∧
    early.Violation wrong 1 ∧ isTraceB small.model wrong = false ∧
    early.source.observations finish = [.ok (.bool true),.ok (.bool true),.ok (.bool false)] :=
  ⟨prepare _ (by decide +kernel),early.violation (by decide +kernel) (by decide +kernel),
    by decide +kernel,by decide +kernel⟩

def sliced (lo hi : Int) : Option EvalRes := do
  let xs := Term.append (.seqOne (.int 1)) (.seqOne (.int 0))
  let v ← Machine.expect (.seq .int) (infer (fun _ => none) (.slice xs (.int lo) (.int hi)))
  return evalM machineCfg .empty (fun _ => none) (v.emit 0)

theorem interval_checks :
    sliced 0 2 = some (.ok (.seq [.int 1,.int 0])) ∧
    sliced 1 2 = some (.ok (.seq [.int 0])) ∧
    sliced 2 2 = some (.ok (.seq [])) ∧
    sliced (-1) 0 = some .err ∧ sliced 1 0 = some .err ∧ sliced 2 3 = some .err ∧
    (infer (fun _ => none) (.slice (.seqOne (.int 0)) (.flag false) (.int 1))).isNone = true :=
  by decide +kernel

theorem path_controls :
    covers small.model 1 start = false ∧ covers early.model 96 start = false ∧
    covers {small.model with next := .req (.boolLit false) small.model.next} 96 start = false ∧
    covers {small.model with next := .any [.ret (.var "self"),.ret (.var "missing")]} 96 start = false ∧
    covers {small.model with next := .any [.ret (.var "self"),.ret (.intLit 0)]} 2 start = false :=
  by decide +kernel

#print axioms early_failure
#print axioms interval_checks
#print axioms path_controls
end F0029.Cohort.Substring
