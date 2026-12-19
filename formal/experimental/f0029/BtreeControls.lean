import BtreeInput
import ModelResolveControls

namespace F0029.Cohort.Btree
open Machine TypedTLA Pipeline
set_option maxRecDepth 32768
set_option maxHeartbeats 64000000

/-- Keep the actual scrutinee, guard order and binding span. Only the
constructor or its slot list changes. -/
def patternEdit (tag : String) (arity : Nat) := Machine.Controls.change btree
    "find_leaf_to_add" fun f =>
  match f.body with
  | .mk (pre :: .requireLet (.mk (.positional ⟨[id],p⟩ ps) s) rhs a :: tail) e b =>
    let pat := _root_.Surface.Pattern.mk
      (.positional ⟨[{id with text := tag}],p⟩ (ps.take arity)) s
    {f with body := .mk (pre :: .requireLet pat rhs a :: tail) e b}
  | _ => f

def noPivot := Machine.Controls.methods btree (·.filter (·.name.text != "pivot_of"))

theorem refuses :
    (produce (patternEdit "KeyVal" 1) "mc").isNone = true ∧
    (produce (patternEdit "Value" 1) "mc").isNone = true ∧
    (produce noPivot "mc").isNone = true := by
  decide +kernel

-- The first request is an insert. It supplies KeyVal, never KeyOnly.
def blocked : Checked (patternEdit "KeyOnly" 1) "mc" :=
  (produce (patternEdit "KeyOnly" 1) "mc").get (by decide +kernel)

def trace : List Val := Id.run do
  let ([v],false) := tree.model.evA (fun _ => none) tree.model.init | return []
  let (w :: _,false) := tree.model.evA (Model.env v) tree.model.next | return []
  return [w,v]

theorem discriminates :
    trace.length = 2 ∧ isTraceB tree.model trace = true ∧
    replayDead tree.model trace = false ∧ replayDead blocked.model trace = true ∧
    blocked.clean trace = true ∧ trace.all (fun v =>
      blocked.model.invs.all (fun φ => isTrue (blocked.model.ev (Model.env v) φ))) = true := by
  decide +kernel

theorem deadlock :
    blocked.source.trace trace ∧ blocked.Clean trace ∧
    ¬ Safe blocked.model ∧ ¬ blocked.source.safe := by
  obtain ⟨_,_,_,bad,clean,_⟩ := discriminates
  have unsafeCore := replay_refutes (tr := trace) (M := blocked.model) (.inr (.inr bad))
  exact ⟨(blocked.trace_iff trace).mp (replay_deadlock bad).2.1,blocked.clean_sound clean,
    unsafeCore,fun h => unsafeCore (blocked.safe_iff.mpr h)⟩

#print axioms refuses
#print axioms discriminates
#print axioms deadlock
end F0029.Cohort.Btree
