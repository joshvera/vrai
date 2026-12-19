import LostUpdateInput
import ModelVerdicts

/-! The only model-specific proofs. No hand-written core model, type
annotation for the state, native decision procedure or exporter verdict. -/
namespace F0029.LostUpdate
open Machine Pipeline TypedTLA

def one : Checked graph "one_proc" :=
  (produce graph "one_proc").get (by decide +kernel)

def two : Checked graph "two_procs" :=
  (produce graph "two_procs").get (by decide +kernel)

/-- Fix the entire request list, not just the presence of a false predicate. -/
structure Selected (c : Checked graph name) (labels : List String) : Prop where
  input : produce graph name = some c
  state : c.model.Typed c.source.plan.state.core
  domain : c.source.frame.header.labels.map (·.text) = labels
  init : c.source.frame.header.init.key = ("State","init")
  next : c.source.frame.header.next.key = ("State","next")
  policy : c.model.deadlock = false
  requested : c.source.frame.header.invs.map Frame.Ref.key = [("State","no_lost_update")]
  position : c.source.index 0 = 0
  retained : c.model.invs.length = 1

-- The state record in declaration order. Both traces are newest first,
-- as required by Pipeline.IsTrace. Register values are always zero here.
inductive Tag where
  | first | second | third

def Tag.value : Tag → Val
  | .first => .inl (.bool false)
  | .second => .inr (.inl (.bool false))
  | .third => .inr (.inr (.bool false))

def single (x : Int) (pc : Tag) : Val :=
  .pair (.int x) (.pair (.map [(.atom 0,pc.value)]) (.map [(.atom 0,.int 0)]))

def solo := [single 1 .third, single 0 .second, single 0 .first]

def pairState (x : Int) (a b : Tag) : Val :=
  .pair (.int x) (.pair (.map [(.atom 0,a.value),(.atom 1,b.value)])
    (.map [(.atom 0,.int 0),(.atom 1,.int 0)]))

/-- Forward order is b reads, a reads, b writes, a writes. Both are
done with x = 1, though the domain has two processes. -/
def bothReadZero :=
  [pairState 1 .third .third, pairState 1 .second .third,
   pairState 0 .second .second, pairState 0 .first .second, pairState 0 .first .first]

theorem one_proc :
    Selected one ["a"] ∧ Safe one.model ∧ one.source.safe ∧
    (∀ v, Reachable one.source.starts one.source.follows v ↔ v ∈ solo) ∧
    (∀ v ∈ solo, one.source.observations v = [.ok (.bool true)]) := by
  have ok : verifyK one.model 32 = true := by decide +kernel
  have path : isTraceB one.model solo = true := by decide +kernel
  have cover : (SearchK.search one.model 32).all (fun v => decide (v ∈ solo)) = true := by
    decide +kernel
  refine ⟨⟨produce_complete one,one.typed,?_,?_,?_,?_,?_,?_,?_⟩,
    (one.verified ok).1,(one.verified ok).2,one.exact_reach ok path cover,?_⟩ <;> decide +kernel

theorem two_procs :
    Selected two ["a","b"] ∧ findBad two.model 32 = bothReadZero ∧
    two.Violation bothReadZero 0 ∧
    two.source.observations (pairState 1 .third .third) = [.ok (.bool false)] := by
  have replay : replayInv two.model bothReadZero 0 = true := by decide +kernel
  have clean : two.clean bothReadZero = true := by decide +kernel
  refine ⟨⟨produce_complete two,two.typed,?_,?_,?_,?_,?_,?_,?_⟩,?_,
    two.violation (i := 0) (by rw [show two.source.index 0 = 0 by decide +kernel]; exact replay) clean,?_⟩ <;> decide +kernel

#print axioms Checked.exact_reach
#print axioms Checked.violation
#print axioms one_proc
#print axioms two_procs
end F0029.LostUpdate
