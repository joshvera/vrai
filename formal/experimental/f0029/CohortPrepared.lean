import CohortRaw
import ModelLoad

namespace F0029.Cohort
open Machine TypedTLA Pipeline
variable {g : _root_.Surface.Graph} {name : String}

/-- The lists in a claim are expectations only. Resolution and production
take just the quoted raw graph and selection name. -/
structure Prepared (c : Checked g name) (constants assumptions requests : List String)
    (offset : Nat) (deadlock : Bool) : Prop where
  raw : produce g name = some c
  typed : c.model.Typed c.source.plan.state.core
  loaded : c.load = .ready ∧ c.source.load = .ready
  declared : c.source.plan.constants.map Function.key = constants
  closed : c.source.frame.header.assumptions.refs.map (·.id.text) = assumptions
  roots : c.source.frame.header.invs.map Frame.Ref.key = requests.map ("State",·)
  positions : c.source.index 0 = offset ∧ c.model.invs.length = offset + requests.length ∧
    c.model.assumes.length = assumptions.length
  policy : c.model.deadlock = deadlock
  preservation : Safe c.model ↔ c.source.safe

theorem prepare (c : Checked g name) (h :
    c.load = .ready ∧ c.source.plan.constants.map Function.key = constants ∧
    c.source.frame.header.assumptions.refs.map (·.id.text) = assumptions ∧
    c.source.frame.header.invs.map Frame.Ref.key = requests.map ("State",·) ∧
    c.source.index 0 = offset ∧ c.model.invs.length = offset + requests.length ∧
    c.model.assumes.length = assumptions.length ∧ c.model.deadlock = deadlock) :
    Prepared c constants assumptions requests offset deadlock := by
  obtain ⟨l,d,a,r,o,i,n,p⟩ := h
  exact ⟨produce_complete c,c.typed,⟨l,c.load_eq.symm.trans l⟩,d,a,r,⟨o,i,n⟩,p,c.safe_iff⟩

set_option maxRecDepth 32768
set_option maxHeartbeats 48000000

def threeDisks : Checked hanoi "three_disks" :=
  (produce hanoi "three_disks").get (by decide +kernel)

theorem threeDisks_prepared : Prepared threeDisks
    ["D","N"] [] ["not_solved"] 1 true :=
  prepare _ (by decide +kernel)

#print axioms threeDisks_prepared

def fiveDisks : Checked hanoi "five_disks" :=
  (produce hanoi "five_disks").get (by decide +kernel)

theorem fiveDisks_prepared : Prepared fiveDisks
    ["D","N"] [] ["not_solved"] 1 true :=
  prepare _ (by decide +kernel)

#print axioms fiveDisks_prepared

def river : Checked missionaries_and_cannibals "three_each" :=
  (produce missionaries_and_cannibals "three_each").get (by decide +kernel)

theorem river_prepared : Prepared river
    ["MISSIONARIES","CANNIBALS"] [] ["solution"] 0 true :=
  prepare _ (by decide +kernel)

#print axioms river_prepared

def cons : Checked consensus "inductive" :=
  (produce consensus "inductive").get (by decide +kernel)

theorem cons_prepared : Prepared cons
    [] ["value_nonempty"] ["inv"] 0 false :=
  prepare _ (by decide +kernel)

#print axioms cons_prepared

end F0029.Cohort
