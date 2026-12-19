import ModelVerdicts
import SurfaceQuote
import AtomInputs

namespace F0029.Handshake
open Machine Pipeline

elab "interface_input%" : term => quoteGraph AtomInputs.asynchInterface
elab "channel_input%" : term => quoteGraph AtomInputs.channel

def flat : _root_.Surface.Graph := interface_input%
def nested : _root_.Surface.Graph := channel_input%

def accepts (g : _root_.Surface.Graph) : Bool :=
  (produce g "three_data").any fun c =>
    c.source.frame.header.invs.isEmpty && c.model.deadlock && c.model.invs.length == 1 &&
    verifyK c.model 32 && (SearchK.search c.model 32).toList.length == 12

#guard accepts flat
#guard accepts nested

def interfaceModel : Checked flat "three_data" :=
  (produce flat "three_data").get (by decide +kernel)

def channelModel : Checked nested "three_data" :=
  (produce nested "three_data").get (by decide +kernel)

/-- Both fields must be checked, even when there are no explicit requests.
The outer record in Channel has just one field and erases to its contents. -/
def bits : Machine.Term :=
  let tail := Machine.Term.right (.name "self")
  let bit := Machine.Term.range (.int 0) (.int 1)
  .conj (.member (.left tail) bit) (.member (.right tail) bit)

structure Verified (c : Checked g "three_data") : Prop where
  produced : produce g "three_data" = some c
  typed : c.model.Typed c.source.plan.state.core
  domain : c.source.frame.header.labels.map (·.text) = ["d1","d2","d3"]
  requests : c.source.frame.header.invs = []
  generated : c.source.plan.generated = some bits
  retained : c.model.invs.length = 1
  policy : c.model.deadlock = true
  safety : Safe c.model ∧ c.source.safe

theorem interface_safe : Verified interfaceModel := by
  exact ⟨produce_complete _, interfaceModel.typed, by decide +kernel, by with_unfolding_all rfl, by with_unfolding_all rfl,
    by decide +kernel, by decide +kernel, interfaceModel.verified (fuel := 32) (by decide +kernel)⟩

theorem channel_safe : Verified channelModel := by
  exact ⟨produce_complete _, channelModel.typed, by decide +kernel, by with_unfolding_all rfl, by with_unfolding_all rfl,
    by decide +kernel, by decide +kernel, channelModel.verified (fuel := 32) (by decide +kernel)⟩

#print axioms interface_safe
#print axioms channel_safe
end F0029.Handshake
