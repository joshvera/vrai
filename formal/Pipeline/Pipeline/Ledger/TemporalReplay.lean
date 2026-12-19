import Pipeline.Ledger.TemporalRequests
import Pipeline.Ledger.TemporalControls
import Surface.Json
import Lean.CoreM
import Lean.Util.CollectAxioms

/-! Experimental regression against the 14 complete source graphs in
TemporalInventory.md. The oracle comes from the temporal rows of
ci/props_expected.txt. Neither the translator nor the proofs import it. -/

namespace Pipeline.Ledger.Temporal.Controls
open Pipeline.Surface.Tr

private def expected : List (String × Bool) :=
  [("examples/lease_deadline.spock one_change respond_in_one", false),
   ("examples/lease_deadline.spock two_changes respond_in_time", true),
   ("examples/signed_release.spock reviewed_release review_precedes_release", true),
   ("examples/signed_release.spock unsigned_release review_precedes_release", false),
   ("specs/history_idioms.spock clean_native p_once", true),
   ("specs/history_idioms.spock clean_native p_hist", true),
   ("specs/history_idioms.spock clean_native p_since", true),
   ("specs/history_idioms.spock clean_native p_pd", true),
   ("specs/history_idioms.spock revise_ready_native p_hist", false),
   ("specs/history_idioms.spock ship_held_native p_pd", false),
   ("specs/history_idioms.spock skip_native p_since", false),
   ("specs/history_idioms.spock unhold_ship_native p_pd", true),
   ("specs/shipping_history.spock missing_signoff signed_before_shipping", false),
   ("specs/shipping_history.spock signed_orders signed_before_shipping", true)]

/-- Do not count a translator refusal, an evaluator error or an incomplete
proposal as a successful negative control. Require a bad product node. -/
private def breaks (t : TFull) (r : Request (Atom t.model.S)) (c : Cover TypedTLA.Val) : Bool :=
  let m := t.model.M
  let g := system m
  let value := test m Tm.e
  !g.starts.isEmpty && !(m.evA (fun _ => none) m.init).2 &&
    (g.starts.all fun s => decide ((s, r.seed value s) ∈ c)) &&
    (c.all fun x => readable m Tm.e r x.1 &&
      (x.1 :: g.next x.1).all fun u => decide ((u, r.update value x u) ∈ c)) &&
    c.any fun x => !(r.localOK value g x)

def replay (graphs : Array String) : IO Unit := do
  let mut pending := expected
  let mut models := 0
  let mut refused := 0
  let mut oldErrors := 0
  for line in graphs do
    let g ← IO.ofExcept (Lean.Json.parse line >>= _root_.Surface.decodeGraph)
    for name in g.models do
      let b ← IO.ofExcept (Temporal.read g name)
      let t := b.translation
      unless t.ignored.contains "properties" do continue
      models := models + 1
      oldErrors := oldErrors + t.propErrs.length
      let mut allGood := true
      for (ref, row) in b.rows do
        let key := s!"{g.entry} {name} {pathLast ref}"
        match row with
        | .error _ =>
          refused := refused + 1
          allGood := false
        | .ok r =>
          let c := propose t.model.M Tm.e r 16
          let result := check t.model.M Tm.e r c
          unless pending.contains (key, result) do
            throw (IO.userError s!"unexpected temporal result {key} {result}")
          unless result || breaks t r c do
            throw (IO.userError s!"no failing node in a complete product for {key}")
          IO.println s!"{key} checked={result} nodes={c.length}"
          pending := pending.erase (key, result)
          allGood := allGood && result
      unless b.accepts 16 == allGood do
        throw (IO.userError s!"wrong batch result for {g.entry} {name}")
  unless pending.isEmpty && models == 33 && refused == 28 && oldErrors == 41 do
    throw (IO.userError s!"models={models} outside={refused} prior errors={oldErrors} missing={pending}")

#eval show Lean.CoreM Unit from do
  let audited := [``History.exact_bit, ``preservation, ``Request.sound, ``check_sound,
    ``projection, ``exact_requests, ``shape_exact, ``resolve_exact, ``read_sound,
    ``merged_histories, ``historical, ``interrupted, ``previous, ``response, ``undefined]
  unless audited.eraseDups.length == 15 do throwError "expected 15 distinct temporal declarations"
  for n in audited do
    let axs ← Lean.collectAxioms n
    for a in axs do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains a do
        throwError "{n} depends on {a}"
    IO.println s!"{n}: {axs.toList}"

end Pipeline.Ledger.Temporal.Controls
