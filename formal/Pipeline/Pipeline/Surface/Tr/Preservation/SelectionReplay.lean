import Pipeline.Surface.Tr.Preservation.SelectorControl
import Pipeline.Surface.Tr.Preservation.LexicalEvents
import Pipeline.Surface.Tr.Preservation.ScalarVerdict

/-! # Experimental #249, replay and lexical choice under a different selection -/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases.SelectorControl
open ScalarDemo ChoiceList LexicalGuard
open Pipeline.Witness (replayNamedInvC)

/-- Swap only the selector in the IR. Equal step bodies do not suffice. -/
theorem crossed_export {q src t} : ¬ Family (Export.fixture q) q src t other := by
  intro h
  have names : "demo" = "live" := h.link.model.1
  exact (by decide : "demo" ≠ "live") names

/-- The source selection and the struct IR carry the same second token.
This is a constructed fixture, independent of decoding bytes. -/
theorem replay :
    ∃ src t, Family (Export.fixtureFor "live" 2) 2 src t other ∧
      replayNamedInvC t.model.M [.int 2,.int 0] 0 = true ∧ ¬ Pipeline.SafeC t.model.M := by
  have ok : (bounded (requestFor other 2) other.key).isSome := by decide +kernel
  obtain ⟨src, hit⟩ := Option.isSome_iff_exists.mp ok
  obtain ⟨t, h⟩ := family (bounded_iff.mp hit)
  exact ⟨src, t, h, h.replay.2.2, fun safe => (by decide : ¬ (2 : Int) < 2) (h.safe.mp safe)⟩

/-- Lexical shadowing and the two equal successful arm results are
checked against a target accepted on the alternate file itself. -/
theorem shadow :
    ∃ src t, Agreement src (actionArms (-1) 2) writes t other ∧
      t.model.M.evA (targetEnv 0) t.model.M.next = ([.int 1, .int 1, .int 2], false) := by
  have raw : (bounded (modelFor other (actionArms (-1) 2)) other.key).map
      (fun src => successors src (row "n" 0)) = some ([1,1,2].map (row "n"), false) := by
    decide +kernel
  obtain ⟨src, hit, out⟩ := Option.map_eq_some_iff.mp raw
  obtain ⟨t, a⟩ := action_accepted (bounded_iff.mp hit)
  exact ⟨src, t, a, a.accepted.outcome (ns := [1,1,2]) out⟩

/-- At input one the shifted receiver and literal both yield one. -/
theorem duplicate :
    ∃ src t, Corresponds (name := other.key) (ReceiverSafety.requestFor other 0 1)
        src ReceiverSafety.writes t ∧ Pipeline.SafeC t.model.M ∧
      t.model.M.evA (targetEnv 1) t.model.M.next = ([.int 1, .int 1], false) := by
  have ok : (bounded (ReceiverSafety.requestFor other 0 1) other.key).isSome := by decide +kernel
  obtain ⟨src, hit⟩ := Option.isSome_iff_exists.mp ok
  obtain ⟨t, c, _, _, out, safe⟩ := ReceiverSafety.safety (bounded_iff.mp hit)
  exact ⟨src, t, c, safe.mpr (by decide), out 1⟩

end Pipeline.Surface.Tr.Fragment.Preservation.Cases.SelectorControl
