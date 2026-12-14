import Pipeline.Lowering.Verdict
import Accept

/-! Hosted integration with F0020's existing IR verdict. -/

namespace Certificate273
open SpockIR
open Pipeline.Lowering (IRHolds IRSafe)

theorem Good.holds {x : Val} (h : Good ctx x) : IRHolds ctx x := by
  constructor
  · obtain ⟨⟨v, i, r⟩, hf⟩ := Option.isSome_iff_exists.mp h.1
    obtain ⟨hx, hi⟩ := fields_shape hf
    change i < 3 at hi
    subst x
    have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases this with rfl | rfl | rfl <;> repeat constructor
  · intro f hf
    have : f = 0 := List.mem_singleton.mp hf
    exact this.symm ▸ h.2

theorem Covered.valid {states x r} (h : Covered ctx states x r) :
    (∃ b, r = .ok b) ∧ (r = .ok false → IRHolds ctx x) := by
  rcases h with ⟨rfl, _⟩ | ⟨rfl, hg⟩
  · exact ⟨⟨true, rfl⟩, by simp⟩
  · exact ⟨⟨false, rfl⟩, fun _ => hg.holds⟩

theorem irSafe : IRSafe ctx := by
  constructor
  · intro f hf
    exact nomatch (show f ∈ ([] : List FnId) from hf)
  · obtain ⟨xs, he, hne, hall⟩ := certificate.start
    exact ⟨xs, he, hne, fun x hx => (hall x hx).valid⟩
  · intro x hr
    have reach : TypedTLA.Reachable (Init ctx) (Next ctx) x := by
      induction hr with
      | init he hm hin => exact .init ⟨_, he, hm, hin⟩
      | step _ he hm hin ih => exact .step ih (.inl ⟨_, he, hm, hin⟩)
    obtain ⟨_, hg, ys, he, hd, hall⟩ := certificate.expand x (certificate.covers reach)
    refine ⟨ys, he, hg.holds, fun d e => False.elim (hd d e), fun y hy => ?_⟩
    obtain ⟨hb, hout⟩ := (hall y hy).valid
    refine ⟨hb, hout, fun _ f hf => ?_⟩
    exact nomatch (show f ∈ ([] : List FnId) from hf)

#print axioms irSafe
end Certificate273
