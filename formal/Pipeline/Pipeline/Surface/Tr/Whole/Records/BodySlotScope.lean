import Pipeline.Surface.Tr.Whole.Records.CheckerAliases
import Pipeline.Surface.Tr.Whole.Records.BodySlotQueries

namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.Slots
open _root_.Surface
open BodyLimits.Occurrence

open _root_.Surface.Check (St M)
variable {ρ : SlotRole}
variable {k : FocusFor ρ} {s t : St} {α : Type} [Support α]

theorem State.atUnit (h : State k s) (u : Nat) :
    State ({k with mode.cur := u} : FocusFor ρ) {s with cur := u} :=
  h.restore (by
    change {Mode.ofState s with cur := u} = _
    rw [h.mode]) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl h.outside

theorem Safe.inUnit {u} {f : M α} (out : ∀ a : α, Good ({k with mode.cur := u} : FocusFor ρ) a → Good k a)
    (body : Safe ({k with mode.cur := u} : FocusFor ρ) f) : Safe k (Check.inUnit u f) := by
  intro b hs x z run
  obtain ⟨v,c,rfl⟩ := Pass.inUnitEffect run
  obtain ⟨h,value⟩ := body (hs.atUnit u) c
  exact ⟨h.restore (by
    change {Mode.ofState v with cur := b.cur} = _
    rw [h.mode,hs.cur]) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hs.outside,out x value⟩

theorem Safe.inDeclaration {u x} {f : M α}
    (out : ∀ a : α, Good k a) (body : Safe (k.home u) f) :
    Safe k (Check.inDeclaration u x f) := by
  intro b hs v t run
  simp only [Check.inDeclaration,StateT.run_bind,StateT.run_get,StateT.run_modify,
    pure_bind,StateT.run_pure] at run
  obtain ⟨⟨_,z⟩,good,last⟩ := bindResult run
  cases last
  obtain ⟨y,inside,rfl⟩ := Pass.inUnitEffect (Pass.uncatch good (fun _ => ⟨_,rfl⟩))
  have enter : State (k.home u) {b with cur := u, within := none, inMono := false, synthetic := false} :=
    hs.restore rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (.plain rfl)
  have active := Safe.withSubst (x := x) (Safe.withSelfTy (x := none)
    (Safe.withBody (x := Check.freshBody .fn) body))
  have h := (active enter inside).1
  exact ⟨h.restore hs.mode rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl hs.outside,out _⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.Slots
