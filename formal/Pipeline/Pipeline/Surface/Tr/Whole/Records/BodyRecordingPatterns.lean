import Pipeline.Surface.Tr.Whole.Records.BodyRecordingSteps

/-! F0019, #440. Irrefutable patterns use letPatternAt, including
the tuple components installed by a quantifier or an action bind. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.RecordingFrame
open _root_.Surface
open _root_.Surface.Check (M St)
open Slots (Focus)
variable {policy : Policy} {k : Focus}

/-- A read-only query preserves the entire state, so its interval
does not need a policy for any kind of write. -/
theorem Walks.query {α : Type} {f : M α}
    (same : ∀ b : St, BodyExpr.Lexical.Keeps (fun s => s = b) f) :
    Walks policy k f := by
  intro s x t run
  cases same s rfl run
  exact .refl _

theorem Walks.structFields (t) : Walks policy k (Check.structFields t) := by
  apply Walks.query
  intro b
  unfold Check.structFields Check.defOf
  lexical_effect

theorem Walks.structPattern (id fs path fields rest sp) :
    Walks policy k (Check.structPattern id fs path fields rest sp) := by
  apply Walks.query
  intro b
  unfold Check.structPattern Check.defOf Check.qualify Check.scopedPath
  lexical_effect

/-- A let path binds directly, including when its spelling is also
a constructor. The tuple loop uses the actual opacity component.
A successful named let follows the list returned by structPattern. -/
theorem Walks.letPatternAt (ok : Passive policy) (d : Nat) (p t plain) :
    Walks policy k (Check.letPatternAt d p t plain) := by
  induction d generalizing p t plain with
  | zero => rw [Check.letPatternAt.eq_def]; exact Walks.failure _
  | succ d ih =>
    rw [Check.letPatternAt.eq_def]
    dsimp only
    split
    · split
      · exact Walks.bindName ok _ _ _
      · exact Walks.failure _
    · exact Walks.bindName ok _ _ _
    · split
      · split
        · exact Walks.failure _
        · apply Walks.bind (Walks.bindName ok _ _ _)
          intro _
          apply Walks.bind
          · apply Walks.loop
            rintro ⟨x,a⟩ _ _
            split
            · exact Walks.pure _
            · exact (ih x a _).bind fun _ => Walks.pure _
          · intro _; exact Walks.pure _
      · intro _ _ _ run
        obtain ⟨_,_,_,bad⟩ := bindRun run
        contradiction
    · apply Walks.read
      intro _ _
      split
      · split
        · apply Walks.bind (Walks.structFields _)
          intro row
          split
          · apply Walks.bind (Walks.structPattern _ _ _ _ _ _)
            intro fields
            apply Walks.bind
            · apply Walks.loop
              rintro ⟨_,x,a⟩ _ _
              exact (ih x a .none).bind fun _ => Walks.pure _
            · intro _; exact Walks.pure _
          · exact Walks.failure _
        · exact Walks.failure _
      · exact Walks.failure _
    · exact Walks.failure _

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.RecordingFrame
