import Pipeline.Surface.Tr.Whole.Records.BodyRecordingPatterns

/-! F0019, #440. A guard can resolve a constructor through a type
alias. Use the expression traversal on each committed path, including
the successful fallback when a constructor probe is rolled back. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.RecordingFrame
open _root_.Surface
open _root_.Surface.Check (M St)
open Slots (Focus)
open BodyExpr
variable {policy : Policy} {k : Focus} {α : Type} {s : St} {d : Nat}

/-- Append a checker interval to a prefix. Lexical.Keeps supplies
the sequence, loop and handler rules, with the original start state
as the reference point. -/
def Prefix (policy : Policy) (k : Focus) (s t : St) :=
  Active k t ∧ CommittedInterval policy s t

theorem Walks.extend {f : M α} (h : Walks policy k f) :
    Lexical.Keeps (Prefix policy k s) f := by
  intro a pre x b run
  obtain ⟨post,step⟩ := h run pre.1
  exact ⟨post,.seq pre.2 step⟩

theorem Walks.fromEmpty {f : M α} (keep : ∀ s, Lexical.Keeps (Prefix policy k s) f) :
    Walks policy k f := by
  intro b x t run active
  exact keep b ⟨active,.empty⟩ run

open Lean Elab Tactic in
elab "recording_pattern" : tactic => do
  let g ← getMainGoal
  Lexical.preserveProof ``Prefix (fun goal => goal.assumption) g
  replaceMainGoal []

local notation "Preserved" => Lexical.Keeps (Prefix policy k s)

theorem Prefix.defOf id : Preserved (Check.defOf id) := by
  unfold Check.defOf
  recording_pattern

theorem Prefix.showTy t : Preserved (Check.showTy t) := by
  induction t using Check.showTy.induct <;> rw [Check.showTy] <;> recording_pattern

theorem Prefix.showQ t : Preserved (Check.showQ t) := by
  unfold Check.showQ
  recording_pattern

theorem Prefix.bvWant n w sp : Preserved (Check.bvWant n w sp) := by
  unfold Check.bvWant
  recording_pattern

theorem Prefix.variantCtors t : Preserved (Check.variantCtors t) := by
  unfold Check.variantCtors
  recording_pattern

theorem Prefix.structFields t : Preserved (Check.structFields t) :=
  (Walks.structFields t).extend

theorem Prefix.structPattern a b c e f g : Preserved (Check.structPattern a b c e f g) :=
  (Walks.structPattern a b c e f g).extend

theorem Prefix.expectTy t w sp : Preserved (Check.expectTy t w sp) :=
  (Walks.expectTy t w sp).extend

/-- The only recursive call during constructor lookup is a qualified
type alias. The unqualified case first inspects the expected variant. -/
theorem Walks.resolveCtorAt {p w}
    (alias : ∀ key name, Walks policy k (Check.typeNamedAt d key name)) :
    Walks policy k (Check.resolveCtorAt (d+1) p w) := by
  apply Walks.fromEmpty
  intro s
  have named : ∀ key name, Lexical.Keeps (Prefix policy k s) (Check.typeNamedAt d key name) :=
    fun key name => (alias key name).extend
  rw [Check.resolveCtorAt.eq_def]
  dsimp only
  unfold Check.scopedPath
  recording_pattern

set_option maxHeartbeats 1200000 in
/-- Only the initial alternative exports bindings. Later alternatives
run in temporary scopes. An unsuccessful constructor probe contributes
no committed writes before the name is bound. -/
theorem Walks.patternAt (ok : Passive policy) (d : Nat)
    (resolve : ∀ i, i < d → ∀ p w, Walks policy k (Check.resolveCtorAt i p w))
    (p t bound) : Walks policy k (Check.patternAt d p t bound) := by
  induction d generalizing p t bound with
  | zero => rw [Check.patternAt.eq_def]; exact Walks.failure _
  | succ d ih =>
    apply Walks.fromEmpty
    intro s
    have next : ∀ p t o, Lexical.Keeps (Prefix policy k s) (Check.patternAt d p t o) :=
      fun p t o => (ih (fun i lt => resolve i (by omega)) p t o).extend
    have ctor : ∀ path w, Lexical.Keeps (Prefix policy k s) (Check.resolveCtorAt d path w) :=
      fun path w => (resolve d (by omega) path w).extend
    have name : ∀ x t plain, Lexical.Keeps (Prefix policy k s) (Check.bind x t plain) :=
      fun x t plain => (Walks.bindName ok x t plain).extend
    have enter : Lexical.Keeps (Prefix policy k s) Check.enter := (Walks.enter ok).extend
    have leave : Lexical.Keeps (Prefix policy k s) Check.leave := (Walks.leave ok).extend
    rw [Check.patternAt.eq_def]
    dsimp only
    unfold Check.scope
    recording_pattern

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.RecordingFrame
