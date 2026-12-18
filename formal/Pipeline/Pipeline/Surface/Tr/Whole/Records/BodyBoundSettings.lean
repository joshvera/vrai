import Pipeline.Surface.Tr.Whole.Records.BodyBoundFormulaOrigin

/-! F0019, #440. Transfer formula provenance through settings, including
property and fairness lists supplied by a model or imported spec. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.BoundOrigin.Flow
open _root_.Surface BodyHistory BodyHistory.Slots
open _root_.Surface.Check (St M)

open BodyExpr.Lexical (Keeps)
open BodyExpr.Registry (Indexed Listed)

namespace Lower

variable {st s t : St} {w : Watch} {j u n : Nat}
  {e : Expr} {α : Type} {work : M α}
local notation "Tracks" => Keeps (Context st w j)

variable {settings : List (String × Expr)}

def Settings (w : Watch) (j : Nat) (xs : List (String × Expr)) : Prop :=
  ∀ x ∈ xs, Region w j x.2

theorem Settings.lookup {name} (src : Settings w j settings)
    (found : settings.lookup name = some e) : Region w j e := by
  obtain ⟨l,r,eq,_⟩ := List.lookup_eq_some_iff.mp found
  exact src (name,e) (by rw [eq]; simp)

theorem Region.listOf {a} (src : Region w j e) (mem : a ∈ Check.listOf e) :
    Region w j a := by
  unfold Check.listOf at mem
  split at mem
  · exact src.child (.seq (by assumption) mem)
  · simpa [List.mem_singleton.mp mem] using src

theorem Settings.fairnessItem (src : Settings w j settings)
    (mem : e ∈ ((settings.lookup "fairness").map Check.listOf).getD []) :
    Region w j e := by
  cases found : settings.lookup "fairness" with
  | none => simp [found] at mem
  | some a => exact (src.lookup found).listOf (by simpa [found] using mem)

theorem Rule.callable a b (src : Region w j a) : Tracks (Check.callable a b) := by
  intro s h _ t run
  refine ⟨?_,BodyExpr.Registry.Safe.callable a b h.index run,h.bodies⟩
  cases w with
  | bound key k =>
    exact (Safe.callable a b (fun _ _ _ eq => (src.atKind eq).2) h.frame run).1
  | reference u sp =>
    exact SignedAt.callable b (fun _ eq => src.atKind eq)
      (fun _ _ _ eq => (src.atKind eq).1) h.frame run

theorem Rule.fair a b c (src : Region w j a) : Tracks (Check.fair a b c) :=
  Lower.fair _ src

theorem Rule.temporal a b c d f (src : Region w j a) :
    Tracks (Check.temporal a b c d f) :=
  Lower.temporal _ _ _ src _ _ _ _

theorem property (src : Region w j e) (ty count) :
    Tracks (BodyRecords.propertyAt e ty count) := by
  unfold BodyRecords.propertyAt
  apply Rule.withBody
  formula_frame

theorem properties (src : Region w j e) (ty info) :
    Tracks (BodyRecords.propertyLoop e ty info) := by
  unfold BodyRecords.propertyLoop
  apply BodyExpr.Registry.members
  intro a mem acc
  apply BodyExpr.Lexical.seq (property (src.listOf mem) ty acc.properties.length)
  rintro ⟨name,formula⟩
  formula_frame

theorem fairnessList (src : Settings w j settings) (ty) :
    Tracks (do
      for e in ((settings.lookup "fairness").map Check.listOf).getD [] do
        Check.withBody (Check.freshBody .formula) (Check.fairnessIn e ty 0)) := by
  apply BodyExpr.Lexical.seq
  · apply BodyExpr.Registry.members
    intro a mem _
    exact BodyExpr.Lexical.seq (Rule.withBody (fairness st w _ (src.fairnessItem mem) ty 0)) fun _ => BodyExpr.Lexical.ret
  exact fun _ => BodyExpr.Lexical.ret

theorem refinementFairness (src : Settings w j settings) (ty) :
    Tracks (do
      let mut n := 0
      for e in ((settings.lookup "fairness").map Check.listOf).getD [] do
        Check.withBody (Check.freshBody .formula) (Check.fairnessIn e ty 0)
        n := n + 1
      pure n) := by
  apply BodyExpr.Lexical.seq
  · apply BodyExpr.Registry.members
    intro a mem _
    exact BodyExpr.Lexical.seq (Rule.withBody (fairness st w _ (src.fairnessItem mem) ty 0)) fun _ => BodyExpr.Lexical.ret
  exact fun _ => BodyExpr.Lexical.ret

theorem Rule.reached a : Tracks (Check.reached a) := by
  unfold Check.reached
  formula_frame

theorem Rule.defOf a : Tracks (Check.defOf a) :=
  Rule.leaf (fun _ _ => Leaf.defOf a) (BodyExpr.Registry.Safe.defOf a)
    (Pass.Safe.defOf _) (fun _ => NamedDispatch.HeaderName.Lookup.Safe.defOf _)

theorem Rule.actionsOf a b c d ty (src : Region w j a) :
    Tracks (Check.actionsOf a b c d ty) := by
  unfold Check.actionsOf
  apply BodyExpr.Lexical.seq (Rule.reached d)
  intro steps
  apply BodyExpr.Lexical.seq
  · apply BodyExpr.Registry.members
    intro x mem acc
    have child := src.listOf mem
    formula_frame
  exact fun _ => BodyExpr.Lexical.ret

theorem Rule.behavior (src : Settings w j settings) (owner name) :
    Tracks (Check.behavior settings owner name) := by
  unfold Check.behavior
  have here {x name} (found : settings.lookup name = some x) := src.lookup found
  formula_frame

theorem predicates (src : Settings w j settings) (ty name states) :
    Tracks (BodyRecords.predicateSettings settings ty name states) := by
  unfold BodyRecords.predicateSettings
  split
  · rename_i v found
    apply BodyExpr.Lexical.seq
    · apply BodyExpr.Registry.members
      intro x mem acc
      have child := (src.lookup found).listOf mem
      formula_frame
    exact fun _ => BodyExpr.Lexical.ret
  · exact BodyExpr.Lexical.ret

end Lower

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.BoundOrigin.Flow
