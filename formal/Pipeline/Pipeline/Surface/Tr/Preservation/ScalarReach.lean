import Pipeline.Surface.Tr.Preservation.ScalarRange

/-! # Experimental #249, exactly the reachable scalar states

Use the same reflexive-step reachability relation as the typed model
for the source. Only complete source expansions can witness a step.
SpockIR.Ctx.Reach uses raw evaluator results, so show admission separately.
-/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases.ScalarDemo
open Export (state context)
open TypedTLA (Reachable)
open SpockIR (i64max)

def admitted (src : Source) (raw : Raw) (s : Record) : Prop :=
  (∃ rows, expansion raw = some rows ∧ s ∈ rows) ∧
    predicate src.layout src.constraint s = some true

def sourceReach (src : Source) :=
  Reachable (admitted src (initial src)) (fun r => admitted src (successors src r))

def typedReach (m : Pipeline.Model) := Reachable m.InitC m.NextC

private theorem pair {α : Type} {I : α → Prop} {N : α → α → Prop} {a b : α}
    (start : ∀ s, I s ↔ s = a) (step : ∀ s, N a s ↔ s = b)
    (endAt : ∀ s, N b s → s = b) (s : α) :
    Reachable I N s ↔ s = a ∨ s = b := by
  constructor
  · intro r
    induction r with
    | init h => exact .inl ((start _).mp h)
    | step _ next ih =>
      rcases next with h | rfl
      · right
        rcases ih with rfl | rfl
        · exact (step _).mp h
        · exact endAt _ h
      · exact ih
  · have first : Reachable I N a := .init ((start _).mpr rfl)
    rintro (rfl | rfl)
    · exact first
    · exact .step first (.inl ((step _).mpr rfl))

namespace Family
variable {q : Int} {src : Source} {t : TFull} {p : SpockIR.Program} {req : InputFile} (h : Family p q src t req)
include h

/-- Actual edges, without the stuttering permitted by Reachable. All
three predicates admit exactly q when both increments fit, else none. -/
theorem steps {n : Int} (origin : n = 0 ∨ n = q) :
    (∀ r, admitted src (successors src (row "n" n)) r ↔ n ≤ i64max-2 ∧ r = row "n" q) ∧
    (∀ s, t.model.M.NextC (.int n) s ↔ n ≤ i64max-2 ∧ s = .int q) ∧
    (∀ s, (∃ xs, (context p).successors (state n) = .ok xs ∧ s ∈ xs) ∧
      (context p).inModel (state n) s = .ok true ↔ n ≤ i64max-2 ∧ s = state q) := by
  by_cases ok : n ≤ i64max-2
  · have edge : Export.AtState p q src t n (decide (n < 2)) := by
      rcases origin with rfl | rfl
      · exact h.first
      · exact h.last ok
    obtain ⟨⟨_,_,_,_,raw,next,keep,_⟩,_,ir,inside⟩ := edge
    unfold targetEnv at next
    simp only [ok,true_and,admitted,raw,Pipeline.Model.NextC,Pipeline.Model.Next,next,ir,
      Option.some.injEq,Except.ok.injEq,exists_eq_left',List.mem_singleton]
    refine ⟨fun r => ⟨And.left,?_⟩,fun s => ⟨And.left,?_⟩,fun s => ⟨And.left,?_⟩⟩
    · rintro rfl
      exact ⟨rfl,(h.link.scalar.all q).1⟩
    · rintro rfl
      exact ⟨rfl,keep⟩
    · rintro rfl
      exact ⟨rfl,inside⟩
  · have eq : n = q := origin.resolve_left (by rintro rfl; exact ok (by decide))
    subst n
    obtain ⟨_,raw,next,_,ir⟩ := h.failed ok
    unfold targetEnv at next
    simp [ok,admitted,raw,Pipeline.Model.NextC,Pipeline.Model.Next,next,ir]

theorem source (s : Record) : sourceReach src s ↔ s = row "n" 0 ∨ s = row "n" q := by
  apply pair (I := admitted src (initial src)) (N := fun r => admitted src (successors src r))
  · intro r
    have start : expansion (initial src) = some [row "n" 0] := by rw [h.link.scalar.start]; rfl
    simp only [admitted,start,Option.some.injEq,exists_eq_left',List.mem_singleton]
    exact ⟨And.left,by rintro rfl; exact ⟨rfl,(h.link.scalar.all 0).1⟩⟩
  · intro r
    rw [(h.steps (.inl rfl)).1 r,and_iff_right (by decide)]
  · exact fun r edge => (((h.steps (.inr rfl)).1 r).mp edge).2

theorem typed (s : TypedTLA.Val) :
    typedReach t.model.M s ↔ s = .int 0 ∨ s = .int q := by
  apply pair (I := t.model.M.InitC) (N := t.model.M.NextC)
  · intro r
    simp only [Pipeline.Model.InitC,Pipeline.Model.Init,h.link.scalar.typedStart,List.mem_singleton]
    exact ⟨And.left,by rintro rfl; exact ⟨rfl,(h.link.scalar.all 0).2.1⟩⟩
  · intro r
    rw [(h.steps (.inl rfl)).2.1 r,and_iff_right (by decide)]
  · exact fun r edge => (((h.steps (.inr rfl)).2.1 r).mp edge).2

theorem exported (s : SpockIR.Val) :
    (context p).Reach s ↔ s = state 0 ∨ s = state q := by
  have first := h.first.2.2.1
  constructor
  · intro r
    induction r with
    | init init mem =>
      rw [h.link.start] at init
      cases init
      exact .inl (List.mem_singleton.mp mem)
    | step _ next mem ih =>
      right
      rcases ih with rfl | rfl
      · rw [first] at next
        cases next
        exact List.mem_singleton.mp mem
      · by_cases ok : q ≤ i64max - 2
        · rw [h.complete.2.2.mpr ok] at next
          cases next
          exact List.mem_singleton.mp mem
        · rw [(h.failed ok).2.2.2.2] at next
          contradiction
  · have start : (context p).Reach (state 0) := .init h.link.start (.head _)
    rintro (rfl | rfl)
    · exact start
    · exact .step start first (.head _)

end Family
end Pipeline.Surface.Tr.Fragment.Preservation.Cases.ScalarDemo
