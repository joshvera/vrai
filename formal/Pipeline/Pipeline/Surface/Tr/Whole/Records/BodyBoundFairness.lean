import Pipeline.Surface.Tr.Whole.Records.BodyBoundFormula

/-! F0019, #440. A referenced fairness is checked during lowering, even
when its callable definition had no executable block visit. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.BoundOrigin.Flow
open _root_.Surface BodyHistory BodyHistory.Slots
open _root_.Surface.Check (St M)

open BodyExpr.Lexical (Keeps)
open BodyExpr.Registry (Indexed Listed)

namespace Lower

variable {st s t : St} {k : FocusAt true} {key : String} {j u n : Nat}
  {e : Expr} {α : Type} {work : M α}
local notation "Tracks" => Keeps (Context st key k j)

def FairnessStep (st : St) (key : String) (k : FocusAt true) (n : Nat) : Prop :=
  ∀ {j e}, Interior (k.home j) e → ∀ ty d,
    Keeps (Context st key k j) (Check.fairnessInAt n e ty d)

theorem fairnessPath {ty d p loc} (ih : FairnessStep st key k n) :
    Tracks (Check.fairnessInAt (n+1) (.mk (.path p) loc) ty d) := by
  unfold FairnessStep at ih
  intro s h v t run
  rw [Check.fairnessInAt.eq_def] at run
  dsimp only at run
  split at run
  · contradiction
  split at run <;> try contradiction
  rename_i _ eq
  cases eq
  refine (show Tracks _ from ?_) h run
  formula_frame

theorem fairnessSeq {ty d items loc} (ih : FairnessStep st key k n)
    (src : Interior (k.home j) (.mk (.seq items) loc)) :
    Tracks (Check.fairnessInAt (n+1) (.mk (.seq items) loc) ty d) := by
  rw [Check.fairnessInAt.eq_def]
  dsimp only
  split
  · exact BodyExpr.Lexical.failure
  apply BodyExpr.Lexical.seq
  · apply BodyExpr.Registry.members
    intro x mem acc
    exact BodyExpr.Lexical.seq (ih (src.child (.seq rfl mem)) _ _) fun _ => BodyExpr.Lexical.ret
  intro _
  exact BodyExpr.Lexical.ret

theorem fairnessQuant {ty d bs ss tail bsp loc} (ih : FairnessStep st key k n)
    (src : Interior (k.home j) (.mk (.quant .all bs (.mk ss tail bsp)) loc)) :
    Tracks (Check.fairnessInAt (n+1) (.mk (.quant .all bs (.mk ss tail bsp)) loc) ty d) := by
  have args : Good (k.home j) bs := src _ .here
  have body := ih (src.child (.quant rfl)) ty d
  intro s h v t run
  rw [Check.fairnessInAt.eq_def] at run
  dsimp only at run
  split at run
  · contradiction
  split at run <;> try contradiction
  rename_i _ _ _ _ eq
  cases eq
  refine (show Tracks _ from ?_) h run
  formula_frame

set_option maxHeartbeats 1600000 in
theorem fairnessCall {ty d p pos args loc} (ih : FairnessStep st key k n)
    (src : Interior (k.home j) (.mk (.call (.mk (.path p) pos) args) loc)) :
    Tracks (Check.fairnessInAt (n+1) (.mk (.call (.mk (.path p) pos) args) loc) ty d) := by
  intro s h v t run
  rw [Check.fairnessInAt.eq_def] at run
  dsimp only at run
  split at run
  · contradiction
  split at run <;> try contradiction
  rename_i p' pos' args' eq
  cases eq
  split at run
  case h_3 =>
    unfold FairnessStep at ih
    refine (show Tracks _ from ?_) h run
    formula_frame
  all_goals
    obtain ⟨pair,_,loop,rest⟩ := bindRun run
    have collected := BodyRecords.readSettings loop
      (fun pair => (∀ x ∈ pair.1, Interior (k.home j) x) ∧
        ∀ x ∈ pair.2, Interior (k.home j) x) (by simp) (by
          rintro ⟨name,x⟩ mem ⟨a,b⟩ y z ⟨ha,hb⟩ one
          have input : Interior (k.home j) x := src.child (.arg rfl mem)
          dsimp only at one
          repeat' first | split at one | contradiction
          all_goals cases one <;> simp [input] <;> assumption)
    obtain ⟨rfl,ha,hb⟩ := collected
    split at rest
    case h_2 => contradiction
    rename_i a eq
    have action := ha _ eq
    have checked (c ps body) (found : pair.2 = some c) (shape : c.k = .closure ps body) :
        Good (k.home j) ps ∧ Good (k.home j) body := (hb c found).atKind shape
    have viewParams {c ps body} (found : pair.2 = some c) (shape : c.k = .closure ps body) :=
      (checked c ps body found shape).1
    have viewBody {c ps body} (found : pair.2 = some c) (shape : c.k = .closure ps body) :=
      (checked c ps body found shape).2
    split at rest
    · refine (show Tracks _ from ?_) h rest
      formula_frame
    · rename_i ps body shape
      have good : Good (k.home j) ps ∧ Good (k.home j) body := action.atKind shape
      obtain ⟨params,source⟩ := good
      refine (show Tracks _ from ?_) h rest
      formula_frame
    · contradiction

theorem fairness (st key k n) : FairnessStep st key k n := by
  induction n with
  | zero =>
    intro j e src ty d s h v t run
    rw [Check.fairnessInAt.eq_def] at run
    contradiction
  | succ n ih =>
    rintro j ⟨kind,loc⟩ src ty d s h v t run
    have shape := run
    rw [Check.fairnessInAt.eq_def] at shape
    dsimp only at shape
    split at shape
    · contradiction
    split at shape <;> try contradiction
    · rename_i _ eq
      cases eq
      exact fairnessSeq ih src h run
    · rename_i _ _ _ _ eq
      cases eq
      exact fairnessQuant ih src h run
    · rename_i _ eq
      cases eq
      exact fairnessPath ih h run
    · rename_i _ _ _ eq
      cases eq
      exact fairnessCall ih src h run

theorem fair {ty d} (n : Nat) (src : Interior (k.home j) e) :
    Tracks (Check.fairAt n e ty d) := by
  cases n with
  | zero => rw [Check.fairAt.eq_def]; exact BodyExpr.Lexical.failure
  | succ n =>
    rw [Check.fairAt.eq_def]
    exact BodyExpr.Lexical.seq (fairness st key k n src ty d) fun _ => BodyExpr.Lexical.ret

end Lower

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.BoundOrigin.Flow
