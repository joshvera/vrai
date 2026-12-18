import Pipeline.Surface.Tr.Whole.Records.BodyBoundFairness

/-! F0019, #440. Temporal dispatch keeps the same endpoint frame when a
registered call switches to a fairness formula or to another temporal
body. The probability operator visits the goal inside eventually. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.BoundOrigin.Flow
open _root_.Surface BodyHistory BodyHistory.Slots
open _root_.Surface.Check (St M)

open BodyExpr.Lexical (Keeps)
open BodyExpr.Registry (Indexed Listed)

namespace Lower

variable {st s t : St} {k : FocusAt true} {key : String} {j u n : Nat}
  {e : Expr} {α : Type} {work : M α}
local notation "Tracks" => Keeps (Context st key k j)

def TemporalStep (st : St) (key : String) (k : FocusAt true) (n : Nat) : Prop :=
  ∀ {j e}, Interior (k.home j) e → ∀ ty d around changes,
    Keeps (Context st key k j) (Check.temporalAt n e ty d around changes)

theorem temporalProbability {args : List Arg} (ih : TemporalStep st key k n)
    (src : ∀ a ∈ args, Interior (k.home j) a.value) (ty d pos) :
    Tracks (do
      let [.mk _ a] := args | Check.err pos "a probability property takes one `eventually(P)` argument"
      let goal ← match a.k with
        | .call (.mk (.path ep) _) eargs =>
          if ep.segments.length == 1 && Check.pathText ep == "eventually" then
            match eargs with
            | [.mk none v] => pure v
            | _ => Check.err a.sp "eventually(P) takes one state predicate"
          else Check.err a.sp "a probability property needs `eventually(P)`"
        | _ => Check.err a.sp "a probability property needs `eventually(P)`"
      match ← Check.temporalAt n goal ty d true none with
      | .state true => pure Check.T.prob
      | _ => Check.err goal.sp "probability reachability needs a closed predicate of one state") := by
  split
  case h_2 => exact BodyExpr.Lexical.failure
  have outer := src _ (.head _)
  split
  · rename_i ep loc eargs eq
    split
    · split
      · rename_i v
        have inner : Interior (k.home j) v := outer.child (.arg eq (.head _))
        rw [pure_bind]
        apply BodyExpr.Lexical.seq (ih inner _ _ _ _)
        intro result
        split <;> formula_frame
      · exact BodyExpr.Lexical.failure
    · exact BodyExpr.Lexical.failure
  · exact BodyExpr.Lexical.failure

set_option maxHeartbeats 2000000 in
theorem temporalCall {p pos args loc} (ih : TemporalStep st key k n)
    (src : Interior (k.home j) (.mk (.call (.mk (.path p) pos) args) loc))
    (ty d around changes) :
    Tracks (Check.temporalAt (n+1) (.mk (.call (.mk (.path p) pos) args) loc)
      ty d around changes) := by
  have arg (i : Nat) := ih (src.arg rfl i) ty d true changes
  have self := fair (st := st) (key := key) (ty := ty) (d := d) n src
  have fairness {i e} (input : Interior (k.home i) e) :=
    fair (st := st) (key := key) (ty := ty) (d := d+1) n input
  rw [Check.temporalAt.eq_def]
  split
  case h_2 impossible => exact (impossible n rfl).elim
  rename_i fuel eq
  cases eq
  by_cases depth : d > 32
  · rw [ite_eq_left depth]
    exact BodyExpr.Lexical.failure
  rw [ite_eq_right depth]
  apply BodyExpr.Lexical.seq (Rule.positional args)
  intro _
  apply BodyExpr.Lexical.read
  intro _ _
  apply BodyExpr.Lexical.seq (Rule.qualify p)
  intro _
  apply BodyExpr.Lexical.either
  · apply BodyExpr.Lexical.either
    · exact BodyExpr.Lexical.failure
    exact temporalProbability ih (fun _ mem => src.child (.arg rfl mem)) ty d loc
  unfold TemporalStep at ih
  formula_frame

set_option maxHeartbeats 1800000 in
theorem temporal (st key k n) : TemporalStep st key k n := by
  induction n with
  | zero =>
    intro j e src ty d around changes s h v t run
    rw [Check.temporalAt.eq_def] at run
    contradiction
  | succ n ih =>
    rintro j ⟨kind,loc⟩ src ty d around changes s h v t run
    have shape := run
    rw [Check.temporalAt.eq_def] at shape
    split at shape
    case h_2 impossible => exact (impossible n rfl).elim
    rename_i fuel eq
    cases eq
    split at shape
    · rename_i count _ _ _ eq
      cases eq
      have inner := ih (src.child (.within rfl)) ty d around (some count)
      refine (show Keeps (Context st key k j) _ from ?_) h shape
      formula_frame
    · rename_i callee args eq
      cases eq
      cases callee
      split at shape
      · rename_i p path
        cases path
        exact temporalCall ih src _ _ _ _ h run
      split at shape <;> contradiction
    · rename_i _ eq
      cases eq
      have arg := ih (src.child (.unary rfl)) ty d around changes
      refine (show Keeps (Context st key k j) _ from ?_) h shape
      formula_frame
    · rename_i _ _ _ eq
      cases eq
      have left := ih (src.child (.left rfl)) ty d around changes
      have right := ih (src.child (.right rfl)) ty d around changes
      refine (show Keeps (Context st key k j) _ from ?_) h shape
      formula_frame
    · rename_i _ bs _ _ _ eq
      cases eq
      have args : Good (k.home j) bs := src _ .here
      have inner := ih (src.child (.quant rfl)) ty d around changes
      refine (show Keeps (Context st key k j) _ from ?_) h shape
      formula_frame
    · split at shape <;> contradiction
    · rename_i _ _ eq
      cases eq
      have inner := ih (src.child (.block rfl)) ty d around changes
      refine (show Keeps (Context st key k j) _ from ?_) h shape
      formula_frame
    · rename_i ps body eq
      cases eq
      have good : Good (k.home j) ps ∧ Good (k.home j) body := src _ .here
      obtain ⟨params,operand⟩ := good
      refine (show Keeps (Context st key k j) _ from ?_) h shape
      formula_frame
    · rename_i _ eq
      cases eq
      have fairness {i e} (input : Interior (k.home i) e) :=
        fair (st := st) (key := key) (ty := ty) (d := d+1) n input
      unfold TemporalStep at ih
      refine (show Keeps (Context st key k j) _ from ?_) h shape
      formula_frame
    · split at shape <;> contradiction

end Lower

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.BoundOrigin.Flow
