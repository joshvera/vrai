import Pipeline.Surface.Tr.Whole.Records.BodyBoundLift

/-! F0019, #440. Direct references in model lowering can name a formula.
Only protect the endpoint slot. Other writes, including those inside the
type arguments of generic references, use the ordinary signature frame. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.BoundOrigin.Flow
open _root_.Surface BodyHistory BodyHistory.Slots
open _root_.Surface.Check (St M)
open BodyExpr.Lexical (Keeps)

namespace Lower
open NamedDispatch.HeaderName

variable {s t : St} {u j : Nat} {sp : Span} {α : Type} {work : M α}

def SignedAt (u : Nat) (sp : Span) (j : Nat) (s : St) : Prop :=
  s.cur = j ∧ Lookup.SignedGetters s ∧
    ∀ name, s.resAt.get? (u,sp.lo,sp.hi) = some (.fn name) → Lookup.Signed s name

namespace SignedAt
local notation "Tracks" => Keeps (SignedAt u sp j)

theorem ordinary (eff : Pass.Safe work) (walk : ∀ r, Keeps (Lookup.Frame r) work) :
    Tracks work := by
  intro s pre _ t run
  have step := walk s (.start pre.2.1) run
  refine ⟨(eff.progress (b := true) run).toEffect.cur.trans pre.1,step.1.2,?_⟩
  intro name hit
  exact (step.1.1 _ name hit).elim id fun old => step.2.1 name (pre.2.2 name old)

theorem noteRes a b (free : ((ordinaryName u sp).home j).named a) :
    Tracks (Check.noteRes a b) := by
  intro s pre _ t run
  simp only [Check.noteRes,StateT.run_bind,StateT.run_get,pure_bind] at run
  split at run
  · cases run; exact pre
  split at run
  · split at run <;> cases run <;> exact pre
  cases run
  refine ⟨pre.1,pre.2.1,?_⟩
  intro key hit
  apply pre.2.2 key
  change (s.resAt.insert _ b).get? _ = _ at hit
  rw [Std.HashMap.get?_eq_getElem?,Std.HashMap.getElem?_insert] at hit
  split at hit
  · rename_i same
    obtain ⟨unit,lo,hi⟩ := (Prod.mk.inj (eq_of_beq same)).imp_right Prod.mk.inj
    exact (free ⟨pre.1.symm.trans unit,rfl⟩ (congr (congrArg Span.mk lo) hi)).elim
  exact hit

theorem qualify a : Tracks (Check.qualify a) :=
  ordinary (Pass.Safe.qualify _) (fun _ => Lookup.Safe.qualify _)

theorem defOf a : Tracks (Check.defOf a) :=
  ordinary (Pass.Safe.defOf _) (fun _ => Lookup.Safe.defOf _)

theorem instGeneric a b c : Tracks (Check.instGeneric a b c) :=
  ordinary (Pass.Safe.instGeneric _ _ _) (fun _ => (Lookup.step checkDepth).instGenericAt _ _ _)

theorem ensureMono a : Tracks (Check.ensureMono a) :=
  ordinary (Pass.Safe.ensureMono _) (fun _ => (Lookup.step checkDepth).ensureMonoAt _)

open Lean Elab Tactic in
elab "signed_reference" : tactic => do
  BodyExpr.Lexical.preserveProof ((``ordinary).getPrefix) (fun g => g.assumption) (← getMainGoal)
  replaceMainGoal []

theorem callable {e : Expr} (what)
    (path : ∀ p, e.k = .path p → ((ordinaryName u sp).home j).named p.span)
    (generic : ∀ p ts m, e.k = .genericPath p ts (some m) →
      ((ordinaryName u sp).home j).named p.span) :
    Tracks (Check.callable e what) := by
  unfold Check.callable
  cases eq : e.k
  case path =>
    have free := path _ eq
    dsimp only
    signed_reference
  case genericPath p ts m =>
    cases m with
    | none => dsimp only; signed_reference
    | some m =>
      have free := generic _ _ _ eq
      dsimp only
      signed_reference
  all_goals dsimp only; signed_reference

end SignedAt
end Lower

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.BoundOrigin.Flow
