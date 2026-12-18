import Pipeline.Surface.Tr.Whole.Records.BodyExprCases
import Pipeline.Surface.Tr.Whole.Records.BodyRecordingGuards

/-! F0019, #440. An action probe can check a receiver without finding
a callable. On a hit, only the positional arguments are value checks.
The name resolution is a separate, passive update. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.RecordingFrame
open _root_.Surface
open Slots (Focus Good)
variable {policy : Policy} {k : Focus} {d : Nat} {s : Check.St}

theorem Walks.callArgsAt {args : List Arg} (src : Good k args)
    (expr : ∀ e w, Good k e → Walks policy k (Check.exprAt d e w))
    (params name sp) : Walks policy k (Check.callArgsAt (d+1) args params name sp) := by
  rw [Check.callArgsAt.eq_def]
  apply Walks.bind
  · apply Walks.query
    intro b
    unfold Check.positional
    lexical_effect
  intro _
  split
  · exact Walks.failure _
  apply Walks.fromEmpty
  intro start
  apply BodyExpr.Lexical.listMap
  rintro ⟨⟨label,e⟩,t⟩ mem
  exact (expr e (some t) (src _ (List.of_mem_zip mem).1).takeArg_mk).extend

local notation "Preserved" => BodyExpr.Lexical.Keeps (Prefix policy k s)

theorem Prefix.defKey?At (d t) : Preserved (Check.defKey?At d t) := by
  cases d <;> rw [Check.defKey?At.eq_def] <;> recording_pattern

theorem Prefix.methodKey (dn name v) : Preserved (Check.methodKey dn name v) := by
  unfold Check.methodKey
  recording_pattern

theorem Prefix.qualify p : Preserved (Check.qualify p) := by
  unfold Check.qualify Check.scopedPath
  recording_pattern

/-- The checker checks the receiver before it can decide whether this
is an action. A generic call instead instantiates its path arguments.
In particular, no expression stamp for the callee is required. -/
theorem Walks.actionCallAt {e : SExpr} (ok : Passive policy) (src : Good k e.k)
    (recv : ∀ a, Good k a → Walks policy k (Check.exprAt d a none))
    (args : ∀ as, Good k as → ∀ ps name sp, Walks policy k (Check.callArgsAt d as ps name sp))
    (inst : ∀ base ts pos, Good k ts → Walks policy k (Check.instGenericAt d base ts pos))
    (ensure : ∀ id, Walks policy k (Check.ensureMonoAt d id)) :
    Walks policy k (Check.actionCallAt (d+1) e) := by
  apply Walks.fromEmpty
  intro s
  have mono : ∀ id, BodyExpr.Lexical.Keeps (Prefix policy k s) (Check.ensureMonoAt d id) :=
    fun id => (ensure id).extend
  have note : ∀ pos res, BodyExpr.Lexical.Keeps (Prefix policy k s) (Check.noteRes pos res) :=
    fun pos res => (BodyExpr.Ordinary.nameRecord ok pos res).extend
  rw [Check.actionCallAt.eq_def]
  dsimp only
  split
  · rename_i a m as shape
    rw [shape] at src
    obtain ⟨good,_,inputs⟩ := src.takeExprKind_method
    have receiver := (recv a good).extend (s := s)
    have check := fun ps name sp => (args as inputs ps name sp).extend (s := s)
    recording_pattern
  · rename_i p pos as shape
    rw [shape] at src
    have check := fun ps name sp =>
      (args as src.takeExprKind_call.2 ps name sp).extend (s := s)
    recording_pattern
  · rename_i p ts member pos as shape
    rw [shape] at src
    obtain ⟨callee,inputs⟩ := src.takeExprKind_call
    have generic := fun base =>
      (inst base ts pos callee.ofMk.takeExprKind_genericPath.2).extend (s := s)
    have check := fun ps name sp => (args as inputs ps name sp).extend (s := s)
    recording_pattern
  · exact BodyExpr.Lexical.ret

/-- A shallow impl match can succeed by binding a parameter. Both
the recursive match and the fallback type check are out of depth. -/
private theorem shallowMatch (ok : Passive policy) (lt : d < 2) (u names p t sub) :
    Preserved (Check.matchPatAt d u names p t sub) := by
  match d with
  | 0 => rw [Check.matchPatAt.eq_def]; exact BodyExpr.Lexical.failure
  | 1 =>
    have recurse : ∀ a b c, Preserved (Check.matchPatAt 0 u names a b c) := by
      intros; rw [Check.matchPatAt.eq_def]; exact BodyExpr.Lexical.failure
    have fallback : Preserved (Check.inDeclaration u sub (Check.tyAt 0 p)) := by
      apply Walks.extend
      apply Walks.inDeclaration ok
      rw [Check.tyAt.eq_def]
      exact Walks.failure _
    have home : ∀ x, Preserved (Check.inUnit u (Check.q x)) := by
      intro x
      apply Walks.extend
      apply Walks.inUnit ok
      apply Walks.query
      intro _
      unfold Check.q Check.unit
      lexical_effect
    rw [Check.matchPatAt.eq_def]
    dsimp only
    recording_pattern

/-- At depth one a stamp can still succeed for an empty impl. Any
attempt to declare a header runs at depth zero. -/
private theorem shallowStamp (ok : Passive policy) (lt : d < 2) (u imp owner sub) :
    Preserved (Check.stampImplAt d u imp owner sub) := by
  match d with
  | 0 => rw [Check.stampImplAt.eq_def]; exact BodyExpr.Lexical.failure
  | 1 =>
    rw [Check.stampImplAt.eq_def]
    apply BodyExpr.Lexical.seq (Prefix.showTy _)
    intro _
    apply Walks.extend
    apply Walks.inDeclaration ok
    apply Walks.withSelfTy ok
    apply Walks.bind
    · apply Walks.loop
      intro f _ _
      apply Walks.read
      intro _ _
      split
      · intro _ _ _ run; contradiction
      intro _ _ _ run
      obtain ⟨_,_,bad,_⟩ := bindRun run
      rw [Check.declareMonoAt.eq_def] at bad
      contradiction
    intro _; exact Walks.pure _

private theorem shallowEnsure (ok : Passive policy) (lt : d < 2) (id) :
    Walks policy k (Check.ensureMonoAt (d+1) id) := by
  rw [Check.ensureMonoAt.eq_def]
  apply Walks.read
  intro _ _
  split
  · exact Walks.pure _
  apply Walks.bind
  · exact Walks.edit ok (fun _ => ⟨rfl,rfl,rfl⟩)
      (fun _ h => ⟨h.sources.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,h.mode⟩)
  intro _
  apply Walks.fromEmpty
  intro b
  have matcher := shallowMatch (s := b) (k := k) ok lt
  have stamp := shallowStamp (s := b) (k := k) ok lt
  recording_pattern

/-- A probe can register instance methods at any remaining depth.
Their signatures and impl-head patterns run in the declaration unit. -/
theorem Walks.ensureMonoAt (ok : Passive policy)
    (ty : ∀ i, i < d → ∀ u a, Good (k.home u) a → Walks policy (k.home u) (Check.tyAt i a))
    (id) : Walks policy k (Check.ensureMonoAt d id) := by
  match d with
  | 0 => rw [Check.ensureMonoAt.eq_def]; exact Walks.failure _
  | 1 => exact shallowEnsure ok (by decide) id
  | 2 => exact shallowEnsure ok (by decide) id
  | n+3 =>
    apply BodyExpr.Ordinary.ensureMethods ok _ (ty n (by omega))
    suffices ∀ i, i < n+3 → ∀ u names p t sub, Good (k.home u) p →
        Walks policy k (Check.matchPatAt i u names p t sub) from this _ (by omega)
    intro i
    induction i with
    | zero => intros; rw [Check.matchPatAt.eq_def]; exact Walks.failure _
    | succ i ih =>
      intro lt u names p t sub good
      exact BodyExpr.Ordinary.matchMethodType ok good (ty i (by omega) u)
        (ih (by omega) u names)

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.RecordingFrame
