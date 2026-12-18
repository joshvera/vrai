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

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.RecordingFrame
