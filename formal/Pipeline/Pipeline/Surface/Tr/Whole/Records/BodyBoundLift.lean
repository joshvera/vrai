import Pipeline.Surface.Tr.Whole.Records.BodyBoundDefinitions

/-! F0019, #440. A model reference can register a specialization
while resolving its type arguments. Its path is a separate resolution
occurrence. In lifted closures, trace parameter types and the body. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.BoundOrigin.Flow
open _root_.Surface BodyHistory BodyHistory.Slots
open _root_.Surface.Check (St M)


variable {ρ : SlotRole} {key : String} {n : FocusFor ρ}

theorem Leaf.captures a : BodyExpr.Lexical.Keeps (Frame key n) (Check.captures a) := by
  unfold Check.captures
  bound_leaf

theorem Safe.liftFn a b c d e (_a : Good n a) (_b : Good n b) :
    Safe key n (Check.liftFn a b c d e) := by
  unfold Check.liftFn
  bound_flow

theorem Safe.liftAction a b c (_a : Good n a) (_b : Good n b) :
    Safe key n (Check.liftAction a b c) := by
  unfold Check.liftAction
  bound_flow

/-- A formula body is not an input to generic instantiation.
Its actual use in temporal checking is handled at that later visit. -/
private theorem callableResult {k : FocusAt true} (c : Check.Callable) : Good k c := by
  cases c <;> first | trivial | simp [Good,Support.good,FormulaSupport,role]

theorem Safe.callable {k : FocusAt true} (e : Expr) what
    (args : ∀ p ts m, e.k = .genericPath p ts (some m) → Good k ts) :
    Safe key k (Check.callable e what) := by
  refine simple ?_ (fun x => ⟨trivial,callableResult _⟩)
  have mono (id) : BodyExpr.Lexical.Keeps (Frame key k) (Check.ensureMono id) :=
    fun _ h _ _ run => (Safe.ensureMono id h run).1
  unfold Check.callable
  cases eq : e.k
  case genericPath =>
    rename_i p ts opt
    cases opt with
    | none => dsimp only; bound_leaf
    | some m =>
      have good := args p ts m eq
      have inst (base sp) : BodyExpr.Lexical.Keeps (Frame key k) (Check.instGeneric base ts sp) :=
        fun _ h _ _ run => (Safe.instGeneric base ts sp good h run).1
      dsimp only
      bound_leaf
  all_goals dsimp only; bound_leaf

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.BoundOrigin.Flow
