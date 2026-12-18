import Pipeline.Surface.Tr.Whole.Records.BodyRecordDispatch

/-! F0019, #440. Compare builtin value methods with the scanner's
intrinsic test at the exact receiver type and argument count. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
open _root_.Surface TypedTLA
open _root_.Surface.Check (St M V)
open BodyHistory (bindRun)
open BodyLimits.Failure (inherited)

variable {ty : Check.Ty} {name : String} {n d : Nat} {args : List Arg} {s : Span}

/-- Each success of a builtin must cause the action scan to veto a
resolution inherited at the member span. -/
def Recognized (ty : Check.Ty) (name : String) (n : Nat) : Prop :=
  ∀ {c : Cx} {x : SExpr} {f : Ident} {args : List Arg} {s : Span},
    BodyLimits.typed c x.sp = some ty → f.text = name → args.length = n →
    inherited c (.mk (.method x f args) s) = true

theorem builtinArity {b z vs ps}
    (run : (Check.callArgsAt d args ps name s).run b = .ok (vs,z)) :
    args.length = ps.length := by
  cases d with
  | zero => rw [Check.callArgsAt] at run; contradiction
  | succ d =>
    rw [Check.callArgsAt.eq_def] at run
    dsimp only at run
    obtain ⟨_,_,_,rest⟩ := bindRun run
    split at rest
    · contradiction
    rename_i eq
    simpa using eq

theorem Recognized.modifier {b w} (ok : (Check.bvModifier name).isSome = true) :
    Recognized (.bv b w) name 1 := by
  intro c x f args s typed method arity
  simp only [inherited,_root_.Surface.Expr.k,typed,Option.any_some,method,arity]
  conv => lhs; whnf
  split <;> first
    | contradiction
    | assumption
    | exact False.elim ((by assumption : ∀ b' w', Check.Ty.bv b w = Check.Ty.bv b' w' →
        1 = 1 → False) _ _ rfl rfl)

theorem Recognized.cast
    (numeric : (Check.isBv ty || Check.isInt ty) = true)
    (cast : (name.startsWith "to_" && (Check.bvType? (name.drop 3).toString).isSome) = true) :
    Recognized ty name 0 := by
  intro c x f args s typed method arity
  simp only [inherited,_root_.Surface.Expr.k,typed,Option.any_some,method,arity]
  cases ty <;> simp only [Check.isBv,Check.isInt,Bool.false_or,Bool.true_or] at numeric <;>
    try contradiction
  all_goals
    conv => lhs; whnf
    first | exact cast | (split <;> first | rfl | contradiction | exact cast)

theorem Recognized.toInt {b w} : Recognized (.bv b w) "to_int" 0 := by
  intro c x f args s typed method arity
  simp only [inherited,_root_.Surface.Expr.k,typed,Option.any_some,method,arity]
  rfl

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
