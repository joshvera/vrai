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

open BodyHistory.Pass
open _root_.Surface.Check (Res)
variable {st b z : St} {key : String} {f : Ident} {v : V} {x : SExpr}

namespace Builtin

/-- A successful ordinary tail either has the exact builtin arity or
finishes with a resolution write distinct from the action. -/
def Outcome (key : String) (ty : Check.Ty) (f : Ident)
    (args : List Arg) (b z : St) : Prop :=
  Recognized ty f.text args.length ∨
    ∃ a r, Progress true b a ∧ r ≠ Res.fn key ∧ (Check.noteRes f.span r).run a = .ok ((),z)

def Checks (st : St) (key : String) (ty : Check.Ty) (f : Ident)
    (args : List Arg) (g : M V) : Prop :=
  ∀ {b v z}, b.staticOnly = false → g.run b = .ok (v,z) → During z st →
    (∃ σ, Front.lay st Front.layDepth ty = some σ) → Outcome key ty f args b z

end Builtin

open Builtin

theorem Builtin.Checks.builtin {ps : List Check.Ty}
    (ok : Recognized ty f.text ps.length) :
    Checks st key ty f args (Check.callArgsAt d args ps f.text s >>= fun _ => pure v) := by
  intro b v z _ run _ _
  obtain ⟨_,_,checked,_⟩ := bindRun run
  exact .inl (by rwa [builtinArity checked])

theorem Builtin.Checks.read {k : St → M V}
    (rest : ∀ a : St, a.staticOnly = false → Checks st key ty f args (k a)) :
    Checks st key ty f args (get >>= k) := by
  intro b v z off run
  obtain ⟨_,_,read,more⟩ := bindRun run
  cases read
  exact rest _ off off more

theorem Builtin.Checks.halt {msg} {k : Unit → M V} :
    Checks st key ty f args (Check.err s msg >>= k) := by
  intro b v z _ run
  obtain ⟨_,_,bad,_⟩ := bindRun run
  contradiction

theorem Builtin.Checks.choose {q : Prop} [Decidable q] {yes no : M V}
    (left : q → Checks st key ty f args yes)
    (right : ¬q → Checks st key ty f args no) :
    Checks st key ty f args (if q then yes else no) := by split <;> apply_assumption <;> assumption

theorem Builtin.Checks.before {α} {p : M α} {next : α → M V}
    (safe : BodyHistory.Pass.Safe p) (more : ∀ a, Checks st key ty f args (next a)) :
    Checks st key ty f args (p >>= next) := by
  intro b v z off run later layout
  obtain ⟨a,_,early,rest⟩ := bindRun run
  have pre := safe.progress (b := true) early
  rcases more a (pre.toEffect.staticOnly.trans off) rest later layout with ok | ⟨_,_,post,note⟩
  · exact .inl ok
  exact .inr ⟨_,_,pre.trans post,note⟩

theorem Builtin.Checks.viaSelf {r : V} {k : String} {ps t} {next : Option V → M V}
    (unique : st.callableOrder.Nodup)
    (action : st.callables.get? key = some (.action ps t))
    (missing : ∀ {b z v}, (next none).run b ≠ .ok (v,z))
    (found : ∀ x, next (some x) = pure x) :
    Checks st key ty f args (Check.selfCallAt d r f k args s >>= next) := by
  intro b v z _ run later _
  exact .inr (ValueDispatch.viaSelf unique action missing found run later)

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
