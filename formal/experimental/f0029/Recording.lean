import Extension
import Surface.Check.Expr

/-! Exercise the production conversion boundary without changing Surface or
assuming that the model checker or the whole translator succeeded. -/
namespace F0029.Recording
open Surface Surface.Check

def path (x : String) (p : Span) : Expr := .mk (.path ⟨[⟨x, p⟩], p⟩) p

def ordinary (s : St) : St :=
  { s with record := true, inMono := false, synthetic := false }

/-- At two visits to a nonliteral Int, the first needs no narrowing. Only
the second one writes. The final ordinary table cannot tell them apart. -/
theorem sharedKey (s : St) (x : String) (p : Span) :
    ∃ final,
      (expectedV (path x p) { ty := .int } (some .int)).run (ordinary s) =
        .ok ({ ty := .int }, ordinary s) ∧
      (expectedV (path x p) { ty := .int } (some .nat)).run (ordinary s) =
        .ok ({ ty := .nat }, final) ∧
      final.wantAt.get? (s.cur, p.lo, p.hi) = some .nat := by
  refine ⟨{ ordinary s with wantAt := s.wantAt.insert (s.cur, p.lo, p.hi) .nat }, rfl, rfl, ?_⟩
  simp [Std.HashMap.get?_eq_getElem?]

def guarded : Assignment :=
  ⟨"n", .nat, .branch (.call "positive" (.name "x")) (.name "x") (.num 7), .name "n"⟩

def scope : Scope Kind := put empty "x" .int
def input (z : Int) : Scope Value := put empty "x" (.int z)

def run (s : Assignment) (z : Int) : Option TypedTLA.EvalRes := do
  let (_, code) ← s.translate scope
  return TypedTLA.evalM cfg TypedTLA.FnEnv.empty (liftScope encode (input z)) code

example : run guarded (-1) = some (.ok (.int 7)) := by decide
example : run { guarded with rhs := .branch (.flag true) (.name "x") (.num 7) } (-1) =
    some .err := by decide

/-- Misapply the arm's recorded narrowing to the guard's argument too.
The strict call now fails before it can select the fallback. -/
def wrong : TypedTLA.Expr :=
  .letIn "n" (.ite (.letIn "x" (Mark.narrow.emit (.var "x"))
    (.lt (.intLit 0) (.var "x"))) (Mark.narrow.emit (.var "x"))
    (Mark.narrow.emit (.intLit 7))) (.var "n")

theorem misplaced :
    TypedTLA.HasType (liftScope layout scope) wrong .int ∧ ¬ guarded.Agrees wrong := by
  let read : Evidence scope (.name "x") .int := .localVar rfl
  let fallback : Evidence scope (.num 7) .int := .num
  have narrow := (Mark.narrow.correct read).1
  refine ⟨.letIn (.ite (.letIn narrow (.lt .intLit (.var (by simp [TypedTLA.TyEnv.extend]))))
    narrow (Mark.narrow.correct fallback).1) (.var (by simp [TypedTLA.TyEnv.extend])), ?_⟩
  intro h
  have bad : TypedTLA.evalM cfg TypedTLA.FnEnv.empty (liftScope encode (input (-1))) wrong ≠
      result (guarded.observe (input (-1))) := by decide
  exact bad (h (input (-1)))

#print axioms sharedKey
#print axioms misplaced

private def check (e : Expr) (want : Option Ty) (record : Bool) : Except Diag (V × St) :=
  let action : M V := do
    bind "x" .int
    bind "a" .nat
    expr e want
  action.run { model := default, units := #[default], record }

-- Supply the two occurrences with either the same or distinct byte ranges.
private def twoReads (arm : Span) : Expr :=
  let guard := Expr.mk (.binary .lt (.mk (.int 0) ⟨3,4⟩) (path "x" ⟨7,8⟩)) ⟨3,8⟩
  .mk (.if_ guard (.mk [] (path "x" arm) ⟨10,15⟩)
    (some (.mk (.int 7) ⟨22,23⟩))) ⟨0,23⟩

private def reads (arm : Span) (atGuard : Option Ty) : Bool :=
  match check (twoReads arm) (some .nat) false, check (twoReads arm) (some .nat) true with
  | .ok (plain, _), .ok (v, s) =>
    plain.ty == .nat && v.ty == .nat && s.tyAt.get? (0, 7, 8) == some .int &&
    s.wantAt.get? (0, 7, 8) == atGuard && s.wantAt.get? (0, arm.lo, arm.hi) == some .nat
  | _, _ => false

#guard reads ⟨12,13⟩ none
#guard reads ⟨7,8⟩ (some .nat)

-- Production treats a syntactically negative literal differently from an
-- Int read that happens to be negative at run time.
#guard match check (.mk (.unary .neg (.mk (.int 1) ⟨1,2⟩)) ⟨0,2⟩) (some .nat) true with
  | .error d => d.msg.contains "never negative"
  | .ok _ => false

private def mixed : Expr :=
  let tail := Expr.mk (.if_ (.mk (.bool false) ⟨20,25⟩) (.mk [] (path "x" ⟨28,29⟩) ⟨27,30⟩)
    (some (path "a" ⟨36,37⟩))) ⟨17,37⟩
  .mk (.if_ (.mk (.bool true) ⟨3,7⟩) (.mk [] (path "a" ⟨10,11⟩) ⟨9,12⟩)
    (some tail)) ⟨0,37⟩

private def joined (want : Option Ty) (out : Ty) (atInt : Option Ty) : Bool :=
  match check mixed want true with
  | .ok (v, s) =>
    v.ty == out && s.tyAt.get? (0, 0, 37) == some out &&
    s.wantAt.get? (0, 36, 37) == none && s.tyAt.get? (0, 17, 37) == some out &&
    s.tyAt.get? (0, 10, 11) == some .nat && s.tyAt.get? (0, 28, 29) == some .int &&
    s.wantAt.get? (0, 28, 29) == atInt && s.wantAt.get? (0, 10, 11) == none
  | .error _ => false

#guard joined none .int none
#guard joined (some .nat) .nat (some .nat)

end F0029.Recording
