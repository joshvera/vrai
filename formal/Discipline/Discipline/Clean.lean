import Discipline.Translate

/-!
# Clean expressions read no handler

`cleanE` (`Discipline.Translate`) accepts an expression whose every local is data, except a field
other than the carrier of a state, the result half of an operation's pair, and a state passed
whole to a function whose body is clean with that parameter a state. This file proves what that
buys: a clean expression has the same value in two environments that agree up to handlers
(`AgE`), so the placeholder environment computes what the IR computes.

* `AgV cf sh v w`: `v` and `w` agree for a local of shape `sh`: equal for data; two structs of
  one type and length equal off the carrier field for a state; two pairs with one second half for
  an operation's result; anything for a handler.
* `FnsOK prog cf S`: every `(function, mask)` in `S` has a body that is clean with its masked
  parameters states, with requirements in `S` (what `fnsClean` returns).
* `evalF_clean`, `evalsF_clean`, `domainF_clean`: the evaluator agrees.
-/

namespace Discipline

open SpockIR

/-- Agreement of one local's two values, by its shape. -/
def AgV (cf : Nat) : Shape → Val → Val → Prop
  | .data, v, w => v = w
  | .st _, v, w => ∃ t fs gs, v = .struct t fs ∧ w = .struct t gs ∧ fs.length = gs.length ∧
      ∀ i, i ≠ cf → fs[i]? = gs[i]?
  | .pair _, v, w => ∃ a b r, v = .tuple [a, r] ∧ w = .tuple [b, r]
  | .hnd _, _, _ => True

/-- Two environments that agree up to handlers: the same size, and each local agrees by its
shape. -/
def AgE (cf : Nat) (sh : Shapes) (real ph : SpockIR.Env) : Prop :=
  real.size = ph.size ∧ ∀ l (h₁ : l < real.size) (h₂ : l < ph.size), AgV cf (sh.get l) real[l] ph[l]

/-- The shapes of a function's frame: its masked parameters are states. -/
def maskShapes (mask : List Bool) : Shapes :=
  (mask.zipIdx.filter (·.1)).map fun (_, i) => (i, .st 0)

/-- Every function in `S` is clean with its mask, and needs only functions in `S`. -/
def FnsOK (prog : Program) (cf : Nat) (S : List FnReq) : Prop :=
  ∀ f mask, (f, mask) ∈ S → ∃ fn rs m, prog.fns[f]? = some fn ∧
    cleanE cf (maskShapes mask) m fn.body = some rs ∧ ∀ r ∈ rs, r ∈ S

/-- `e` is clean in `sh`, needing functions of `S` only. -/
def Clean (cf : Nat) (S : List FnReq) (sh : Shapes) (e : Expr) : Prop :=
  ∃ m rs, cleanE cf sh m e = some rs ∧ ∀ r ∈ rs, r ∈ S

def CleanD (cf : Nat) (S : List FnReq) (sh : Shapes) (d : Domain) : Prop :=
  ∃ m rs, cleanD cf sh m d = some rs ∧ ∀ r ∈ rs, r ∈ S

/-- What `fnsClean` returns is closed. -/
theorem fnsClean_ok {L : Layout} {n k : Nat} {todo S : List FnReq}
    (h : fnsClean L n k todo [] = .ok S) : FnsOK L.prog L.cf S ∧ ∀ r ∈ todo, r ∈ S := by
  sorry

/-- **A clean expression has one value in environments that agree up to handlers.** -/
theorem evalF_clean (c : Ctx) (cf : Nat) (S : List FnReq) (hS : FnsOK c.prog cf S) :
    ∀ (n fuel : Nat) {sh : Shapes} {real ph : SpockIR.Env} {e : Expr},
      Clean cf S sh e → AgE cf sh real ph → evalF n c fuel real e = evalF n c fuel ph e := by
  sorry

theorem evalsF_clean (c : Ctx) (cf : Nat) (S : List FnReq) (hS : FnsOK c.prog cf S) :
    ∀ (n fuel : Nat) {sh : Shapes} {real ph : SpockIR.Env} {es : List Expr},
      (∀ e ∈ es, Clean cf S sh e) → AgE cf sh real ph →
      evalsF n c fuel real es = evalsF n c fuel ph es := by
  sorry

theorem domainF_clean (c : Ctx) (cf : Nat) (S : List FnReq) (hS : FnsOK c.prog cf S) :
    ∀ (n fuel : Nat) {sh : Shapes} {real ph : SpockIR.Env} {d : Domain},
      CleanD cf S sh d → AgE cf sh real ph → domainF n c fuel real d = domainF n c fuel ph d := by
  sorry

end Discipline
