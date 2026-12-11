import Pipeline.FxModel
import Pipeline.Typing

/-!
# Well-typed models with effects

`FActTyped O Φ Γ a τ` is `HasActionTypeM` for an action that may perform operations
(`FAct`): one more rule, for `op n arg x k`. `O n = some (a, r)` gives the operation's argument
type `a` and the type `r` of its result, which `k` reads as `x`. The handler's state is not a
variable of the workload, so the rule says nothing of it.

`FxModel.Typed F W H O` says that every part of a model with effects is well typed: the
workload's `init`, `next` and fairness actions yield states of type `W` (with operations typed
by `O`), its invariants and properties are over `self : W`, and the handler's action for each
operation `n` with `O n = some (a, r)` yields the pair of the handler's next state and the
result, of type `H × r`, from `hV : H` and `aV : a`. In the workload a handle is `preE`, a
Boolean, so `W` lays out the carrier field as `bool`.

The handler's state is `preE` before `init`, not a value of type `H`: an action that makes the
handler (`Net::new()`) does not read `hV`, and its typing under `hV : H` says nothing about
the state it starts from. So the typing is stated per operation, not as `Model.Typed` of
`F.subst`.
-/

namespace Pipeline

open TypedTLA

/-- Each operation's argument type and result type. -/
abbrev OpTys := OpName → Option (Ty × Ty)

/-- `HasActionTypeM`, with operations typed by `O`. -/
inductive FActTyped (O : OpTys) (Φ : FnTyEnv) : TyEnv → FAct → Ty → Prop where
  | ret {Γ e τ} : HasTypeM Φ Γ e τ → FActTyped O Φ Γ (.ret e) τ
  | letAct {Γ x e a t₁ τ} :
      HasTypeM Φ Γ e t₁ → FActTyped O Φ (Γ.extend x t₁) a τ →
      FActTyped O Φ Γ (.letAct x e a) τ
  | req {Γ cond a τ} :
      HasTypeM Φ Γ cond .bool → FActTyped O Φ Γ a τ → FActTyped O Φ Γ (.req cond a) τ
  | anyNil {Γ τ} : FActTyped O Φ Γ (.any []) τ
  | anyCons {Γ a rest τ} :
      FActTyped O Φ Γ a τ → FActTyped O Φ Γ (.any rest) τ → FActTyped O Φ Γ (.any (a :: rest)) τ
  | oneOf {Γ x dom a t₁ τ} :
      HasTypeM Φ Γ dom (.set t₁) → FActTyped O Φ (Γ.extend x t₁) a τ →
      FActTyped O Φ Γ (.oneOf x dom a) τ
  /-- Perform `n` on an argument of its type; `k` reads its result as `x`. -/
  | op {Γ n arg x k a r τ} :
      O n = some (a, r) → HasTypeM Φ Γ arg a → FActTyped O Φ (Γ.extend x r) k τ →
      FActTyped O Φ Γ (.op n arg x k) τ

/-- `hV : H`. -/
def handlerTy (H : Ty) : TyEnv := TyEnv.extend (fun _ => none) hV H

/-- `hV : H, aV : a`: where a handler's action for an operation with argument type `a` runs. -/
def opTy (H a : Ty) : TyEnv := (handlerTy H).extend aV a

namespace FxModel

open Model (selfTy)

/-- Every part of the model with effects is well typed: the workload's states have type `W`,
the handler's type `H`, and the operations the types `O`. -/
structure Typed (F : FxModel) (W H : Ty) (O : OpTys) : Prop where
  ops : ∀ p ∈ F.ops, ∃ a r, O p.1 = some (a, r) ∧
    HasActionTypeM .empty (opTy H a) p.2 (.pair H r)
  init : FActTyped O .empty (fun _ => none) F.init W
  next : FActTyped O .empty (selfTy W) F.next W
  invs : ∀ φ ∈ F.invs, HasTypeM .empty (selfTy W) φ .bool
  hinvs : ∀ φ ∈ F.hinvs, HasTypeM .empty (handlerTy H) φ .bool
  fairness : ∀ f ∈ F.fairness, FActTyped O .empty (selfTy W) f.2 W
  assumes : ∀ φ ∈ F.assumes, HasTypeM .empty (fun _ => none) φ .bool

end FxModel

end Pipeline
