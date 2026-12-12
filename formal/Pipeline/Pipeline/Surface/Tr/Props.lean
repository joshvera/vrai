import Pipeline.Surface.Tr.Model
import Pipeline.Surface.Tr.Alpha
import Pipeline.Props

/-!
# The translator's temporal properties (F0019 S4e)

A model's property `Owner::f`, `fn f() -> Temporal`, as a `Temp` (`Pipeline/Props.lean`) with
its typing, `TempTyped`: each state predicate is a Boolean over the binders and `self`, each
step predicate over the binders, `self` and `next`, and each binder's domain a set of the
binder's type. The translation mirrors `Elab.elabTemp` and `Elab.elabProp`.
-/

namespace Pipeline.Surface.Tr

open TypedTLA
open Pipeline.Surface.Front (CTy)

/-- A temporal formula over binders typed by `Γ`, with states of type `S`. -/
inductive TempTyped (S : Ty) : TyEnv → Temp → Prop where
  | state {Γ e} : HasTypeM .empty (Γ.extend "self" S) e .bool → TempTyped S Γ (.state e)
  | step {Γ e} : HasTypeM .empty ((Γ.extend "self" S).extend "next" S) e .bool →
      TempTyped S Γ (.step e)
  | not {Γ φ} : TempTyped S Γ φ → TempTyped S Γ (.not φ)
  | and {Γ φ ψ} : TempTyped S Γ φ → TempTyped S Γ ψ → TempTyped S Γ (.and φ ψ)
  | or {Γ φ ψ} : TempTyped S Γ φ → TempTyped S Γ ψ → TempTyped S Γ (.or φ ψ)
  | imp {Γ φ ψ} : TempTyped S Γ φ → TempTyped S Γ ψ → TempTyped S Γ (.imp φ ψ)
  | always {Γ φ} : TempTyped S Γ φ → TempTyped S Γ (.always φ)
  | eventually {Γ φ} : TempTyped S Γ φ → TempTyped S Γ (.eventually φ)
  | leadsTo {Γ φ ψ} : TempTyped S Γ φ → TempTyped S Γ ψ → TempTyped S Γ (.leadsTo φ ψ)
  | all {Γ x dom t φ} : HasTypeM .empty Γ dom (.set t) → TempTyped S (Γ.extend x t) φ →
      TempTyped S Γ (.all x dom φ)
  | any {Γ x dom t φ} : HasTypeM .empty Γ dom (.set t) → TempTyped S (Γ.extend x t) φ →
      TempTyped S Γ (.any x dom φ)

/-- A temporal formula with its typing. -/
structure TT (S : Ty) (Γ : TyEnv) where
  φ : Temp
  ok : TempTyped S Γ φ

/-- A temporal formula (`Elab.elabTemp`): `always`, `eventually`, `leads_to`, `!`, `&&`,
`||`, `==>`, `all` and `exists` over binders, closures over the state (`|s| p`, `|s, t| p`),
and `Owner::f`, a predicate of the state or of a step. -/
def trTemp (st : _root_.Surface.Check.St) (S : Ty) : Nat → (Γ : TyEnv) → Cx → SExpr → E (TT S Γ)
  | 0, _, _, _ => fuelErr
  | fuel + 1, Γ, cx, .mk k sp => do
    let sub := trTemp st S fuel Γ cx
    match k with
    | .call (.mk (.path ⟨[op], _⟩) _) args =>
      match op.text, args with
      | "always", [.mk none a] => let a ← sub a; return ⟨.always a.φ, .always a.ok⟩
      | "eventually", [.mk none a] => let a ← sub a; return ⟨.eventually a.φ, .eventually a.ok⟩
      | "leads_to", [.mk none a, .mk none b] =>
        let a ← sub a; let b ← sub b; return ⟨.leadsTo a.φ b.φ, .leadsTo a.ok b.ok⟩
      | f, _ => throw s!"translator: the temporal operator {f}"
    | .unary .not a => let a ← sub a; return ⟨.not a.φ, .not a.ok⟩
    | .binary .and a b => let a ← sub a; let b ← sub b; return ⟨.and a.φ b.φ, .and a.ok b.ok⟩
    | .binary .or a b => let a ← sub a; let b ← sub b; return ⟨.or a.φ b.φ, .or a.ok b.ok⟩
    | .binary .implies a b =>
      let a ← sub a; let b ← sub b; return ⟨.imp a.φ b.φ, .imp a.ok b.ok⟩
    | .block (.mk [] a _) => sub a
    | .path p =>
      let (f, _, _) ← refFn st (.mk k sp)
      match f.params with
      | [] => let t ← statePredIn st S Γ (.mk k sp); return ⟨.state t.e, .state t.ok⟩
      | [_] => let t ← stepPredIn st S Γ (.mk k sp); return ⟨.step t.e, .step t.ok⟩
      | _ => throw s!"translator: {"::".intercalate (p.segments.map (·.text))}: a predicate with parameters"
    | .quant q binders (.mk [] tail bsp) =>
      let isAll ← match q with
        | .all => pure true
        | .exists_ => pure false
        | _ => throw "translator: a temporal formula under choose or sum"
      match binders with
      | [] => sub tail
      | .mk pat dom _ :: bs =>
        let (d, c, _) ← binderDom 1000 .empty Γ cx pat.sp dom
        let t ← setElem "a temporal binder" d.ty
        let (v, lets, cx') ← bindPat (Φ := .empty) 1000 cx pat c t
        if !lets.isEmpty then throw "translator: a temporal binder with a pattern"
        let dt : Tm .empty Γ (.set t) ← d.tm.at? (.set t) "a temporal binder's domain"
        let inner ← trTemp st S fuel (Γ.extend v t) cx' (.mk (.quant q bs (.mk [] tail bsp)) sp)
        return if isAll then ⟨.all v dt.e inner.φ, .all dt.ok inner.ok⟩
          else ⟨.any v dt.e inner.φ, .any dt.ok inner.ok⟩
    | .closure _ ps none body =>
      let body := _root_.Surface.Closure.body body
      match _root_.Surface.Closure.names ps with
      | some [x] =>
      let cx' := (({ cx with self := none } : Cx)).bindVar x.text "self"
      let t ← trAt 1000 .empty (Γ.extend "self" S) cx' .bool body
      return ⟨.state t.e, .state t.ok⟩
      | some [x, y] =>
      let cx' := ((({ cx with self := none } : Cx)).bindVar x.text "self").bindVar y.text "next"
      let t ← trAt 1000 .empty ((Γ.extend "self" S).extend "next" S) cx' .bool body
      return ⟨.step t.e, .step t.ok⟩
      | _ => throw "translator: a temporal formula of another form"
    | _ => throw "translator: a temporal formula of another form"

/-- Property `ref`, `Owner::f` with `fn f() -> Temporal`: its name and formula
(`Elab.elabProp`). -/
def trProp (st : _root_.Surface.Check.St) (S : Ty) (ref : SExpr) :
    E (String × TT S (fun _ => none)) := do
  let (f, u, key) ← refFn st ref
  if f.selfParam.isSome || !f.params.isEmpty then
    throw s!"translator: {f.name.text}: a property with parameters"
  let .mk stmts tail _ := f.body
  if !stmts.isEmpty then throw s!"translator: {f.name.text}: a property with statements"
  let cx : Cx := { st, unit := u, key, fn := f.name.text, stack := [f.name.text] }
  return (f.name.text, ← trTemp st S 400 (fun _ => none) cx tail)

/-- `alphaEq` on temporal formulas: `env` pairs the binders. -/
def alphaTemp : List (Var × Var) → Temp → Temp → Bool
  | env, .state a, .state b | env, .step a, .step b => alphaEq alphaFuel [] env a b
  | env, .not a, .not b | env, .always a, .always b | env, .eventually a, .eventually b =>
    alphaTemp env a b
  | env, .and a1 a2, .and b1 b2 | env, .or a1 a2, .or b1 b2 | env, .imp a1 a2, .imp b1 b2
  | env, .leadsTo a1 a2, .leadsTo b1 b2 => alphaTemp env a1 b1 && alphaTemp env a2 b2
  | env, .all x d a, .all y e b | env, .any x d a, .any y e b =>
    alphaEq alphaFuel [] env d e && alphaTemp ((x, y) :: env) a b
  | _, _, _ => false

end Pipeline.Surface.Tr
