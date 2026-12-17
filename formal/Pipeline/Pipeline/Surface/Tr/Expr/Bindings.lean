import Pipeline.Surface.Tr.Pattern

/-! # Local bindings and match branches (F0019 S4e) -/

namespace Pipeline.Surface.Tr

open TypedTLA
open Pipeline.Surface.Front (CTy)

/-- The scrutinee scopes over the arms in both action match translations.
The same short reserved slot suffices in every function. -/
def Cx.matchVar (_cx : Cx) : Var := generated "s"

/-- `check` resolves `Self` under the impl owner, then restores the outer
context. A checked binding at a named record type already contains that
owner. Recover it without assuming the impl is the model's state. -/
def Cx.letAnnotation (cx : Cx) (te : _root_.Surface.TypeExpr) (sp : SSpan) : E CTy := do
  if let .mk (.path ⟨[x], _⟩ []) _ := te then
    if x.text == "Self" then
      if let some (.def_ id) := cx.tyAtRec cx.unit sp then
        if let some { kind := .struct _, .. } := cx.st.types[id]? then
          return .def_ id
  cx.annTy te

/-- Keep the sequence elements separate from their open translations. Each
read and continuation runs under precisely the variables in scope there. -/
def seqFold {α Φ t te} (a xv : Var) (xs : List α) (acc : Open Φ (.seq te))
    (read : α → Open Φ t)
    (next : (Γ : TyEnv) → E (Tm Φ ((Γ.extend a (.seq te)).extend xv t) (.seq te))) :
    Open Φ (.seq te) :=
  xs.foldl (fun prior x Γ => do
    let r ← next Γ
    return Tm.letIn a (← prior Γ) (Tm.letIn xv (← read x (Γ.extend a (.seq te))) r)) acc

/-- Flat patterns already give field indices and names. Build their projections
like sequential patterns, leaving the entire arm budget for the body. -/
def fieldLets {Φ} (cx : Cx) (ts : List Ty) (pv : Var) (binds : List (Nat × String)) :
    List (PLet Φ) × Cx :=
  let v : Open Φ (Front.tupTy ts) := fun _ => varAt pv (Front.tupTy ts)
  let lets := binds.map fun (i, name) =>
    let t := ts.getD i .bool
    (⟨cx.name name, t, fieldO ts i v t⟩ : PLet Φ)
  (lets, binds.foldl (fun scope b => scope.bind b.2) cx)

/-- Build the sum eliminator structurally. Sibling constructors share the same
translation budget, even when a single wildcard covers the entire sum. -/
def matchChain {Φ τ} (tmp : Var)
    (branch : (Γ : TyEnv) → String × List _root_.Surface.Check.Field → (p : Ty) →
      E ((x : Var) × Tm Φ (Γ.extend x p) τ)) :
    (Γ : TyEnv) → (ctors : List ((String × List _root_.Surface.Check.Field) × Ty)) →
    Tm Φ Γ (Front.sumTy (ctors.map (·.2))) → E (Tm Φ Γ τ)
  | _, [], _ => throw "translator: a match on a type without constructors"
  | Γ, [(k, p)], s => do
    let ⟨x, b⟩ ← branch Γ k p
    return Tm.letIn x s b
  | Γ, (k, p) :: (k', p') :: rest, s => do
    let ⟨x, b⟩ ← branch Γ k p
    let rTy := Front.sumTy ((k', p') :: rest |>.map (·.2))
    let tv ← varAt (Φ := Φ) (Γ := Γ.extend tmp rTy) tmp rTy
    let r ← matchChain tmp branch (Γ.extend tmp rTy) ((k', p') :: rest) tv
    return Tm.matchSum s x b tmp r

end Pipeline.Surface.Tr
