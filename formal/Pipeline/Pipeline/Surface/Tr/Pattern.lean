import Pipeline.Surface.Tr.Cx

/-!
# The translator's patterns (F0019 S4e)

`matchPat` is `Elab.matchPat`, typed: a pattern against a value gives the condition that the
value matches and the bindings of the pattern's names, in order. The value is a projection
of a variable, so each part is an `Open` term, built in whatever typing context it is placed
in (`Open.at`): a condition stands where the value's variable is in scope, and a binding after
the bindings before it. A name that the context does not give the expected type makes the
translator refuse, never produce an ill-typed term.
-/

namespace Pipeline.Surface.Tr

open TypedTLA
open Pipeline.Surface.Front (CTy)

/-- A term of type `τ` in every typing context that has its free variables. -/
abbrev Open (Φ : FnTyEnv) (τ : Ty) := (Γ : TyEnv) → E (Tm Φ Γ τ)

/-- A binding of a pattern: the variable, its type and its value. -/
structure PLet (Φ : FnTyEnv) where
  x : Var
  ty : Ty
  v : Open Φ ty

/-- A pattern, matched: the condition (and whether it is the literal `true`), the bindings
in order, and the context with the pattern's names bound. -/
structure PRes (Φ : FnTyEnv) where
  cond : Open Φ .bool
  isTrue : Bool
  lets : List (PLet Φ)
  cx : Cx

/-- `Elab.andAlso`: a conjunction that drops `true`. -/
def andAlso {Φ} (a : Open Φ .bool) (ta : Bool) (b : Open Φ .bool) (tb : Bool) :
    Open Φ .bool × Bool :=
  if ta then (b, tb) else if tb then (a, ta) else
    (fun Γ => do return Tm.and (← a Γ) (← b Γ), false)

def trueO {Φ} : Open Φ .bool := fun _ => pure (Tm.boolLit true)

/-- `Elab.letsE`: the bindings around a body built under them. -/
def wrapLets {Φ} {τ : Ty} : List (PLet Φ) → (Γ : TyEnv) → Open Φ τ → E (Tm Φ Γ τ)
  | [], Γ, body => body Γ
  | l :: ls, Γ, body => do
    return Tm.letIn l.x (← l.v Γ) (← wrapLets ls (Γ.extend l.x l.ty) body)

/-- `Elab.matchChain` on a value of the variant whose payload types are `pts`: branch `k`
binds its payload to the variable it names; the constructors after the first are matched on
`tmp`. -/
def chain {Φ} {τ : Ty} (tmp : Var) (branch : Nat → (x : Var) × ((p : Ty) → (Γ : TyEnv) →
    E (Tm Φ (Γ.extend x p) τ))) : (pts : List Ty) → Nat → (Γ : TyEnv) →
    Tm Φ Γ (Front.sumTy pts) → E (Tm Φ Γ τ)
  | [], _, _, _ => throw "translator: a match on a type without constructors"
  | [p], k, Γ, s => do
    let ⟨x, b⟩ := branch k
    return Tm.letIn x s (← b p Γ)
  | p :: p' :: rest, k, Γ, s => do
    let ⟨x, b⟩ := branch k
    let rTy := Front.sumTy (p' :: rest)
    let tv ← varAt (Φ := Φ) (Γ := Γ.extend tmp rTy) tmp rTy
    return Tm.matchSum s x (← b p Γ) tmp (← chain tmp branch (p' :: rest) (k + 1) _ tv)

/-- `Elab.isCtor`: whether `v` is constructor `i`. -/
def isCtor {Φ} (tmp : Var) (pts : List Ty) (i : Nat) (v : Open Φ (Front.sumTy pts)) :
    Open Φ .bool := fun Γ => do
  chain tmp (fun k => ⟨"_", fun _ _ => pure (Tm.boolLit (decide (k = i)))⟩) pts 0 Γ (← v Γ)

/-- `Elab.payloadAt`: the payload of `v`, constructor `i`; `unreachable` in the others. -/
def payloadAt {Φ} (tmp pv : Var) (pts : List Ty) (i : Nat) (v : Open Φ (Front.sumTy pts))
    (P : Ty) : Open Φ P := fun Γ => do
  chain tmp (fun k => if k = i then
      ⟨pv, fun p Γ' => do varAt (Φ := Φ) (Γ := Γ'.extend pv p) pv P⟩
    else ⟨"_", fun _ _ => pure (Tm.unreachable P)⟩) pts 0 Γ (← v Γ)

/-- Field `j` of a record whose fields have types `ts`. -/
def fieldO {Φ} (ts : List Ty) (j : Nat) (v : Open Φ (Front.tupTy ts)) (t : Ty) : Open Φ t :=
  fun Γ => do (← Tm.field ts j (← v Γ)).at t "a field"

/-- The constructor of a variant or option type a pattern's path names: its index, its
fields, and the payload types of all constructors. -/
def ctorOf (cx : Cx) (c : CTy) (p : _root_.Surface.Path) :
    E (Option (Nat × List _root_.Surface.Check.Field × List Ty)) := do
  match c with
  | .option _ => pure ()
  | .def_ id => match cx.st.types[id]? with
    | some { kind := .variant _, .. } => pure ()
    | _ => return none
  | _ => return none
  let ctors ← cx.ctorInfo c
  let last := p.segments.getLast?.map (·.text)
  match ctors.zipIdx.find? fun ((n, _), _) => last == some n with
  | some ((_, fs), i) => return some (i, fs, ← cx.payloadTys c)
  | none => return none

/-- A bare name in an irrefutable let or binder always introduces a local.
Only a match arm or `require let` tests whether the name is a constructor. -/
inductive PatternUse where
  | binding
  | testing

mutual

/-- `Elab.matchPat`: the pattern `pat` against the value `v` of `check`'s type `c`. -/
def matchPat {Φ} (use : PatternUse) : Nat → Cx → _root_.Surface.Pattern → (c : CTy) → (τ : Ty) → Open Φ τ →
    E (PRes Φ)
  | 0, _, _, _, _, _ => fuelErr
  | fuel + 1, cx, .mk k _, c, τ, v => do
    let tmp := cx.name "$m"
    match k with
    | .wild => return { cond := trueO, isTrue := true, lets := [], cx }
    | .int n =>
      if let .bv s w := τ then
        return { cond := fun Γ => do
                   return Tm.eq (← (← v Γ).at? (.bv s w) "a fixed-width integer") (← checkedBvLit s w n),
                 isTrue := false, lets := [], cx }
      return { cond := fun Γ => do return Tm.eq (← (← v Γ).at? .int "an integer") (Tm.intLit n),
               isTrue := false, lets := [], cx }
    | .bool b =>
      return { cond := fun Γ => do return Tm.eq (← (← v Γ).at? .bool "a boolean") (Tm.boolLit b),
               isTrue := false, lets := [], cx }
    | .path p =>
      let ctor ← match use with
        | .binding => pure none
        | .testing => ctorOf cx c p
      match ctor, p.segments with
      | some (i, fs, pts), _ => payload fuel cx tmp pts i fs [] τ v
      | none, [x] =>
        return { cond := trueO, isTrue := true, lets := [⟨cx.name x.text, τ, v⟩],
                 cx := cx.bind x.text }
      | none, _ => throw "translator: pattern: unknown constructor"
    | .positional p pats =>
      let some (i, fs, pts) ← ctorOf cx c p | throw "translator: pattern: unknown constructor"
      if pats.length != fs.length then throw "translator: pattern: wrong number of fields"
      payload fuel cx tmp pts i fs (pats.zipIdx.map fun (q, j) => (j, q)) τ v
    | .named p fields _ =>
      if let .def_ id := c then
        if let some { kind := .struct fs, .. } := cx.st.types[id]? then
          let ts ← fs.mapM (cx.lay ·.ty)
          let v' : Open Φ (Front.tupTy ts) := fun Γ => do (← v Γ).at? (Front.tupTy ts) "a struct"
          let subs ← fields.mapM fun (f, q) => do
            let some (fd, j) := fs.zipIdx.find? (·.1.name == f.text)
              | throw s!"translator: pattern: no field {f.text}"
            pure (j, q.getD (.mk (.path ⟨[f], f.span⟩) f.span), fd.ty)
          return ← subPats use fuel cx ts v' subs { cond := trueO, isTrue := true, lets := [], cx }
      let some (i, fs, pts) ← ctorOf cx c p | throw "translator: pattern: unknown constructor"
      let subs ← fields.mapM fun (f, q) => do
        let some (_, j) := fs.zipIdx.find? (·.1.name == f.text)
          | throw s!"translator: pattern: no field {f.text}"
        pure (j, q.getD (.mk (.path ⟨[f], f.span⟩) f.span))
      payload fuel cx tmp pts i fs subs τ v
    | .tuple pats =>
      let .tuple cs := c | throw "translator: a tuple pattern on another type"
      if pats.length != cs.length then throw "translator: a tuple pattern of the wrong length"
      let ts ← cs.mapM cx.lay
      let v' : Open Φ (Front.tupTy ts) := fun Γ => do (← v Γ).at? (Front.tupTy ts) "a tuple"
      subPats use fuel cx ts v' ((pats.zip cs).zipIdx.map fun ((q, c), j) => (j, q, c))
        { cond := trueO, isTrue := true, lets := [], cx }
    | .or _ => throw "translator: an or-pattern outside a match"
    | .bitVec _ => throw "translator: a bit vector"

/-- Sub-patterns on fields of the record `v`, after `acc`. -/
def subPats {Φ} (use : PatternUse) : Nat → Cx → (ts : List Ty) → Open Φ (Front.tupTy ts) →
    List (Nat × _root_.Surface.Pattern × CTy) → PRes Φ → E (PRes Φ)
  | 0, _, _, _, _, _ => fuelErr
  | _ + 1, _, _, _, [], acc => pure acc
  | fuel + 1, cx, ts, v, (j, q, c) :: rest, acc => do
    let t := ts.getD j .bool
    let r ← matchPat use fuel acc.cx q c t (fieldO ts j v t)
    let (cond, isTrue) := andAlso acc.cond acc.isTrue r.cond r.isTrue
    subPats use fuel cx ts v rest { cond, isTrue, lets := acc.lets ++ r.lets, cx := r.cx }

/-- The sub-patterns `subs` of constructor `i` on its payload (`matchPat`'s `payload`). -/
def payload {Φ} : Nat → Cx → Var → (pts : List Ty) → Nat → List _root_.Surface.Check.Field →
    List (Nat × _root_.Surface.Pattern) → (τ : Ty) → Open Φ τ → E (PRes Φ)
  | 0, _, _, _, _, _, _, _, _ => fuelErr
  | fuel + 1, cx, tmp, pts, i, fs, subs, τ, v => do
    let pv := cx.temp "p"
    let ts ← fs.mapM (cx.lay ·.ty)
    let P := pts.getD i .bool
    let pvO : Open Φ (Front.tupTy ts) := fun Γ => varAt pv (Front.tupTy ts)
    let r ← subPats .testing fuel cx.deeper ts pvO (subs.map fun (j, q) => (j, q, (fs.getD j default).ty))
      { cond := trueO, isTrue := true, lets := [], cx := cx.deeper }
    let sv : Open Φ (Front.sumTy pts) := fun Γ => do (← v Γ).at? (Front.sumTy pts) "a variant"
    let bindP : PLet Φ := ⟨pv, P, payloadAt tmp pv pts i sv P⟩
    let inner : Open Φ .bool := if r.isTrue then r.cond else fun Γ => do
      return Tm.letIn pv (← bindP.v Γ) (← r.cond (Γ.extend pv P))
    let (cond, isTrue) := if pts.length = 1 then (inner, r.isTrue)
      else andAlso (isCtor tmp pts i sv) false inner r.isTrue
    return { cond, isTrue, lets := if r.lets.isEmpty then [] else bindP :: r.lets, cx := r.cx }

end

/-- A binder's pattern (`Elab.bindOne`): the binder's variable, the bindings of the pattern's
names from it, and the context with them bound. A pattern that may not match is refused. -/
def bindPat {Φ} (fuel : Nat) (cx : Cx) (pat : _root_.Surface.Pattern) (c : CTy) (τ : Ty) :
    E (Var × List (PLet Φ) × Cx) := do
  match pat with
  | .mk (.path ⟨[x], _⟩) _ => return (cx.name x.text, [], cx.bind x.text)
  | .mk .wild _ => return ("_", [], cx)
  | pat =>
    let x := cx.temp "b"
    let r ← matchPat (Φ := Φ) .binding fuel cx.deeper pat c τ (fun _ => varAt x τ)
    if !r.isTrue then throw "translator: a binder with a pattern that may not match"
    return (x, r.lets, r.cx)

end Pipeline.Surface.Tr
