import Pipeline.Surface.Tr.Pattern

/-!
# The translator's expressions (F0019 S4e)

`tr` translates an expression of `check`'s tree into a `Tm`, a Typed TLA term with its typing,
in `elab`'s encoding (`Pipeline/Surface/Elab.lean`, `elabE`): the same terms, so that the two
can be compared term by term (`pipeline trdiff`). It reads the type `check` gives each node
(`St.tyAt`) and what each name resolves to (`St.resAt`) instead of resolving and inferring
on its own.

What it does not translate yet it refuses with `translator: not yet ..`.
-/

namespace Pipeline.Surface.Tr

open TypedTLA
open Pipeline.Surface.Front (CTy)

mutual

/-- An expression, translated. -/
def tr : Nat → (Φ : FnTyEnv) → (Γ : TyEnv) → Cx → SExpr → E (STm Φ Γ)
  | 0, _, _, _, _ => fuelErr
  | fuel + 1, Φ, Γ, cx, .mk k sp => do
    match k with
    | .bool b => return ⟨.bool, Tm.boolLit b⟩
    | .int n => return ⟨.int, Tm.intLit n⟩
    | .selfValue => match cx.self with
      | some v => Tm.var v
      | none => throw "translator: self outside a method"
    | .path p => trPath fuel Φ Γ cx p.span
    | .tuple es =>
      let xs ← trList fuel Φ Γ cx es
      return ⟨Front.tupTy (xs.map (·.ty)), Tm.tup _ xs rfl⟩
    | .set es =>
      match ← cx.tyAt sp with
      | .set t => return ⟨.set t, setLit t (← trListAt fuel Φ Γ cx t es)⟩
      | .map kt vt =>
        if es.isEmpty then return ⟨.map kt vt, Tm.mapEmpty kt vt⟩
        else throw "translator: a set literal of a map type"
      | _ => throw "translator: a set literal not of a set type"
    | .seq es =>
      match ← cx.tyAt sp with
      | .seq t => return ⟨.seq t, seqLit t (← trListAt fuel Φ Γ cx t es)⟩
      | _ => throw "translator: a sequence literal not of a sequence type"
    | .map entries =>
      match ← cx.tyAt sp with
      | .map kt vt => return ⟨.map kt vt, ← trEntries fuel Φ Γ cx kt vt entries (Tm.mapEmpty kt vt)⟩
      | _ => throw "translator: a map literal not of a map type"
    | .unary .not a => return ⟨.bool, Tm.not (← trAt fuel Φ Γ cx .bool a)⟩
    | .unary .neg (.mk (.int n) _) => return ⟨.int, Tm.intLit (-n)⟩
    | .unary .neg a => return ⟨.int, Tm.sub (Tm.intLit 0) (← trAt fuel Φ Γ cx .int a)⟩
    | .binary op l r => trBinary fuel Φ Γ cx op l r
    | .range lo hi inclusive =>
      let l ← trAt fuel Φ Γ cx .int lo
      let h ← trAt fuel Φ Γ cx .int hi
      return ⟨.set .int, if inclusive then Tm.rangeSet l h else rangeExcl l h⟩
    | .if_ c (.mk stmts tail _) (some otherwise) =>
      let τ ← cx.tyAt sp
      let c ← trAt fuel Φ Γ cx .bool c
      let a ← trBlockAt fuel Φ Γ cx τ stmts tail
      let b ← trAt fuel Φ Γ cx τ otherwise
      return ⟨τ, Tm.ite c a b⟩
    | .block (.mk stmts tail _) => trBlock fuel Φ Γ cx stmts tail
    | .field base f =>
      let fs ← cx.structFields (← cx.checkTy base.sp)
      let some i := fs.findIdx? (·.name == f.text)
        | throw s!"translator: not yet a derived field {f.text}"
      let ts ← fs.mapM fun fd => cx.lay fd.ty
      Tm.field ts i (← trAt fuel Φ Γ cx (Front.tupTy ts) base)
    | .component base i _ =>
      match ← cx.checkTy base.sp with
      | .tuple cs =>
        let ts ← cs.mapM cx.lay
        Tm.field ts i (← trAt fuel Φ Γ cx (Front.tupTy ts) base)
      | _ => throw "translator: a component of a non-tuple"
    | .index base key =>
      let b ← tr fuel Φ Γ cx base
      match b.ty with
      | .map kt vt => return ⟨vt, Tm.mapIdx (← b.at (.map kt vt) "a map") (← trAt fuel Φ Γ cx kt key)⟩
      | .seq t => return ⟨t, Tm.seqIdx (← b.at (.seq t) "a sequence") (← trAt fuel Φ Γ cx .int key)⟩
      | _ => throw "translator: an index into a non-map"
    | .method recv m args => trMethod fuel Φ Γ cx recv m args
    | .call callee args => trCall fuel Φ Γ cx callee args sp
    | .quant .all binders (.mk stmts tail _) =>
      return ⟨.bool, ← trQuant fuel Φ Γ cx true binders stmts tail⟩
    | .quant .exists_ binders (.mk stmts tail _) =>
      return ⟨.bool, ← trQuant fuel Φ Γ cx false binders stmts tail⟩
    | .quant .choose [.mk (.mk (.path ⟨[x], _⟩) psp) dom _] (.mk stmts tail _) =>
      let (d, _, _) ← binderDom fuel Φ Γ cx psp dom
      let τ ← setElem "a choose's domain" d.ty
      let v := cx.name x.text
      let p ← trBlockAt fuel Φ (Γ.extend v τ) (cx.bind x.text) .bool stmts tail
      return ⟨τ, Tm.choose v (← d.at (.set τ) "a choose's domain") p⟩
    | .quant .sum [.mk (.mk (.path ⟨[x], _⟩) psp) dom _] (.mk stmts tail _) =>
      -- `elab`'s sum: from 0, one summand at a time in the order of the set's values.
      let (d, _, _) ← binderDom fuel Φ Γ cx psp dom
      let τ ← setElem "a sum's domain" d.ty
      let elems : List (Tm Φ Γ τ) ← closedElems "sum" τ d.tm.e
      let v := cx.name x.text
      let body ← trBlockAt fuel Φ (Γ.extend v τ) (cx.bind x.text) .int stmts tail
      return ⟨.int, elems.foldl (fun acc c => Tm.add acc (Tm.letIn v c body)) (Tm.intLit 0)⟩
    | .match_ scrut arms =>
      let τ ← cx.tyAt sp
      let c ← cx.checkTy scrut.sp
      let s ← tr fuel Φ Γ cx scrut
      -- A match whose arms are constructors with variables; otherwise arm by arm.
      let flat : E (Tm Φ Γ τ) := do
        let ctors ← cx.ctorInfo c
        let pts ← cx.payloadTys c
        if ctors.length != pts.length then throw "translator: a variant's constructors"
        let cs := ctors.zip pts
        let s ← s.at (Front.sumTy (cs.map (·.2))) "a match's scrutinee"
        trArms fuel Φ Γ cx τ (cx.name "__m") (cx.name "__p") arms cs s
      match flat with
      | .ok r => return ⟨τ, r⟩
      | .error _ =>
        let sv := cx.name s!"__ms{fuel}"
        let b ← trArmsSeq fuel Φ (Γ.extend sv s.ty) cx τ c s.ty (fun _ => varAt sv s.ty) arms
        return ⟨τ, Tm.letIn sv s.tm b⟩
    | .struct p _ fields base =>
      let c ← cx.checkTy sp
      let τ ← cx.lay c
      match c with
      | .def_ id => match cx.st.types[id]? with
        | some { kind := .struct fs, .. } =>
          let ts ← fs.mapM (cx.lay ·.ty)
          match base with
          | none => return ⟨τ, ← (← tupOf ts (← trFields fuel Φ Γ cx fs ts fields none)).at? τ "a struct"⟩
          | some b =>
            let b ← trAt fuel Φ Γ cx (Front.tupTy ts) b
            if let .var _ := b.e then
              return ⟨τ, ← (← tupOf ts (← trFields fuel Φ Γ cx fs ts fields (some b))).at? τ "a struct"⟩
            let tmp := cx.name "__base"
            let Γ' := Γ.extend tmp (Front.tupTy ts)
            let bv ← varAt (Φ := Φ) (Γ := Γ') tmp (Front.tupTy ts)
            let r ← tupOf ts (← trFields fuel Φ Γ' cx fs ts fields (some bv))
            return ⟨τ, ← (Tm.letIn tmp b r).at? τ "a struct"⟩
        | some { kind := .variant cs, .. } =>
          if base.isSome then throw "translator: a variant with a base"
          let name := (p.segments.getLast?.map (·.text)).getD ""
          let some (k, i) := cs.zipIdx.find? (·.1.name == name)
            | throw s!"translator: no constructor {name}"
          let ts ← k.fields.mapM (cx.lay ·.ty)
          let pts ← cx.payloadTys c
          let vs ← trFields fuel Φ Γ cx k.fields ts fields none
          return ⟨τ, ← (← Tm.inject pts i (← payloadOf ts vs)).at? τ "a variant"⟩
        | _ => throw "translator: a struct literal of this type"
      | _ => throw "translator: a struct literal of this type"
    | .mapOf key value binders =>
      let .map kt vt ← cx.tyAt sp | throw "translator: a map comprehension not of a map type"
      match key, binders with
      | .mk (.path ⟨[k], _⟩) _, [.mk (.mk (.path ⟨[x], _⟩) psp) dom _] =>
        if k.text != x.text then throw "translator: a map comprehension whose key is not its binder"
        let (d, _, _) ← binderDom fuel Φ Γ cx psp dom
        let d ← d.at (.set kt) "a map comprehension's domain"
        let v := cx.name x.text
        return ⟨.map kt vt, Tm.mapOf v d (← trAt fuel Φ (Γ.extend v kt) (cx.bind x.text) vt value)⟩
      | .mk (.tuple keys) _, _ =>
        -- `{ (x, y) -> v for x in a, y in b }`: a map over the set of the tuples.
        let names := binders.filterMap fun
          | .mk (.mk (.path ⟨[x], _⟩) _) _ _ => some x.text
          | _ => none
        let keyNames := keys.filterMap fun
          | .mk (.path ⟨[y], _⟩) _ => some y.text
          | _ => none
        if names.length != binders.length || keyNames != names || names.length < 2 then
          throw "translator: a map comprehension whose key is not its binders"
        let ts ← (← cx.checkTy key.sp) |> fun
          | .tuple cs => cs.mapM cx.lay
          | _ => throw "translator: a map comprehension's key"
        let dom ← trUnion fuel Φ Γ cx (Front.tupTy ts) binders key none
        let dom ← dom.at? (.set kt) "a map comprehension's keys"
        let pk := cx.name "__k"
        let body ← trBinds fuel Φ (Γ.extend pk kt) cx vt ts pk (names.zipIdx.map fun (x, i) => (i, x))
          value
        return ⟨.map kt vt, Tm.mapOf pk dom body⟩
      | _, _ => throw "translator: a map comprehension whose key is not its binder"
    | .setOf value binders filter =>
      match ← cx.tyAt sp with
      | .set te => return ⟨.set te, ← trUnion fuel Φ Γ cx te binders value filter⟩
      | _ => throw "translator: a set comprehension not of a set type"
    | k => throw s!"translator: not yet {kindName k}"

/-- An expression at a type. -/
def trAt : Nat → (Φ : FnTyEnv) → (Γ : TyEnv) → Cx → (τ : Ty) → SExpr → E (Tm Φ Γ τ)
  | 0, _, _, _, _, _ => fuelErr
  | fuel + 1, Φ, Γ, cx, τ, e => do (← tr fuel Φ Γ cx e).at τ "an expression"

def trList : Nat → (Φ : FnTyEnv) → (Γ : TyEnv) → Cx → List SExpr → E (List (STm Φ Γ))
  | 0, _, _, _, _ => fuelErr
  | _ + 1, _, _, _, [] => pure []
  | fuel + 1, Φ, Γ, cx, e :: es => do return (← tr fuel Φ Γ cx e) :: (← trList fuel Φ Γ cx es)

def trListAt : Nat → (Φ : FnTyEnv) → (Γ : TyEnv) → Cx → (τ : Ty) → List SExpr → E (List (Tm Φ Γ τ))
  | 0, _, _, _, _, _ => fuelErr
  | _ + 1, _, _, _, _, [] => pure []
  | fuel + 1, Φ, Γ, cx, τ, e :: es => do
    return (← trAt fuel Φ Γ cx τ e) :: (← trListAt fuel Φ Γ cx τ es)

/-- `elab`'s map literal: `mapUpdate`s from the empty map, in order. -/
def trEntries : Nat → (Φ : FnTyEnv) → (Γ : TyEnv) → Cx → (kt vt : Ty) → List (SExpr × SExpr) →
    Tm Φ Γ (.map kt vt) → E (Tm Φ Γ (.map kt vt))
  | 0, _, _, _, _, _, _, _ => fuelErr
  | _ + 1, _, _, _, _, _, [], m => pure m
  | fuel + 1, Φ, Γ, cx, kt, vt, (k, v) :: rest, m => do
    trEntries fuel Φ Γ cx kt vt rest (Tm.mapUpdate m (← trAt fuel Φ Γ cx kt k) (← trAt fuel Φ Γ cx vt v))

/-- A name in an expression, as `check` resolved it. -/
def trPath : Nat → (Φ : FnTyEnv) → (Γ : TyEnv) → Cx → SSpan → E (STm Φ Γ)
  | 0, _, _, _, _ => fuelErr
  | fuel + 1, Φ, Γ, cx, sp => do
    match ← cx.res sp with
    | .local_ x => match cx.locals.lookup x with
      | some v => Tm.var v
      | none => throw s!"translator: no local {x}"
    | .const key =>
      let some d := cx.st.consts.get? key | throw s!"translator: no constant {key}"
      let some v := d.value | throw s!"translator: the constant {key} has no value"
      -- A constant's value, where it is used, with its own unit's names and no locals.
      let τ ← cx.tyAt sp
      return ⟨τ, ← trAt fuel Φ Γ { cx with unit := d.valueUnit, locals := [], self := none } τ v⟩
    | .atom _ i => return ⟨.atom, Tm.atomLit i⟩
    | .ctor vt i =>
      let ts ← cx.payloadTys vt
      return ⟨Front.sumTy ts, ← nullary ts i⟩
    | .fn key => throw s!"translator: the function {key} as a value"

/-- A binary operator, in `elab`'s encoding. -/
def trBinary : Nat → (Φ : FnTyEnv) → (Γ : TyEnv) → Cx → _root_.Surface.BinaryOp → SExpr → SExpr →
    E (STm Φ Γ)
  | 0, _, _, _, _, _, _ => fuelErr
  | fuel + 1, Φ, Γ, cx, op, l, r => do
    let bools : E (Tm Φ Γ .bool × Tm Φ Γ .bool) := do
      return (← trAt fuel Φ Γ cx .bool l, ← trAt fuel Φ Γ cx .bool r)
    let ints : E (Tm Φ Γ .int × Tm Φ Γ .int) := do
      return (← trAt fuel Φ Γ cx .int l, ← trAt fuel Φ Γ cx .int r)
    match op with
    | .and => let (a, b) ← bools; return ⟨.bool, Tm.and a b⟩
    | .or => let (a, b) ← bools; return ⟨.bool, Tm.or a b⟩
    | .implies => let (a, b) ← bools; return ⟨.bool, Tm.imp a b⟩
    | .eq | .ne =>
      let a ← tr fuel Φ Γ cx l
      let b ← trAt fuel Φ Γ cx a.ty r
      let e := Tm.eq a.tm b
      return ⟨.bool, if op == .eq then e else Tm.not e⟩
    | .lt => let (a, b) ← ints; return ⟨.bool, Tm.lt a b⟩
    | .gt => let (a, b) ← ints; return ⟨.bool, Tm.lt b a⟩
    | .ge => let (a, b) ← ints; return ⟨.bool, Tm.le b a⟩
    | .le =>
      match ← cx.tyAt l.sp with
      | .set t =>
        -- Subset, as `elab` writes it: `let s = r; ∀ x ∈ l. x ∈ s`.
        let (x, s) := (cx.name "__x", cx.name "__s")
        let b ← trAt fuel Φ Γ cx (.set t) r
        let Γs := Γ.extend s (.set t)
        let a ← trAt fuel Φ Γs cx (.set t) l
        let body := Tm.mem (← varAt x t) (← varAt s (.set t))
        return ⟨.bool, Tm.letIn s b (Tm.forallIn x a body)⟩
      | _ => let (a, b) ← ints; return ⟨.bool, Tm.le a b⟩
    | .add => let (a, b) ← ints; return ⟨.int, Tm.add a b⟩
    | .mul => let (a, b) ← ints; return ⟨.int, Tm.mul a b⟩
    | .div => let (a, b) ← ints; return ⟨.int, Tm.div a b⟩
    | .rem => let (a, b) ← ints; return ⟨.int, Tm.mod a b⟩
    | .sub =>
      let a ← tr fuel Φ Γ cx l
      match a.ty with
      | .set t => return ⟨.set t, Tm.setDiff (← a.at (.set t) "a set") (← trAt fuel Φ Γ cx (.set t) r)⟩
      | _ => return ⟨.int, Tm.sub (← a.at .int "an integer") (← trAt fuel Φ Γ cx .int r)⟩
    | .union | .intersect =>
      let a ← tr fuel Φ Γ cx l
      let t ← setElem "| or &" a.ty
      let a ← a.at (.set t) "a set"
      let b ← trAt fuel Φ Γ cx (.set t) r
      return ⟨.set t, if op == .union then Tm.setUnion a b else Tm.setInter a b⟩
    | .in_ =>
      let b ← tr fuel Φ Γ cx r
      match b.ty with
      | .set t => return ⟨.bool, Tm.mem (← trAt fuel Φ Γ cx t l) (← b.at (.set t) "a set")⟩
      | .map kt vt =>
        return ⟨.bool, Tm.mem (← trAt fuel Φ Γ cx kt l) (Tm.mapDom (← b.at (.map kt vt) "a map"))⟩
      | _ => throw "translator: in on a non-set"
    | .concat =>
      let a ← tr fuel Φ Γ cx l
      match a.ty with
      | .seq t => return ⟨.seq t, Tm.seqAppend (← a.at (.seq t) "a sequence") (← trAt fuel Φ Γ cx (.seq t) r)⟩
      | _ => throw "translator: ++ on a non-sequence"
    | .xor | .shl | .shr => throw "translator: a bit-vector operator"

/-- A block of an expression: `let`s, then the tail. -/
def trBlock : Nat → (Φ : FnTyEnv) → (Γ : TyEnv) → Cx → List SStmt → SExpr → E (STm Φ Γ)
  | 0, _, _, _, _, _ => fuelErr
  | fuel + 1, Φ, Γ, cx, stmts, tail => do
    match stmts with
    | [] => tr fuel Φ Γ cx tail
    | .let_ (.mk (.path ⟨[x], _⟩) _) _ v _ :: rest =>
      let v ← tr fuel Φ Γ cx v
      let x := x.text
      let b ← trBlock fuel Φ (Γ.extend (cx.name x) v.ty) (cx.bind x) rest tail
      return ⟨b.ty, Tm.letIn (cx.name x) v.tm b.tm⟩
    | .let_ pat _ v _ :: rest =>
      let tmp := cx.name s!"__l{fuel}"
      let c ← cx.checkTy v.sp
      let v ← tr fuel Φ Γ cx v
      let r ← matchPat fuel cx pat c v.ty (fun _ => varAt tmp v.ty)
      if !r.isTrue then throw "translator: a let with a pattern that may not match"
      let τ ← cx.tyAt tail.sp
      let b ← wrapLets r.lets (Γ.extend tmp v.ty) fun Γ' => trBlockAt fuel Φ Γ' r.cx τ rest tail
      return ⟨τ, Tm.letIn tmp v.tm b⟩
    | _ :: _ => throw "translator: require in a function"

def trBlockAt : Nat → (Φ : FnTyEnv) → (Γ : TyEnv) → Cx → (τ : Ty) → List SStmt → SExpr →
    E (Tm Φ Γ τ)
  | 0, _, _, _, _, _, _ => fuelErr
  | fuel + 1, Φ, Γ, cx, τ, stmts, tail => do (← trBlock fuel Φ Γ cx stmts tail).at τ "a block"

/-- A range type's bound, as `check` recorded it, in its own unit's names. -/
def trBound : Nat → (Φ : FnTyEnv) → (Γ : TyEnv) → Cx → String → E (Tm Φ Γ .int × Bool)
  | 0, _, _, _, _ => fuelErr
  | fuel + 1, Φ, Γ, cx, key => do
    let some (e, u, minusOne) := cx.st.boundExprs.get? key
      | throw s!"translator: no bound {key}"
    return (← trAt fuel Φ Γ { cx with unit := u, locals := [], self := none } .int e, minusOne)

/-- The values of a type a binder ranges over (`Elab.tyDom`). -/
def tyDom : Nat → (Φ : FnTyEnv) → (Γ : TyEnv) → Cx → CTy → E (STm Φ Γ)
  | 0, _, _, _, _ => fuelErr
  | fuel + 1, Φ, Γ, cx, c => do
    match c with
    | .bool => return ⟨.set .bool, setLit .bool [Tm.boolLit false, Tm.boolLit true]⟩
    | .range lo hi =>
      let (l, _) ← trBound fuel Φ Γ cx lo
      let (h, excl) ← trBound fuel Φ Γ cx hi
      let (l, h) := if excl then exclBounds l h else (l, h)
      return ⟨.set .int, Tm.rangeSet l h⟩
    | .def_ id => match cx.st.types[id]? with
      | some { kind := .atoms as, .. } =>
        return ⟨.set .atom, setLit .atom ((List.range as.length).map Tm.atomLit)⟩
      | _ => throw "translator: a binder over this type"
    | .set t =>
      let d ← tyDom fuel Φ Γ cx t
      let τ ← setElem "a type's values" d.ty
      let elems : List (Tm Φ Γ τ) ← closedElems "a binder over sets" τ d.tm.e
      if elems.length > maxPowerset then throw "translator: a binder over the subsets of a large type"
      return ⟨.set (.set τ), setLit (.set τ) ((Pipeline.Surface.subsets elems).map (setLit τ))⟩
    | _ => throw "translator: a binder over this type"

/-- The values of a finite type, as literals (`Elab.tyVals`), at its layout `τ`. -/
def tyVals : Nat → (Φ : FnTyEnv) → (Γ : TyEnv) → Cx → CTy → (τ : Ty) → E (List (Tm Φ Γ τ))
  | 0, _, _, _, _, _ => fuelErr
  | fuel + 1, Φ, Γ, cx, c, τ => do
    let prod (cs : List CTy) : E (List Ty × List (List (STm Φ Γ))) := do
      let ts ← cs.mapM cx.lay
      let cols ← (cs.zip ts).mapM fun (c, t) => do
        return (← tyVals fuel Φ Γ cx c t).map fun x => (⟨t, x⟩ : STm Φ Γ)
      if cols.foldl (fun n c => n * c.length) 1 > maxTyVals then
        throw "translator: a binder over a type with too many values"
      return (ts, product cols)
    let record (cs : List CTy) : E (List (Tm Φ Γ τ)) := do
      let (ts, rows) ← prod cs
      rows.mapM fun r => do (← tupOf ts r).at? τ "a record's values"
    match c with
    | .tuple cs => record cs
    | .def_ id => match cx.st.types[id]? with
      | some { kind := .struct fs, .. } => record (fs.map (·.ty))
      | some { kind := .variant _, .. } => variantVals fuel Φ Γ cx c τ
      | _ => do closedElems "a binder over a type" τ (← tyDom fuel Φ Γ cx c).tm.e
    | .option _ => variantVals fuel Φ Γ cx c τ
    | _ => do closedElems "a binder over a type" τ (← tyDom fuel Φ Γ cx c).tm.e

/-- The values of a variant or an option type, constructor by constructor. -/
def variantVals : Nat → (Φ : FnTyEnv) → (Γ : TyEnv) → Cx → CTy → (τ : Ty) → E (List (Tm Φ Γ τ))
  | 0, _, _, _, _, _ => fuelErr
  | fuel + 1, Φ, Γ, cx, c, τ => do
    let pts ← cx.payloadTys c
    let per ← (← cx.ctors c).zipIdx.mapM fun (fs, i) => do
      let ts ← fs.mapM cx.lay
      let cols ← (fs.zip ts).mapM fun (c, t) => do
        return (← tyVals fuel Φ Γ cx c t).map fun x => (⟨t, x⟩ : STm Φ Γ)
      if cols.foldl (fun n c => n * c.length) 1 > maxTyVals then
        throw "translator: a binder over a type with too many values"
      (product cols).mapM fun r => do
        (← Tm.inject pts i (← payloadOf ts r)).at? τ "a variant's values"
    return per.flatten

/-- The domain of a binder `x: T` (`Elab.bindOne`): a variant, an option, a tuple or a struct
written out, or `tyDom`. -/
def typeDom : Nat → (Φ : FnTyEnv) → (Γ : TyEnv) → Cx → CTy → E (STm Φ Γ)
  | 0, _, _, _, _ => fuelErr
  | fuel + 1, Φ, Γ, cx, c => do
    let listed : Bool := match c with
      | .option _ | .tuple _ => true
      | .def_ id => match cx.st.types[id]? with
        | some { kind := .struct _, .. } | some { kind := .variant _, .. } => true
        | _ => false
      | _ => false
    if listed then
      let τ ← cx.lay c
      return ⟨.set τ, setLit τ (← tyVals fuel Φ Γ cx c τ)⟩
    tyDom fuel Φ Γ cx c

/-- A struct's or a named constructor's fields, in declaration order: given, a local of the
field's name, or the base's. -/
def trFields : Nat → (Φ : FnTyEnv) → (Γ : TyEnv) → Cx → List _root_.Surface.Check.Field →
    (ts : List Ty) → List (_root_.Surface.Ident × Option SExpr) → Option (Tm Φ Γ (Front.tupTy ts)) →
    E (List (STm Φ Γ))
  | 0, _, _, _, _, _, _, _ => fuelErr
  | fuel + 1, Φ, Γ, cx, fs, ts, given, base =>
    (fs.zip ts).zipIdx.mapM fun ((f, t), j) => do
      match given.find? (·.1.text == f.name) with
      | some (_, some v) => return ⟨t, ← trAt fuel Φ Γ cx t v⟩
      | some (_, none) => match cx.locals.lookup f.name with
        | some v => return ⟨t, ← varAt v t⟩
        | none => throw s!"translator: no local {f.name} for the field"
      | none => match base with
        | some b => Tm.field ts j b
        | none => throw s!"translator: no value for the field {f.name}"

/-- A match on a variant (`Elab.elabCtorMatch`): for each constructor, in order, its first
arm, as `matchChain`: the constructors after the first are matched on `tmp`. -/
def trArms : Nat → (Φ : FnTyEnv) → (Γ : TyEnv) → Cx → (τ : Ty) → (tmp pv : Var) →
    List _root_.Surface.Arm → (ctors : List ((String × List _root_.Surface.Check.Field) × Ty)) →
    Tm Φ Γ (Front.sumTy (ctors.map (·.2))) → E (Tm Φ Γ τ)
  | 0, _, _, _, _, _, _, _, _, _ => fuelErr
  | fuel + 1, Φ, Γ, cx, τ, tmp, pv, arms, ctors, s => do
    -- The arm of constructor `k` with payload type `p`, under `Γ'` with its variable bound.
    let branch (Γ' : TyEnv) (k : String × List _root_.Surface.Check.Field) (p : Ty) :
        E ((x : Var) × Tm Φ (Γ'.extend x p) τ) := do
      let names := k.2.map (·.name)
      let some (binds, body) := arms.findSome? fun (.mk pat body _) =>
          (patBinds k.1 names fuel pat).map (·, body)
        | throw s!"translator: a match without an arm for {k.1}"
      let binds ← binds
      let ts ← k.2.mapM (cx.lay ·.ty)
      let x := if binds.isEmpty then "_" else pv
      return ⟨x, ← trBinds fuel Φ (Γ'.extend x p) cx τ ts x binds body⟩
    match ctors, s with
    | [], _ => throw "translator: a match on a type without constructors"
    | [(k, p)], s =>
      let ⟨x, b⟩ ← branch Γ k p
      return Tm.letIn x s b
    | (k, p) :: (k', p') :: rest, s =>
      let ⟨x, b⟩ ← branch Γ k p
      let rTy := Front.sumTy ((k', p') :: rest |>.map (·.2))
      let tv ← varAt (Φ := Φ) (Γ := Γ.extend tmp rTy) tmp rTy
      let r ← trArms fuel Φ (Γ.extend tmp rTy) cx τ tmp pv arms ((k', p') :: rest) tv
      return Tm.matchSum s x b tmp r

/-- A match arm by arm (`Elab.elabArms`): the first arm whose pattern matches the value `v`
of `check`'s type `c`. The value after the last arm is never taken (spock's matches are
exhaustive): it errs. -/
def trArmsSeq : Nat → (Φ : FnTyEnv) → (Γ : TyEnv) → Cx → (τ : Ty) → CTy → (sty : Ty) →
    Open Φ sty → List _root_.Surface.Arm → E (Tm Φ Γ τ)
  | 0, _, _, _, _, _, _, _, _ => fuelErr
  | fuel + 1, Φ, Γ, cx, τ, c, sty, v, arms => do
    match arms with
    | [] => return Tm.mapIdx (Tm.mapEmpty .bool τ) (Tm.boolLit false)
    | .mk (.mk (.or alts) _) body asp :: rest =>
      trArmsSeq fuel Φ Γ cx τ c sty v (alts.map (_root_.Surface.Arm.mk · body asp) ++ rest)
    | .mk pat body _ :: rest =>
      let r ← matchPat fuel cx pat c sty v
      let b ← wrapLets r.lets Γ fun Γ' => trAt fuel Φ Γ' r.cx τ body
      if r.isTrue then return b
      return Tm.ite (← r.cond Γ) b (← trArmsSeq fuel Φ Γ cx τ c sty v rest)

/-- An arm's body under its bound fields: `let v = fld i n pv` for each, in order. -/
def trBinds : Nat → (Φ : FnTyEnv) → (Γ : TyEnv) → Cx → (τ : Ty) → (ts : List Ty) → Var →
    List (Nat × String) → SExpr → E (Tm Φ Γ τ)
  | 0, _, _, _, _, _, _, _, _ => fuelErr
  | fuel + 1, Φ, Γ, cx, τ, ts, pv, binds, body => do
    match binds with
    | [] => trAt fuel Φ Γ cx τ body
    | (i, v) :: rest =>
      let pvt ← varAt (Φ := Φ) (Γ := Γ) pv (Front.tupTy ts)
      let f ← Tm.field ts i pvt
      let x := cx.name v
      let b ← trBinds fuel Φ (Γ.extend x f.ty) (cx.bind v) τ ts pv rest body
      return Tm.letIn x f.tm b

/-- A binder's domain (`Elab.bindOne`): the set, `check`'s type of the binder, and whether
the binder ranges over a type. -/
def binderDom : Nat → (Φ : FnTyEnv) → (Γ : TyEnv) → Cx → SSpan → _root_.Surface.Domain →
    E (STm Φ Γ × CTy × Bool)
  | 0, _, _, _, _, _ => fuelErr
  | fuel + 1, Φ, Γ, cx, psp, dom => do
    let some c := cx.st.patTy.get? (cx.unit, psp.lo, psp.hi)
      | throw "translator: no type for a binder"
    match dom with
    | .in_ e => return (← tr fuel Φ Γ cx e, c, false)
    | .type _ => return (← typeDom fuel Φ Γ cx c, c, true)

/-- A set comprehension (`Elab.elabUnion` and the `setOf` case of `elabE`): the binders
before the last are unrolled over a type's values where these can be written out, and
otherwise `bigUnion` of a comprehension; the last binder is the comprehension's. -/
def trUnion : Nat → (Φ : FnTyEnv) → (Γ : TyEnv) → Cx → (te : Ty) → List SBinder → SExpr →
    Option SExpr → E (Tm Φ Γ (.set te))
  | 0, _, _, _, _, _, _, _ => fuelErr
  | fuel + 1, Φ, Γ, cx, te, binders, value, filter => do
    match binders with
    | [] => throw "translator: a set comprehension without a binder"
    | [.mk pat dom _] =>
      let (d, c, _) ← binderDom fuel Φ Γ cx pat.sp dom
      let τ ← setElem "a comprehension's domain" d.ty
      let (v, lets, cx') ← bindPat fuel cx pat c τ
      let p ← match filter with
        | some f => wrapLets lets (Γ.extend v τ) fun Γ' => trAt fuel Φ Γ' cx' .bool f
        | none => wrapLets lets (Γ.extend v τ) fun _ => pure (Tm.boolLit true)
      return Tm.comp v (← d.at (.set τ) "a comprehension's domain") p
        (← wrapLets lets (Γ.extend v τ) fun Γ' => trAt fuel Φ Γ' cx' te value)
    | .mk pat dom _ :: bs =>
      let (d, c, typed) ← binderDom fuel Φ Γ cx pat.sp dom
      let τ ← setElem "a comprehension's domain" d.ty
      let d ← d.at (.set τ) "a comprehension's domain"
      let (v, lets, cx') ← bindPat fuel cx pat c τ
      -- The inner union, under `v` bound in `Γ'`.
      let inner (Γ' : TyEnv) : E (Tm Φ (Γ'.extend v τ) (.set te)) :=
        wrapLets lets (Γ'.extend v τ) fun Γ'' => trUnion fuel Φ Γ'' cx' te bs value filter
      -- Over the union of the inner sets, one per element.
      let general : E (Tm Φ Γ (.set te)) := do
        return Tm.bigUnion (Tm.comp v d (Tm.boolLit true) (← inner Γ))
      if !(typed || cx.closedValues c) then return ← general
      if typed then
        let elems? : E (List (Tm Φ Γ τ)) := do
          closedElems "a comprehension's outer binder" τ (← tyDom fuel Φ Γ cx c).tm.e
        let .ok elems := elems? | general
        let inner ← inner Γ
        return elems.foldr (fun e acc => Tm.setUnion (Tm.letIn v e inner) acc) (Tm.setEmpty te)
      else
        let dn := cx.name s!"__d"
        let Γd := Γ.extend dn (.set τ)
        let elems? : E (List (Tm Φ Γd τ)) := do
          closedElems "a comprehension's outer binder" τ (← tyDom fuel Φ Γ cx c).tm.e
        let .ok elems := elems? | general
        let inner ← inner Γd
        let dv ← varAt (Φ := Φ) (Γ := Γd) dn (.set τ)
        let u := elems.foldr (fun e acc =>
          Tm.setUnion (Tm.ite (Tm.mem e dv) (Tm.letIn v e inner) (Tm.setEmpty te)) acc) (Tm.setEmpty te)
        return Tm.letIn dn d u

/-- `all` or `exists` over binders, outermost first (`elabQuant`). -/
def trQuant : Nat → (Φ : FnTyEnv) → (Γ : TyEnv) → Cx → Bool → List SBinder → List SStmt → SExpr →
    E (Tm Φ Γ .bool)
  | 0, _, _, _, _, _, _, _ => fuelErr
  | fuel + 1, Φ, Γ, cx, isAll, binders, stmts, tail => do
    match binders with
    | [] => trBlockAt fuel Φ Γ cx .bool stmts tail
    | .mk pat dom _ :: bs =>
      let (d, c, _) ← binderDom fuel Φ Γ cx pat.sp dom
      let t ← setElem "a binder's domain" d.ty
      let d ← d.at (.set t) "a binder's domain"
      let (v, lets, cx') ← bindPat fuel cx pat c t
      let body ← wrapLets lets (Γ.extend v t) fun Γ' => trQuant fuel Φ Γ' cx' isAll bs stmts tail
      return if isAll then Tm.forallIn v d body else Tm.existsIn v d body

/-- A method call: a function of the receiver's struct, inlined, or one of `elab`'s built-in
methods, by the receiver's type. -/
def trMethod : Nat → (Φ : FnTyEnv) → (Γ : TyEnv) → Cx → SExpr → _root_.Surface.Ident → List SArg →
    E (STm Φ Γ)
  | 0, _, _, _, _, _, _ => fuelErr
  | fuel + 1, Φ, Γ, cx, recv, m, args => do
    let r ← tr fuel Φ Γ cx recv
    if let some (.fn key) := cx.st.resAt.get? (cx.unit, m.span.lo, m.span.hi) then
      return ← inlineFn fuel Φ Γ cx key (some r) (some recv) args
    let arg (i : Nat) (τ : Ty) : E (Tm Φ Γ τ) := match args[i]? with
      | some (.mk _ a) => trAt fuel Φ Γ cx τ a
      | none => throw s!"translator: {m.text}: missing argument"
    match r.ty, m.text with
    | .set t, "len" => return ⟨.int, Tm.setCard (← r.at (.set t) "a set")⟩
    | .set t, "is_empty" => return ⟨.bool, Tm.eq (← r.at (.set t) "a set") (Tm.setEmpty t)⟩
    | .set t, "contains" => return ⟨.bool, Tm.mem (← arg 0 t) (← r.at (.set t) "a set")⟩
    | .set t, "subsets" => return ⟨.set (.set t), Tm.powerset (← r.at (.set t) "a set")⟩
    | .set (.set t), "flatten" => return ⟨.set t, Tm.bigUnion (← r.at (.set (.set t)) "a set")⟩
    | .map kt vt, "len" => return ⟨.int, Tm.setCard (Tm.mapDom (← r.at (.map kt vt) "a map"))⟩
    | .map kt vt, "is_empty" => return ⟨.bool, Tm.eq (← r.at (.map kt vt) "a map") (Tm.mapEmpty kt vt)⟩
    | .map kt vt, "keys" => return ⟨.set kt, Tm.mapDom (← r.at (.map kt vt) "a map")⟩
    | .map kt vt, "contains_key" =>
      return ⟨.bool, Tm.mem (← arg 0 kt) (Tm.mapDom (← r.at (.map kt vt) "a map"))⟩
    | .map kt vt, "update" =>
      return ⟨.map kt vt, Tm.mapUpdate (← r.at (.map kt vt) "a map") (← arg 0 kt) (← arg 1 vt)⟩
    | .seq t, "len" => return ⟨.int, Tm.seqLen (← r.at (.seq t) "a sequence")⟩
    | .seq t, "is_empty" =>
      return ⟨.bool, Tm.eq (Tm.seqLen (← r.at (.seq t) "a sequence")) (Tm.intLit 0)⟩
    | .seq t, "head" => return ⟨t, Tm.head (← r.at (.seq t) "a sequence")⟩
    | .seq t, "tail" => return ⟨.seq t, Tm.tail (← r.at (.seq t) "a sequence")⟩
    | .seq t, "push" =>
      return ⟨.seq t, Tm.seqAppend (← r.at (.seq t) "a sequence") (Tm.seqSingle (← arg 0 t))⟩
    | .seq t, "slice" =>
      return ⟨.seq t, Tm.seqSlice (← r.at (.seq t) "a sequence") (← arg 0 .int) (← arg 1 .int)⟩
    | .set .int, "min" => return ⟨.int, ← minMax Φ Γ cx true (← r.at (.set .int) "a set")⟩
    | .set .int, "max" => return ⟨.int, ← minMax Φ Γ cx false (← r.at (.set .int) "a set")⟩
    | .seq t, "elements" =>
      let (a, i) := (cx.name "__a", cx.name "__i")
      let Γa := Γ.extend a (.seq t)
      let Γi := Γa.extend i .int
      let av ← varAt (Φ := Φ) (Γ := Γa) a (.seq t)
      let av' ← varAt (Φ := Φ) (Γ := Γi) a (.seq t)
      let iv ← varAt (Φ := Φ) (Γ := Γi) i .int
      return ⟨.set t, Tm.letIn a (← r.at (.seq t) "a sequence")
        (Tm.comp i (Tm.rangeSet (Tm.intLit 1) (Tm.seqLen av)) (Tm.boolLit true)
          (Tm.seqIdx av' (Tm.sub iv (Tm.intLit 1))))⟩
    | .map kt vt, "remove" =>
      let (x, mv) := (cx.name "__x", cx.name "__m")
      let Γm := Γ.extend mv (.map kt vt)
      let k ← match args with
        | [.mk _ a] => trAt fuel Φ Γm cx kt a
        | _ => throw "translator: remove: wrong number of arguments"
      let m1 ← varAt (Φ := Φ) (Γ := Γm) mv (.map kt vt)
      let m2 ← varAt (Φ := Φ) (Γ := Γm.extend x kt) mv (.map kt vt)
      let xv ← varAt (Φ := Φ) (Γ := Γm.extend x kt) x kt
      return ⟨.map kt vt, Tm.letIn mv (← r.at (.map kt vt) "a map")
        (Tm.mapOf x (Tm.setDiff (Tm.mapDom m1) (setLit kt [k])) (Tm.mapIdx m2 xv))⟩
    | .seq t, "update" =>
      let (q, i) := (cx.name "__q", cx.name "__i")
      let Γq := Γ.extend q (.seq t)
      let Γi := Γq.extend i .int
      let (a0, a1) ← match args with
        | [.mk _ a0, .mk _ a1] => pure (a0, a1)
        | _ => throw "translator: update: wrong number of arguments"
      let iv ← trAt fuel Φ Γq cx .int a0
      let x ← trAt fuel Φ Γi cx t a1
      let qv ← varAt (Φ := Φ) (Γ := Γi) q (.seq t)
      let iv' ← varAt (Φ := Φ) (Γ := Γi) i .int
      return ⟨.seq t, Tm.letIn q (← r.at (.seq t) "a sequence") (Tm.letIn i iv
        (Tm.seqAppend (Tm.seqSlice qv (Tm.intLit 0) iv')
          (Tm.seqAppend (seqLit t [x])
            (Tm.seqSlice qv (Tm.add iv' (Tm.intLit 1)) (Tm.seqLen qv)))))⟩
    | _, name => throw s!"translator: not yet the method {name}"

/-- A call: a function, inlined; a constructor with positional fields; or `Some`. -/
def trCall : Nat → (Φ : FnTyEnv) → (Γ : TyEnv) → Cx → SExpr → List SArg → SSpan → E (STm Φ Γ)
  | 0, _, _, _, _, _, _ => fuelErr
  | fuel + 1, Φ, Γ, cx, callee, args, sp => do
    let .mk (.path p) _ := callee | throw "translator: a call of an expression"
    match cx.st.resAt.get? (cx.unit, p.span.lo, p.span.hi) with
    | some (.fn key) => inlineFn fuel Φ Γ cx key none none args
    | some (.ctor vt i) =>
      let ts ← cx.payloadTys vt
      let some fs := (← cx.ctors vt)[i]? | throw "translator: no such constructor"
      let fts ← fs.mapM cx.lay
      let payload : STm Φ Γ ← match fts with
        | [] => pure ⟨.bool, Tm.boolLit false⟩
        | _ => do pure ⟨Front.tupTy fts, ← trArgs fuel Φ Γ cx fts args⟩
      return ⟨Front.sumTy ts, ← Tm.inject ts i payload⟩
    | _ =>
      match p.segments.map (·.text), args with
      | ["Some"], [.mk _ a] =>
        match ← cx.tyAt sp with
        | .sum l t => return ⟨.sum l t, Tm.inr l (← trAt fuel Φ Γ cx t a)⟩
        | _ => throw "translator: Some not of an Option type"
      | ["maps"], [.mk _ d, .mk _ r] =>
        -- The set of the maps from `d` to `r`.
        let d ← tr fuel Φ Γ cx d
        let r ← tr fuel Φ Γ cx r
        match d.ty, r.ty with
        | .set k, .set v =>
          return ⟨.set (.map k v), Tm.setMaps (← d.at (.set k) "a set") (← r.at (.set v) "a set")⟩
        | _, _ => throw "translator: maps of something that is not two sets"
      | ps, _ => throw s!"translator: not yet the call {"::".intercalate ps}"

/-- A constructor's arguments, as its payload tuple. -/
def trArgs : Nat → (Φ : FnTyEnv) → (Γ : TyEnv) → Cx → (ts : List Ty) → List SArg →
    E (Tm Φ Γ (Front.tupTy ts))
  | 0, _, _, _, _, _ => fuelErr
  | fuel + 1, Φ, Γ, cx, ts, args => do
    if ts.length != args.length then throw "translator: wrong number of fields"
    let xs ← (ts.zip args).mapM fun (t, .mk _ a) => do
      return (⟨t, ← trAt fuel Φ Γ cx t a⟩ : STm Φ Γ)
    if h : xs.map (·.ty) = ts then return Tm.tup ts xs h
    else throw "translator: a payload's types"

/-- A function `key`, inlined (`elab`'s `inlineE`): `self` bound if it is not a variable, then
each argument, in order, then its body under its own locals. -/
def inlineFn : Nat → (Φ : FnTyEnv) → (Γ : TyEnv) → Cx → String → Option (STm Φ Γ) →
    Option SExpr → List SArg →
    E (STm Φ Γ)
  | 0, _, _, _, _, _, _, _ => fuelErr
  | fuel + 1, Φ, Γ, cx, key, self, recv, args => do
    let some (f, u) := cx.st.fnDefs.get? key | throw s!"translator: no function {key}"
    if f.kind == .action then throw s!"translator: the action {f.name.text} called in an expression"
    let fname := f.name.text
    let some (.fn params ret) := cx.st.callables.get? key | throw s!"translator: {key} is no function"
    let ptys ← params.mapM cx.lay
    let ret ← cx.lay ret
    -- The arguments as one tuple, evaluated where the call is (`Elab.inlineE`'s `packed`).
    let packed (Φ' : FnTyEnv) (self : Option (STm Φ' Γ)) : E ((a : Ty) × Tm Φ' Γ a) := do
      let pts := match f.selfParam with | some _ => ptys.drop 1 | none => ptys
      let vs ← (pts.zip args).mapM fun (t, .mk _ a) => do return (⟨t, ← trAt fuel Φ' Γ cx t a⟩ : STm Φ' Γ)
      if pts.length != args.length then throw "translator: wrong number of arguments"
      let vs ← match f.selfParam, self with
        | some _, some r => pure (r :: vs)
        | some _, none => throw s!"translator: {fname} needs a receiver"
        | none, _ => pure vs
      let ts := vs.map (·.ty)
      return ⟨Front.tupTy ts, ← tupOf ts vs⟩
    -- A method of a used file's struct is inlined as that file's (`Elab`'s `modStruct`
    -- case): with no function around it, and only without arguments and to `Bool` or `Int`.
    let foreign := f.selfParam.isSome && u != cx.unit
    if foreign && (!args.isEmpty || !(ret == .bool || ret == .int)) then
      throw s!"translator: {fname}: a method of a used file with arguments or a compound result"
    let (stack, recs) := if foreign then ([], []) else (cx.stack, cx.recs)
    if let some (a, r) := recs.lookup fname then
      let ⟨a', arg⟩ ← packed Φ self
      if a' != a then throw s!"translator: the call of {fname} at another type"
      return ⟨r, ← Tm.call fname arg r⟩
    let callee : Cx := { st := cx.st, unit := u, fn := fname, stack := fname :: stack, recs }
    -- Inlined, unless `fname` is being inlined around this call (`Elab.calleeCx`); then a
    -- `letRec` here, which the outer inlining holds once.
    let once : E (STm Φ Γ) := do
      if stack.contains fname then throw (recErr fname)
      match f.selfParam, self, ptys with
      | some _, some r, _ :: pts =>
        match r.tm.e with
        | .var v => bindParams fuel Φ Γ cx { callee with self := some v } f.params pts args f.body
        | _ =>
          let sv := callee.name "self"
          let b ← bindParams fuel Φ (Γ.extend sv r.ty) cx { callee with self := some sv } f.params
            pts args f.body
          return ⟨b.ty, Tm.letIn sv r.tm b.tm⟩
      | none, none, pts => bindParams fuel Φ Γ cx callee f.params pts args f.body
      | _, _, _ => throw s!"translator: {fname}: self and the receiver do not match"
    match once with
    | .ok r => return r
    | .error e =>
      if e != recErr fname then throw e
      -- A recursive call: `letRec` of the function's body, which takes one tuple and names
      -- its components as `self` and the parameters, around this call.
      let a := Front.tupTy ptys
      let Φ' := Φ.extend fname a ret
      -- The receiver again, where `fname` is in scope.
      let self' : Option (STm Φ' Γ) ← match recv with
        | some e => some <$> tr fuel Φ' Γ cx e
        | none => pure none
      let ⟨a', arg⟩ ← packed Φ' self'
      if h : a' = a then
        let xa := callee.name "__args"
        let names : List (Var × Option String) :=
          (match f.selfParam with | some _ => [(callee.name "self", none)] | none => []) ++
          f.params.map fun (.mk p _ _) => (callee.name p.text, some p.text)
        let own : Cx := { callee with recs := (fname, a, ret) :: recs,
                                      self := f.selfParam.map fun _ => callee.name "self" }
        let body ← unpack fuel Φ' (Γ.extend xa a) own ptys xa names 0 ret f.body
        return ⟨ret, Tm.letRec fname xa body (← Tm.call fname (h ▸ arg) ret)⟩
      else throw s!"translator: {fname}'s arguments"

/-- A recursive function's body under its parameters, each a component of the argument
tuple `xa` (`Elab.inlineE`'s `unpack`). -/
def unpack : Nat → (Φ : FnTyEnv) → (Γ : TyEnv) → Cx → (ts : List Ty) → Var →
    List (Var × Option String) → Nat → (ret : Ty) → SBlock → E (Tm Φ Γ ret)
  | 0, _, _, _, _, _, _, _, _, _ => fuelErr
  | fuel + 1, Φ, Γ, cx, ts, xa, names, i, ret, body => do
    match names with
    | [] =>
      let .mk stmts tail _ := body
      trBlockAt fuel Φ Γ cx ret stmts tail
    | (y, src) :: rest =>
      let f ← Tm.field ts i (← varAt (Φ := Φ) (Γ := Γ) xa (Front.tupTy ts))
      let cx' := match src with | some p => cx.bindVar p y | none => cx
      let b ← unpack fuel Φ (Γ.extend y f.ty) cx' ts xa rest (i + 1) ret body
      return Tm.letIn y f.tm b

/-- Parameters bound to arguments in order, each argument translated where the call is
(`cx`'s locals; the typing context has the parameters bound so far, as the term does), then
the body under the callee's locals. -/
def bindParams : Nat → (Φ : FnTyEnv) → (Γ : TyEnv) → Cx → Cx → List _root_.Surface.Param →
    List Ty → List SArg → SBlock → E (STm Φ Γ)
  | 0, _, _, _, _, _, _, _, _ => fuelErr
  | fuel + 1, Φ, Γ, cx, callee, params, ptys, args, body => do
    match params, ptys, args with
    | [], [], [] =>
      let .mk stmts tail _ := body
      trBlock fuel Φ Γ callee stmts tail
    | .mk p _ _ :: ps, t :: ts, .mk _ a :: as =>
      let v ← trAt fuel Φ Γ cx t a
      let x := callee.name p.text
      let b ← bindParams fuel Φ (Γ.extend x t) cx (callee.bind p.text) ps ts as body
      return ⟨b.ty, Tm.letIn x v b.tm⟩
    | _, _, _ => throw "translator: wrong number of arguments"
end

end Pipeline.Surface.Tr
