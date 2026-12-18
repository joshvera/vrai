import Pipeline.Surface.Tr.Pattern

/-!
# The translator's expressions and steps (F0019 S4e)

`tr` translates an expression of `check`'s tree into a `Tm`, a Typed TLA term with its typing,
in `elab`'s encoding (`Pipeline/Surface/Elab.lean`, `elabE`): the same terms, so that the two
can be compared term by term (`pipeline trdiff`). It reads the type `check` gives each node
(`St.tyAt`) and what each name resolves to (`St.resAt`) instead of resolving and inferring
on its own.

`trA` translates a step into an action (`Elab.elabA`, `elabBlockA`, `elabAny`, `inlineA`,
`elabLetCall`), built by an `Alg`: as a `Ta`, a Typed TLA action with its typing
(`HasActionTypeM`), or as the predicate that it has a step (`enabled`). A choice is `oneOf`, a
guard `req`, a branch of `any` or of an `if` an `any` branch, and the value of a step goes to
the step's `Out`. An action called inside a step is inlined, and its value goes on with the
rest of the caller's block: the rest is translated again at each step of the callee, in that
step's typing context. Expressions and steps are one mutual block because `enabled(a)` is an
expression over the step `a`.

What it does not translate yet it refuses with `translator: not yet ..`. In the effect form
(`Tr/Fx.lean`) a call of a bound handler's action from outside the handler, in a `let`, is an
operation (`Alg.op`), and a handle is a Boolean (`St.opaqueTys`).

Beyond `elab` (F0019 S4d), each compared with spock's IR by `pipeline trirdiff`: `random`
(a choice), a `match` as a step on a value that is not a variant or with nested patterns
(`trArmsSeqA`), and `steps_to`.
-/

namespace Pipeline.Surface.Tr

open TypedTLA
open Pipeline.Surface.Front (CTy)

/-- Where a step's value goes (`Elab.Out`): what it becomes. -/
structure Out (Φ : FnTyEnv) (F : TyEnv → Type) where
  k : (Γ : TyEnv) → STm Φ Γ → E (F Γ)

/-- The next state itself, of type `τ`. -/
def Out.top {Φ} (τ : Ty) : Out Φ (fun Γ => Ta Φ Γ τ) := ⟨fun _ v => do return Ta.ret (← v.at τ "a step's value")⟩

/-- Whether there is a step: its value is evaluated (`Elab.enabledOf`'s `ret`). -/
def Out.enabled {Φ} : Out Φ (fun Γ => Tm Φ Γ .bool) :=
  ⟨fun _ v => pure (Tm.letIn "_" v.tm (Tm.boolLit true))⟩

/-- `Elab.letsF`: a pattern's bindings around an action built under them. -/
def wrapLetsA {Φ} {F : TyEnv → Type} (alg : Alg Φ F) : List (PLet Φ) → (Γ : TyEnv) →
    ((Γ' : TyEnv) → E (F Γ')) → E (F Γ)
  | [], Γ, body => body Γ
  | l :: ls, Γ, body => do
    return alg.letAct l.x (← l.v Γ) (← wrapLetsA alg ls (Γ.extend l.x l.ty) body)

/-- In the effect form a handle is not the handler's state: a field or a function of a handler
read outside its own actions is refused (`Elab.readsHandler`). -/
def readsHandler (cx : Cx) : CTy → E Unit
  | .def_ id => if cx.st.opaqueTys.contains id then
      throw s!"translator: {cx.fn} reads the handler's state" else pure ()
  | _ => pure ()

/-- The action that `key` names, with its parameter and result types in `check`'s terms. -/
def actionOf (cx : Cx) (key : String) :
    E (_root_.Surface.FnItem × Nat × List CTy × CTy) := do
  let some (f, u) := cx.st.fnDefs.get? key | throw s!"translator: no action {key}"
  let some (.action params ret) := cx.st.callables.get? key
    | throw s!"translator: {key} is not an action"
  return (f, u, params, ret)

/-- The action a call in a `let` names, if the value is one (`Elab.elabLetCall`). -/
def calledAction (cx : Cx) (v : SExpr) : Option (String × Option SExpr × List SArg) :=
  let action (key : String) : Bool := match cx.st.fnDefs.get? key with
    | some (f, _) => f.kind == .action
    | none => false
  match v with
  | .mk (.method recv m args) _ => match cx.resAtRec cx.unit m.span with
    | some (.fn key) => if action key then some (key, some recv, args) else none
    | _ => none
  | .mk (.call (.mk (.path p) _) args) _ | .mk (.call (.mk (.genericPath p _ (some _)) _) args) _ =>
    match cx.resAtRec cx.unit p.span with
    | some (.fn key) => if action key then some (key, none, args) else none
    | _ => none
  | _ => none

/-- `x in maps(d, r)`, a binder that `any` reads as `let x = one_of(maps(d, r))`. -/
def mapsBinder : SBinder → Option (String × SExpr × SExpr)
  | .mk (.mk (.path ⟨[x], _⟩) _)
      (.in_ (.mk (.call (.mk (.path ⟨[maps], _⟩) _) [.mk _ d, .mk _ r]) _)) _ =>
    if maps.text == "maps" then some (x.text, d, r) else none
  | _ => none

/-- Whether a receiver is the state: `self` or a local (`Elab.elabA`'s `state`). -/
def stateRecv (cx : Cx) : SExpr → Bool
  | .mk .selfValue _ => cx.self.isSome
  | .mk (.path ⟨[x], _⟩) _ => (cx.locals.lookup x.text).isSome
  | _ => false

/-- The fixed-width integer type (`u8..u64`, `i8..i64`) `check` gives the node at `sp`, if it
gives one. -/
def bvAt (cx : Cx) (sp : SSpan) : Option (Signedness × IntWidth) :=
  match cx.tyAtRec cx.unit sp >>= Front.lay cx.st Front.layDepth with
  | some (.bv s w) => some (s, w)
  | _ => none

/-- The fixed-width type a cast names (`u8` of `to_u8`). -/
def castTy (name : String) : Option (Signedness × IntWidth) := do
  let s ← match name.front with
    | 'u' => some Signedness.unsigned | 'i' => some .signed | _ => none
  let w ← match (name.drop 1).toString with
    | "8" => some IntWidth.w8 | "16" => some .w16 | "32" => some .w32 | "64" => some .w64
    | _ => none
  return (s, w)

/-- spock's checked casts (`to_u8` of an integer or a fixed-width integer, `to_int` of a
fixed-width integer), if `name` is one that applies to `r`. -/
def castMethod {Φ : FnTyEnv} {Γ : TyEnv} (r : STm Φ Γ) (name : String) : Option (STm Φ Γ) :=
  match r with
  | ⟨.int, t⟩ => (castTy (name.drop 3).toString).bind fun (s, w) =>
    if name.startsWith "to_" then some ⟨.bv s w, Tm.bvCastInt s w t⟩ else none
  | ⟨.bv s' w', t⟩ =>
    if name == "to_int" then some ⟨.int, Tm.bvToInt t⟩
    else (castTy (name.drop 3).toString).bind fun (s, w) =>
      if name.startsWith "to_" then some ⟨.bv s w, Tm.bvCastBv s w t⟩ else none
  | _ => none

/-- A leading sign on a suffixed literal belongs to the literal. Check the
signed value at its own width before any enclosing unary operation. -/
def bvLitValue (s : Signedness) (w : IntWidth) (raw : String) : E Int := do
  let (neg, body) := if raw.startsWith "-" then (true, raw.drop 1) else (false, raw)
  let digits := (body.takeWhile fun c => c.isDigit || c == '_').toString
  if digits.startsWith "_" || digits.endsWith "_" || digits.contains "__" then
    throw s!"translator: invalid digit separator in {raw}"
  let some n := (digits.replace "_" "").toNat? | throw s!"translator: the literal {raw}"
  unless castTy (body.dropWhile (fun c => c.isDigit || c == '_')).toString = some (s, w) do
    throw s!"translator: fixed-width literal type mismatch: {raw}"
  let value := if neg then -Int.ofNat n else Int.ofNat n
  unless inBvBounds s w value do throw s!"translator: fixed-width literal out of range: {raw}"
  return value

/-- An unsuffixed magnitude is an Int. Its sign is applied before checking the
destination width, so `-128` is a valid i8 even though `128` is not. -/
def bvLitAt {Φ Γ} (s : Signedness) (w : IntWidth) (n : Int) (neg := false) : E (STm Φ Γ) := do
  unless inI64b n do throw s!"translator: Int literal out of range: {n}"
  return ⟨.bv s w, ← checkedBvLit s w (if neg then -n else n)⟩

/-- Count a range without building it. Compare before the checked subtraction: even
`MAX..MIN` is empty. Never form the predecessor of an exclusive upper bound. -/
def rangeLen {Φ Γ} (lo hi : Tm Φ Γ .int) (inclusive : Bool) : E (Tm Φ Γ .int) := do
  let x := "__bounds"
  let t := Ty.pair .int .int
  let v ← varAt (Φ := Φ) (Γ := Γ.extend x t) x t
  let l := Tm.fst v
  let h := Tm.snd v
  let d := Tm.sub h l
  return Tm.letIn x (Tm.pair lo hi)
    (Tm.ite (Tm.lt h l) (Tm.intLit 0) (if inclusive then Tm.add d (Tm.intLit 1) else d))

/-- Like spock's membership test, evaluate the element and both bounds once, before
short-circuiting the comparisons. In particular an erroneous upper bound still errs. -/
def rangeMem {Φ Γ} (a lo hi : Tm Φ Γ .int) (inclusive : Bool) : E (Tm Φ Γ .bool) := do
  -- Keep the literal normal form of rangeExcl and the proved IR lift.
  let (hi, inclusive) := match inclusive, hi.e with
    | false, .intLit k =>
      if inI64b k && inI64b (k - 1) then (Tm.intLit (k - 1), true) else (hi, false)
    | _, _ => (hi, inclusive)
  let x := "__range"
  let t := Ty.pair .int (.pair .int .int)
  let v ← varAt (Φ := Φ) (Γ := Γ.extend x t) x t
  let n := Tm.fst v
  let l := Tm.fst (Tm.snd v)
  let h := Tm.snd (Tm.snd v)
  return Tm.letIn x (Tm.pair a (Tm.pair lo hi))
    (Tm.and (Tm.le l n) (if inclusive then Tm.le n h else Tm.lt n h))

/-- The scrutinee scopes over the arms in both action match translations.
A dollar sign cannot occur in a source identifier, including a let named `__s`. -/
def Cx.matchVar (cx : Cx) : Var := cx.name "$s"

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

/-- The tag of a successful injection, looking through payload bindings. -/
private def isLeftTag : TypedTLA.Expr → Option Bool
  | .inl _ => some true
  | .inr _ => some false
  | .letIn _ _ body => isLeftTag body
  | _ => none

/-- If the keys both evaluate, can we tell their values apart? In particular,
an inlined match on the first key can swap the two tags. Check both the
actual argument and the scrutinee before using that fact. -/
private def keysApart : TypedTLA.Expr → TypedTLA.Expr → Bool
  | .intLit a, .intLit b => a != b
  | .atomLit a, .atomLit b => a != b
  | .boolLit a, .boolLit b => a != b
  | .inl _, .inr _ | .inr _, .inl _ => true
  | .var a, .letIn x (.var b) (.matchSum (.var y) _ l _ r) =>
    a == b && x == y && isLeftTag l == some false && isLeftTag r == some true
  | _, _ => false

/-- Keep the direct update spine used by the lowering check when the translated
keys are visibly distinct. Anything else needs the runtime domain test. -/
private def freshLiteralKey (key : TypedTLA.Expr) : TypedTLA.Expr → Bool
  | .mapEmpty => true
  | .mapUpdate prev k _ => keysApart k key && freshLiteralKey key prev
  | _ => false

-- One command for the whole block: its match compilation outgrows the default budget.
set_option maxHeartbeats 1000000 in
mutual

/-- An expression, translated. -/
def tr : Nat → (Φ : FnTyEnv) → (Γ : TyEnv) → Cx → SExpr → E (STm Φ Γ)
  | 0, _, _, _, _ => fuelErr
  | fuel + 1, Φ, Γ, cx, .mk k sp => do
    -- A value spock coerces to the type it meets (`coerce_expr`): where an `Int` it carries
    -- meets a `Nat`, `ToNat` (RFD0018), here `toNat` or `natMeet`.
    let here := (cx.unit, sp.lo, sp.hi)
    if let some w := cx.wantAtRec cx.unit sp then
      if cx.met != some here then
        let some src := cx.tyAtRec cx.unit sp | throw "translator: no type where a value is coerced"
        let r ← tr fuel Φ Γ { cx with met := some here } (.mk k sp)
        if w == .nat then
          return ⟨.int, ← toNat (cx.temp "n") (← r.tm.at? .int "an Int meeting a Nat")⟩
        return ← natMeet cx src w r
    match k with
    | .bool b => return ⟨.bool, Tm.boolLit b⟩
    | .int n =>
      if let some (s, w) := bvAt cx sp then bvLitAt s w n
      else return ⟨.int, Tm.intLit n⟩
    | .bitVec raw =>
      let some (s, w) := bvAt cx sp | throw s!"translator: the literal {raw}"
      return ⟨.bv s w, Tm.bvLit s w (← bvLitValue s w raw)⟩
    | .selfValue => match cx.self with
      | some v => Tm.var v
      | none => throw "translator: self outside a method"
    | .path p | .genericPath p _ (some _) => trPath fuel Φ Γ cx p.span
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
    | .unary .neg a =>
      if let some (s, w) := bvAt cx sp then
        match a with
        | .mk (.int n) _ => return ← bvLitAt s w n true
        | .mk (.bitVec raw) _ =>
          let n ← bvLitValue s w raw
          if inBvBounds s w (-n) then return ⟨.bv s w, Tm.bvLit s w (-n)⟩
          return ⟨.bv s w, Tm.bvArith .checked .sub (Tm.bvLit s w 0) (Tm.bvLit s w n)⟩
        | _ =>
          return ⟨.bv s w, Tm.bvArith .checked .sub (Tm.bvLit s w 0) (← trAt fuel Φ Γ cx (.bv s w) a)⟩
      match a with
      | .mk (.int n) _ => return ⟨.int, negIntLit n⟩
      | _ => return ⟨.int, Tm.sub (Tm.intLit 0) (← trAt fuel Φ Γ cx .int a)⟩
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
      let c ← cx.checkTy base.sp
      readsHandler cx c
      let fs ← cx.structFields c
      let ts ← fs.mapM fun fd => cx.lay fd.ty
      match fs.findIdx? (·.name == f.text) with
      | some i => Tm.field ts i (← trAt fuel Φ Γ cx (Front.tupTy ts) base)
      | none =>
        -- A derived field (F0012) is the struct's method of that name, without arguments.
        let some key := cx.derivedKey c f.text | throw s!"translator: no field {f.text}"
        inlineFn fuel Φ Γ cx key (some (← tr fuel Φ Γ cx base)) (some base) []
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
      let scope := cx.quantVar x.text
      let v := scope.name x.text
      let p ← trBlockAt fuel Φ (Γ.extend v τ) (scope.bind x.text) .bool stmts tail
      return ⟨τ, Tm.choose v (← d.at (.set τ) "a choose's domain") p⟩
    | .quant .sum [.mk (.mk (.path ⟨[x], _⟩) psp) dom _] (.mk stmts tail _) =>
      -- `elab`'s sum: from 0, one summand at a time in the order of the set's values.
      let (d, _, _) ← binderDom fuel Φ Γ cx psp dom
      let τ ← setElem "a sum's domain" d.ty
      let scope := cx.quantVar x.text
      let v := scope.name x.text
      match (closedElems "sum" τ d.tm.e : E (List (Tm Φ Γ τ))) with
      | .ok elems =>
        let body ← trBlockAt fuel Φ (Γ.extend v τ) (scope.bind x.text) .int stmts tail
        return ⟨.int, elems.foldl (fun acc c => Tm.add acc (Tm.letIn v c body)) (Tm.intLit 0)⟩
      | .error _ =>
        -- A set known only when evaluated: the same left fold in the order of the set's
        -- values, as a recursion on (sum so far, values left),
        -- `f((a, s)) = if s = {} then a else LET x = CHOOSE x ∈ s : TRUE IN f((a + e, s \ {x}))`.
        let f := cx.temp "sum"
        let a := cx.temp "sa"
        let argT : Ty := .pair .int (.set τ)
        let Φ' := Φ.extend f argT .int
        let Γa := Γ.extend a argT
        let Γv := Γa.extend v τ
        let av ← varAt (Φ := Φ') (Γ := Γa) a argT
        let av' ← varAt (Φ := Φ') (Γ := Γv) a argT
        let xv ← varAt (Φ := Φ') (Γ := Γv) v τ
        let body ← trBlockAt fuel Φ' Γv (scope.deeper.bind x.text) .int stmts tail
        let rest := Tm.setDiff (Tm.snd av') (Tm.setInsert xv (Tm.setEmpty τ))
        let again ← Tm.call f (Tm.pair (Tm.add (Tm.fst av') body) rest) .int
        let pick := Tm.choose (cx.name "__c") (Tm.snd av) (Tm.boolLit true)
        let step := Tm.ite (Tm.eq (Tm.snd av) (Tm.setEmpty τ)) (Tm.fst av) (Tm.letIn v pick again)
        let (d', _, _) ← binderDom fuel Φ' Γ cx.deeper psp dom
        let start ← Tm.call f (Tm.pair (Tm.intLit 0) (← d'.at (.set τ) "a sum's domain")) .int
        return ⟨.int, Tm.letRec f a step start⟩
    | .guardedMatch scrut arms =>
      let τ ← cx.tyAt sp
      let c ← cx.checkTy scrut.sp
      let s ← tr fuel Φ Γ cx scrut
      let sv := cx.temp "ms"
      let b ← trGuarded fuel Φ (Γ.extend sv s.ty) cx.deeper τ c s.ty (fun _ => varAt sv s.ty) arms
      return ⟨τ, Tm.letIn sv s.tm b⟩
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
        trArms fuel Φ Γ cx τ (cx.name "$m") (cx.name "$p") arms cs s
      tryTranslation flat (fun r => pure ⟨τ, r⟩) fun _ => do
        let sv := cx.temp "ms"
        let b ← trArmsSeq fuel Φ (Γ.extend sv s.ty) cx.deeper τ c s.ty (fun _ => varAt sv s.ty) arms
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
    | .seqOf value binders filter =>
      let .seq te ← cx.tyAt sp | throw "translator: a sequence comprehension not of a sequence type"
      return ⟨.seq te, ← trSeqOf fuel Φ Γ cx te value binders filter (fun _ => pure (Tm.seqEmpty te))⟩
    | .setOf value binders filter =>
      match ← cx.tyAt sp with
      | .set te => return ⟨.set te, ← trUnion fuel Φ Γ cx te binders value filter⟩
      | _ => throw "translator: a set comprehension not of a set type"
    | k => throw s!"translator: not yet {kindName k}"

/-- An expression at a type. -/
def trAt : Nat → (Φ : FnTyEnv) → (Γ : TyEnv) → Cx → (τ : Ty) → SExpr → E (Tm Φ Γ τ)
  | 0, _, _, _, _, _ => fuelErr
  | fuel + 1, Φ, Γ, cx, τ, e => do
    -- An unsuffixed literal takes the fixed-width type expected where it stands (spock's
    -- `untyped_literal`, `literal_set`), whichever side `check` met it on.
    let lit : STm Φ Γ ← match τ, e with
      | .bv s w, .mk (.int n) _ => bvLitAt s w n
      | .bv s w, .mk (.unary .neg (.mk (.int n) _)) _ => bvLitAt s w n true
      | .set (.bv s w), .mk (.set es) _ =>
        if es.isEmpty then tr fuel Φ Γ cx e
        else pure ⟨.set (.bv s w), setLit (.bv s w) (← trListAt fuel Φ Γ cx (.bv s w) es)⟩
      | _, _ => tr fuel Φ Γ cx e
    lit.at τ "an expression"

/-- An expression where it meets a declared type `c`, at the type's layout `τ` (S4d): where
`c` is `Nat`, spock's checked conversion (`toNat`, RFD0018) of the expression. -/
def trDest : Nat → (Φ : FnTyEnv) → (Γ : TyEnv) → Cx → CTy → (τ : Ty) → SExpr → E (Tm Φ Γ τ)
  | 0, _, _, _, _, _, _ => fuelErr
  | fuel + 1, Φ, Γ, cx, c, τ, e => do
    -- Where `check` recorded the coercion, `tr` applies it.
    if (cx.wantAtRec cx.unit e.sp).isSome then return ← trAt fuel Φ Γ cx τ e
    if natNested c then
      -- `Nat` inside (`coerce_expr`): the value, erring where a part meeting a `Nat` is negative.
      let some src := cx.tyAtRec cx.unit e.sp | natNestedErr
      return ← (← natMeet cx src c ⟨τ, ← trAt fuel Φ Γ cx τ e⟩).tm.at? τ "a value with Nat inside"
    if !(← natDest c) then return ← trAt fuel Φ Γ cx τ e
    (← toNat (cx.temp "n") (← trAt fuel Φ Γ cx .int e)).at? τ "a Nat"

def trList : Nat → (Φ : FnTyEnv) → (Γ : TyEnv) → Cx → List SExpr → E (List (STm Φ Γ))
  | 0, _, _, _, _ => fuelErr
  | _ + 1, _, _, _, [] => pure []
  | fuel + 1, Φ, Γ, cx, e :: es => do return (← tr fuel Φ Γ cx e) :: (← trList fuel Φ Γ cx es)

def trListAt : Nat → (Φ : FnTyEnv) → (Γ : TyEnv) → Cx → (τ : Ty) → List SExpr → E (List (Tm Φ Γ τ))
  | 0, _, _, _, _, _ => fuelErr
  | _ + 1, _, _, _, _, [] => pure []
  | fuel + 1, Φ, Γ, cx, τ, e :: es => do
    return (← trAt fuel Φ Γ cx τ e) :: (← trListAt fuel Φ Γ cx τ es)

/-- A literal evaluates each key once and fails on a duplicate before evaluating
its value. Bind the partial map with the key so the guard never copies the prefix. -/
def trEntries : Nat → (Φ : FnTyEnv) → (Γ : TyEnv) → Cx → (kt vt : Ty) → List (SExpr × SExpr) →
    Tm Φ Γ (.map kt vt) → E (Tm Φ Γ (.map kt vt))
  | 0, _, _, _, _, _, _, _ => fuelErr
  | _ + 1, _, _, _, _, _, [], m => pure m
  | fuel + 1, Φ, Γ, cx, kt, vt, (k, v) :: rest, m => do
    let key ← trAt fuel Φ Γ cx kt k
    let next ← if freshLiteralKey key.e m.e then do
      pure (Tm.mapUpdate m key (← trAt fuel Φ Γ cx vt v))
    else do
      let x := cx.temp "entry"
      let ty := Ty.pair (.map kt vt) kt
      let p ← varAt (Φ := Φ) (Γ := Γ.extend x ty) x ty
      let acc := Tm.fst p
      let idx := Tm.snd p
      let value ← trAt fuel Φ (Γ.extend x ty) cx.deeper vt v
      pure (Tm.letIn x (Tm.pair m key)
        (Tm.ite (Tm.mem idx (Tm.mapDom acc)) (Tm.unreachable (.map kt vt))
          (Tm.mapUpdate acc idx value)))
    trEntries fuel Φ Γ cx kt vt rest next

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
      -- spock refuses a constant whose value reads it, through a function or not (S4d).
      if cx.consts.contains key then throw s!"translator: the constant {key} needs itself"
      -- A constant's value, where it is used, with its own unit's names and no locals.
      let τ ← cx.tyAt sp
      let own : Cx := { cx with unit := d.valueUnit, locals := [], self := none
                                consts := key :: cx.consts }
      return ⟨τ, ← trDest fuel Φ Γ own (← cx.checkTy sp) τ v⟩
    | .atom tid i => return ⟨.atom, Tm.atomLit (cx.atomBase tid + i)⟩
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
    -- Fixed-width integers: spock's `bitvec::binary`, checked arithmetic. An unsuffixed
    -- literal on one side takes the other side's type.
    if let some (s, w) := bvAt cx l.sp <|> bvAt cx r.sp then
      let bvs : E (Tm Φ Γ (.bv s w) × Tm Φ Γ (.bv s w)) := do
        return (← trAt fuel Φ Γ cx (.bv s w) l, ← trAt fuel Φ Γ cx (.bv s w) r)
      let arith (o : BvArithOp) : E (STm Φ Γ) := do
        let (a, b) ← bvs; return ⟨.bv s w, Tm.bvArith .checked o a b⟩
      let bits (o : BvBitOp) : E (STm Φ Γ) := do
        let (a, b) ← bvs; return ⟨.bv s w, Tm.bvBitwise o a b⟩
      match op with
      | .add => return ← arith .add
      | .sub => return ← arith .sub
      | .mul => return ← arith .mul
      | .div => let (a, b) ← bvs; return ⟨.bv s w, Tm.bvDivRem false a b⟩
      | .rem => let (a, b) ← bvs; return ⟨.bv s w, Tm.bvDivRem true a b⟩
      | .intersect => return ← bits .band
      | .union => return ← bits .bor
      | .xor => return ← bits .bxor
      | .shl => return ← bits .shl
      | .shr => return ← bits .shr
      | .lt => let (a, b) ← bvs; return ⟨.bool, Tm.bvCmp true a b⟩
      | .le => let (a, b) ← bvs; return ⟨.bool, Tm.bvCmp false a b⟩
      | .gt => let (a, b) ← bvs; return ⟨.bool, Tm.bvCmp true b a⟩
      | .ge => let (a, b) ← bvs; return ⟨.bool, Tm.bvCmp false b a⟩
      | .eq | .ne =>
        let (a, b) ← bvs
        return ⟨.bool, if op == .eq then Tm.eq a b else Tm.not (Tm.eq a b)⟩
      | .in_ =>
        return ⟨.bool, Tm.mem (← trAt fuel Φ Γ cx (.bv s w) l) (← trAt fuel Φ Γ cx (.set (.bv s w)) r)⟩
      | _ => pure ()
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
      if let .mk (.range lo hi inclusive) _ := r then
        return ⟨.bool, ← rangeMem (← trAt fuel Φ Γ cx .int l)
          (← trAt fuel Φ Γ cx .int lo) (← trAt fuel Φ Γ cx .int hi) inclusive⟩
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

/-- A Result function's try-lets. The continuation runs only for Ok. For Err,
reinject the very same error at the return type, whose Ok type may differ. -/
def trResultBlock : Nat → (Φ : FnTyEnv) → (Γ : TyEnv) → Cx → List SStmt → SExpr → E (STm Φ Γ)
  | 0, _, _, _, _, _ => fuelErr
  | fuel + 1, Φ, Γ, cx, stmts, tail => do
    match stmts with
    | .let_ (.mk (.path ⟨[x], _⟩) _) none (.mk (.try_ inner) _) _ :: rest =>
      let v ← tr fuel Φ Γ cx inner
      let .sum ok failure := v.ty | throw "translator: expected Result before `?`"
      let name := cx.name x.text
      let b ← trResultBlock fuel Φ (Γ.extend name ok) (cx.bind x.text) rest tail
      let .sum out _ := b.ty | throw "translator: expected Result after `?`"
      let y := cx.temp "err"
      let e ← varAt (Φ := Φ) (Γ := Γ.extend y failure) y failure
      return ⟨.sum out failure, Tm.matchSum (← v.at (.sum ok failure) "a Result") name
        (← b.at (.sum out failure) "a Result continuation") y (Tm.inr out e)⟩
    | .let_ (.mk (.path ⟨[x], _⟩) _) ann v _ :: rest =>
      let v ← trLetValue fuel Φ Γ cx ann v
      let b ← trResultBlock fuel Φ (Γ.extend (cx.name x.text) v.ty) (cx.bind x.text) rest tail
      return ⟨b.ty, Tm.letIn (cx.name x.text) v.tm b.tm⟩
    | .let_ pat ann v _ :: rest =>
      let tmp := cx.temp "l"
      let c ← cx.checkTy v.sp
      let v ← trLetValue fuel Φ Γ cx ann v
      let r ← matchPat .binding fuel cx.deeper pat c v.ty (fun _ => varAt tmp v.ty)
      if !r.isTrue then throw "translator: a let with a pattern that may not match"
      let τ ← cx.tyAt tail.sp
      let b ← wrapLets r.lets (Γ.extend tmp v.ty) fun Γ' => do
        (← trResultBlock fuel Φ Γ' r.cx rest tail).at τ "a Result continuation"
      return ⟨τ, Tm.letIn tmp v.tm b⟩
    | _ => trBlock fuel Φ Γ cx stmts tail

/-- A block of an expression: `let`s, then the tail. -/
def trBlock : Nat → (Φ : FnTyEnv) → (Γ : TyEnv) → Cx → List SStmt → SExpr → E (STm Φ Γ)
  | 0, _, _, _, _, _ => fuelErr
  | fuel + 1, Φ, Γ, cx, stmts, tail => do
    match stmts with
    | [] => tr fuel Φ Γ cx tail
    | .let_ (.mk (.path ⟨[x], _⟩) _) ann v _ :: rest =>
      let v ← trLetValue fuel Φ Γ cx ann v
      let x := x.text
      let b ← trBlock fuel Φ (Γ.extend (cx.name x) v.ty) (cx.bind x) rest tail
      return ⟨b.ty, Tm.letIn (cx.name x) v.tm b.tm⟩
    | .let_ pat ann v _ :: rest =>
      let tmp := cx.temp "l"
      let c ← cx.checkTy v.sp
      let v ← trLetValue fuel Φ Γ cx ann v
      let r ← matchPat .binding fuel cx.deeper pat c v.ty (fun _ => varAt tmp v.ty)
      if !r.isTrue then throw "translator: a let with a pattern that may not match"
      let τ ← cx.tyAt tail.sp
      let b ← wrapLets r.lets (Γ.extend tmp v.ty) fun Γ' => trBlockAt fuel Φ Γ' r.cx τ rest tail
      return ⟨τ, Tm.letIn tmp v.tm b⟩
    | _ :: _ => throw "translator: require in a function"

/-- A `let`'s value: where the `let` is annotated, the value meets the annotation's type. -/
def trLetValue : Nat → (Φ : FnTyEnv) → (Γ : TyEnv) → Cx → Option _root_.Surface.TypeExpr → SExpr →
    E (STm Φ Γ)
  | 0, _, _, _, _, _ => fuelErr
  | fuel + 1, Φ, Γ, cx, ann, v => do
    let some te := ann | tr fuel Φ Γ cx v
    let c ← cx.letAnnotation te v.sp
    if natNested c then
      let τ ← cx.lay c
      return ⟨τ, ← trDest fuel Φ Γ cx c τ v⟩
    if !(← natDest c) then return ← tr fuel Φ Γ cx v
    return ⟨.int, ← trDest fuel Φ Γ cx c .int v⟩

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
        let b := (cx.st.atomBases.lookup as).getD 0
        return ⟨.set .atom, setLit .atom ((List.range as.length).map (Tm.atomLit <| b + ·))⟩
      | _ => throw "translator: a binder over this type"
    | .set t =>
      let d ← typeDom fuel Φ Γ cx t
      let τ ← setElem "a type's values" d.ty
      let dτ ← d.at (.set τ) "a type's values"
      match (closedElems "a binder over sets" τ d.tm.e : E (List (Tm Φ Γ τ))) with
      | .ok elems =>
        if elems.length > maxPowerset then return ⟨.set (.set τ), Tm.powerset dτ⟩
        return ⟨.set (.set τ), setLit (.set τ) ((Pipeline.Surface.subsets elems).map (setLit τ))⟩
      -- Elements that are not literals (a struct's or a variant's values): `SUBSET`.
      | .error _ => return ⟨.set (.set τ), Tm.powerset dτ⟩
    | .map k v =>
      -- RFD0001: a map has any set of keys, `UNION { [D -> V] : D \in SUBSET K }`.
      let dk ← typeDom fuel Φ Γ cx k
      let dv ← typeDom fuel Φ Γ cx v
      let κ ← setElem "a map type's keys" dk.ty
      let ν ← setElem "a map type's values" dv.ty
      let ks ← dk.at (.set κ) "a map type's keys"
      let D := cx.temp "keys"
      let Γd := Γ.extend D (.set κ)
      let dD ← varAt (Φ := Φ) (Γ := Γd) D (.set κ)
      let vs ← (← typeDom fuel Φ Γd cx.deeper v).at (.set ν) "a map type's values"
      return ⟨.set (.map κ ν), Tm.bigUnion (Tm.comp D (Tm.powerset ks) (Tm.boolLit true) (Tm.setMaps dD vs))⟩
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

/-- A struct's or a named constructor's fields, in declaration order: given explicitly,
resolved shorthand, or the base's. -/
def trFields : Nat → (Φ : FnTyEnv) → (Γ : TyEnv) → Cx → List _root_.Surface.Check.Field →
    (ts : List Ty) → List (_root_.Surface.Ident × Option SExpr) → Option (Tm Φ Γ (Front.tupTy ts)) →
    E (List (STm Φ Γ))
  | 0, _, _, _, _, _, _, _ => fuelErr
  | fuel + 1, Φ, Γ, cx, fs, ts, given, base =>
    (fs.zip ts).zipIdx.mapM fun ((f, t), j) => do
      match given.find? (·.1.text == f.name) with
      | some (_, some v) => return ⟨t, ← trDest fuel Φ Γ cx f.ty t v⟩
      | some (id, none) => match cx.locals.lookup f.name with
        | some v =>
          if natNested f.ty then
            let some src := cx.tyAtRec cx.unit id.span | natNestedErr
            return ⟨t, ← (← natMeet cx src f.ty ⟨t, ← varAt v t⟩).tm.at? t "a field with Nat inside"⟩
          if ← natDest f.ty then
            return ⟨t, ← (← toNat (cx.temp "n") (← varAt v .int)).at? t "a Nat"⟩
          return ⟨t, ← varAt v t⟩
        | none =>
          -- The checker also resolves a shorthand as a nullary constructor
          -- using the declared field type as its expected type.
          if let some (.ctor ..) := cx.resAtRec cx.unit id.span then
            return ⟨t, ← (← trPath fuel Φ Γ cx id.span).tm.at? t "a field"⟩
          throw s!"translator: no local {f.name} for the field"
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
    if !flatNames (ctors.map (·.1.1)) arms then throw "translator: whole-value pattern"
    -- The arm of constructor `k` with payload type `p`, under `Γ'` with its variable bound.
    let branch (Γ' : TyEnv) (k : String × List _root_.Surface.Check.Field) (p : Ty) :
        E ((x : Var) × Tm Φ (Γ'.extend x p) τ) := do
      let names := k.2.map cx.patternField
      let (binds, body) ← ctorArm k.1 names fuel arms
      let ts ← k.2.mapM (cx.lay ·.ty)
      let x := if binds.isEmpty then "_" else pv
      let (ls, scope) := fieldLets (Φ := Φ) cx ts x binds
      let b ← wrapLets ls (Γ'.extend x p) fun Δ => trAt fuel Φ Δ scope τ body
      return ⟨x, b⟩
    matchChain tmp branch Γ ctors s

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
      let r ← matchPat .testing fuel cx pat c sty v
      let b ← wrapLets r.lets Γ fun Γ' => trAt fuel Φ Γ' r.cx τ body
      if r.isTrue then return b
      return Tm.ite (← r.cond Γ) b (← trArmsSeq fuel Φ Γ cx τ c sty v rest)

/-- Select an arm in source order. Keep the suffix outside the arm's bindings:
a false guard resumes in the enclosing scope, an undefined guard fails. -/
def trGuarded : Nat → (Φ : FnTyEnv) → (Γ : TyEnv) → Cx → (τ : Ty) → CTy → (sty : Ty) →
    Open Φ sty → List (_root_.Surface.Arm × Option SExpr) → E (Tm Φ Γ τ)
  | 0, _, _, _, _, _, _, _, _ => fuelErr
  | fuel + 1, Φ, Γ, cx, τ, c, sty, v, arms => do
    match arms with
    | [] => return Tm.unreachable τ
    | (.mk pat body _, test) :: rest =>
      let branch ← trAlternatives fuel Φ Γ cx τ c sty v [pat] test body
      return Tm.ite branch.1 branch.2 (← trGuarded fuel Φ Γ cx τ c sty v rest)

/-- The guard and result of the first matching alternative. A guard runs only
after its pattern matches. In particular, a false guard on an or-pattern
skips the entire arm, even if another alternative would bind different values. -/
def trAlternatives : Nat → (Φ : FnTyEnv) → (Γ : TyEnv) → Cx → (τ : Ty) → CTy → (sty : Ty) →
    Open Φ sty → List _root_.Surface.Pattern → Option SExpr → SExpr → E (Tm Φ Γ .bool × Tm Φ Γ τ)
  | 0, _, _, _, _, _, _, _, _, _, _ => fuelErr
  | fuel + 1, Φ, Γ, cx, τ, c, sty, v, pats, test, body => do
    match pats with
    | [] => return (Tm.boolLit false, Tm.unreachable τ)
    | .mk (.or alts) _ :: rest =>
      trAlternatives fuel Φ Γ cx τ c sty v (alts ++ rest) test body
    | pat :: rest =>
      let r ← matchPat .testing fuel cx pat c sty v
      let g ← match test with
        | none => pure (Tm.boolLit true)
        | some e => wrapLets r.lets Γ fun Δ => trAt fuel Φ Δ r.cx .bool e
      let b ← wrapLets r.lets Γ fun Δ => trAt fuel Φ Δ r.cx τ body
      if r.isTrue then return (g, b)
      let cond ← r.cond Γ
      let next ← trAlternatives fuel Φ Γ cx τ c sty v rest test body
      return (Tm.ite cond g next.1, Tm.ite cond b next.2)

/-- A tuple-keyed map comprehension under its bound fields: `let v = fld i n pv` for each, in order. -/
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

/-- A sequence comprehension appended to `acc` (`Elab.elabSeqOf`): each binder ranges over a
sequence literal, in order, or over a closed set, in the order of its values. -/
def trSeqOf : Nat → (Φ : FnTyEnv) → (Γ : TyEnv) → Cx → (te : Ty) → SExpr → List SBinder →
    Option SExpr → Open Φ (.seq te) → E (Tm Φ Γ (.seq te))
  | 0, _, _, _, _, _, _, _, _ => fuelErr
  | fuel + 1, Φ, Γ, cx, te, value, binders, filter, acc => do
    let a := cx.temp "q"
    let Γa := Γ.extend a (.seq te)
    let av ← varAt (Φ := Φ) (Γ := Γa) a (.seq te)
    match binders with
    | [] =>
      let v ← trAt fuel Φ Γa cx.deeper te value
      let pushed := Tm.seqAppend av (Tm.seqSingle v)
      match filter with
      | some f => return Tm.letIn a (← acc Γ) (Tm.ite (← trAt fuel Φ Γa cx.deeper .bool f) pushed av)
      | none => return Tm.letIn a (← acc Γ) pushed
    | .mk (.mk (.path ⟨[x], _⟩) psp) dom _ :: bs =>
      let some c := cx.patTyRec cx.unit psp
        | throw "translator: no type for a binder"
      let t ← cx.lay c
      let xv := cx.name x.text
      let run {α : Type} (xs : List α) (read : α → Open Φ t) :=
        seqFold a xv xs acc read (fun Γ' =>
          trSeqOf fuel Φ ((Γ'.extend a (.seq te)).extend xv t) (cx.deeper.bind x.text)
            te value bs filter (fun _ => varAt a (.seq te))) Γ
      match dom with
      | .in_ (.mk (.seq es) _) => run es (fun e Γ' => trAt fuel Φ Γ' cx.deeper t e)
      | dom =>
        let (d, _, _) ← binderDom fuel Φ Γ cx psp dom
        let d ← d.at (.set t) "a sequence comprehension's domain"
        let n := (← (closedElems "a sequence comprehension" t d.e : E (List (Tm Φ Γ t)))).length
        run (List.range n) fun i Γ' => do
          let es : List (Tm Φ Γ' t) ← closedElems "a sequence comprehension" t d.e
          match es[i]? with
          | some e => pure e
          | none => throw "translator: a sequence comprehension's elements"
    | _ => throw "translator: a sequence comprehension with a pattern"

/-- A binder's domain (`Elab.bindOne`): the set, `check`'s type of the binder, and whether
the binder ranges over a type. -/
def binderDom : Nat → (Φ : FnTyEnv) → (Γ : TyEnv) → Cx → SSpan → _root_.Surface.Domain →
    E (STm Φ Γ × CTy × Bool)
  | 0, _, _, _, _, _ => fuelErr
  | fuel + 1, Φ, Γ, cx, psp, dom => do
    let some c := cx.patTyRec cx.unit psp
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
        tryTranslation elems? (fun elems => do
          let inner ← inner Γ
          return elems.foldr (fun e acc => Tm.setUnion (Tm.letIn v e inner) acc) (Tm.setEmpty te)) (fun _ => general)
      else
        let dn := cx.name s!"__d"
        let Γd := Γ.extend dn (.set τ)
        let elems? : E (List (Tm Φ Γd τ)) := do
          closedElems "a comprehension's outer binder" τ (← tyDom fuel Φ Γ cx c).tm.e
        tryTranslation elems? (fun elems => do
          let inner ← inner Γd
          let dv ← varAt (Φ := Φ) (Γ := Γd) dn (.set τ)
          let u := elems.foldr (fun e acc =>
            Tm.setUnion (Tm.ite (Tm.mem e dv) (Tm.letIn v e inner) (Tm.setEmpty te)) acc) (Tm.setEmpty te)
          return Tm.letIn dn d u) (fun _ => general)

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
      let (v, lets, cx') ← bindPat fuel (cx.quantScope pat) pat c t
      let body ← wrapLets lets (Γ.extend v t) fun Γ' => trQuant fuel Φ Γ' cx' isAll bs stmts tail
      return if isAll then Tm.forallIn v d body else Tm.existsIn v d body

/-- A method call: a function of the receiver's struct, inlined, or one of `elab`'s built-in
methods, by the receiver's type. -/
def trMethod : Nat → (Φ : FnTyEnv) → (Γ : TyEnv) → Cx → SExpr → _root_.Surface.Ident → List SArg →
    E (STm Φ Γ)
  | 0, _, _, _, _, _, _ => fuelErr
  | fuel + 1, Φ, Γ, cx, recv, m, args => do
    readsHandler cx (← cx.checkTy recv.sp)
    if let .mk (.range lo hi inclusive) _ := recv then
      if m.text == "len" then
        return ⟨.int, ← rangeLen (← trAt fuel Φ Γ cx .int lo) (← trAt fuel Φ Γ cx .int hi) inclusive⟩
    let r ← tr fuel Φ Γ cx recv
    if let some (.fn key) := cx.resAtRec cx.unit m.span then
      return ← inlineFn fuel Φ Γ cx key (some r) (some recv) args
    let arg (i : Nat) (τ : Ty) : E (Tm Φ Γ τ) := match args[i]? with
      | some (.mk _ a) => trAt fuel Φ Γ cx τ a
      | none => throw s!"translator: {m.text}: missing argument"
    if let some t := castMethod r m.text then return t
    -- Fixed-width integers: spock's `bitvec::modifier`, `wrapping_*` and `saturating_*`.
    if let .bv s w := r.ty then
      let mode? := if m.text.startsWith "wrapping_" then some ArithMode.wrapping
        else if m.text.startsWith "saturating_" then some ArithMode.saturating else none
      if let some mode := mode? then
        let a ← r.at (.bv s w) "a fixed-width integer"
        let b ← arg 0 (.bv s w)
        match (m.text.splitOn "_").getLast?, mode with
        | some "add", _ => return ⟨.bv s w, Tm.bvArith mode .add a b⟩
        | some "sub", _ => return ⟨.bv s w, Tm.bvArith mode .sub a b⟩
        | some "mul", _ => return ⟨.bv s w, Tm.bvArith mode .mul a b⟩
        | some "shl", .wrapping => return ⟨.bv s w, Tm.bvBitwise .wrappingShl a b⟩
        | some "shr", .wrapping => return ⟨.bv s w, Tm.bvBitwise .wrappingShr a b⟩
        | _, _ => throw s!"translator: the fixed-width method {m.text}"
      throw s!"translator: not yet the fixed-width method {m.text}"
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
    | .int, "to_nat" =>
      return ⟨.int, ← toNat (cx.temp "n") (← r.at .int "an integer")⟩
    | .set .int, "min" => return ⟨.int, ← minMax Φ Γ cx true (← r.at (.set .int) "a set")⟩
    | .set .int, "max" => return ⟨.int, ← minMax Φ Γ cx false (← r.at (.set .int) "a set")⟩
    | .seq t, "elements" =>
      return ⟨.set t, ← seqElems (cx.name "__a") (cx.name "__i") (← r.at (.seq t) "a sequence")⟩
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
    let p ← match callee with
      | .mk (.path p) _ | .mk (.genericPath p _ (some _)) _ => pure p
      | _ => throw "translator: a call of an expression"
    match cx.resAtRec cx.unit p.span with
    | some (.fn key) => inlineFn fuel Φ Γ cx key none none args
    | some (.ctor vt i) =>
      let ts ← cx.payloadTys vt
      let some fs := (← cx.ctors vt)[i]? | throw "translator: no such constructor"
      let fts ← fs.mapM cx.lay
      let payload : STm Φ Γ ← match fts with
        | [] => pure ⟨.bool, Tm.boolLit false⟩
        | _ => do pure ⟨Front.tupTy fts, ← trArgs fuel Φ Γ cx fs fts args⟩
      return ⟨Front.sumTy ts, ← Tm.inject ts i payload⟩
    | _ =>
      match p.segments.map (·.text), args with
      | ["Some"], [.mk _ a] =>
        match ← cx.tyAt sp with
        | .sum l t => return ⟨.sum l t, Tm.inr l (← trAt fuel Φ Γ cx t a)⟩
        | _ => throw "translator: Some not of an Option type"
      | ["enabled"], [.mk _ a] =>
        -- Whether the action has a step: the step read as a predicate.
        return ⟨.bool, ← trA fuel Φ Γ cx _ (Alg.enabled Φ) Out.enabled a⟩
      | ["steps_to"], [.mk _ a, .mk _ t] =>
        -- Whether the state `t` is a successor of the action call `a` (S4d; `elab` refuses
        -- it): `t`'s value, then the predicate that `a` has a step whose value it is.
        let some (key, recv, args) := calledAction cx a
          | throw "translator: steps_to of something that is not an action call"
        let t ← tr fuel Φ Γ cx t
        let tv := cx.temp "t"
        let out : Out Φ (fun Γ => Tm Φ Γ .bool) :=
          ⟨fun _ v => do return Tm.eq (← v.at t.ty "a step's value") (← varAt tv t.ty)⟩
        return ⟨.bool, Tm.letIn tv t.tm
          (← inlineA fuel Φ (Γ.extend tv t.ty) cx.deeper _ (Alg.enabled Φ) key recv args out)⟩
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
def trArgs : Nat → (Φ : FnTyEnv) → (Γ : TyEnv) → Cx → List CTy → (ts : List Ty) → List SArg →
    E (Tm Φ Γ (Front.tupTy ts))
  | 0, _, _, _, _, _, _ => fuelErr
  | fuel + 1, Φ, Γ, cx, cs, ts, args => do
    if ts.length != args.length || cs.length != ts.length then
      throw "translator: wrong number of fields"
    let xs ← ((cs.zip ts).zip args).mapM fun ((c, t), .mk _ a) => do
      return (⟨t, ← trDest fuel Φ Γ cx c t a⟩ : STm Φ Γ)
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
    -- The function instance's identity: its key, which tells apart two instances of one
    -- generic method and two methods of one name (a pure trait's `merge` on each type).
    let rid := key
    let some (.fn params retC) := cx.st.callables.get? key | throw s!"translator: {key} is no function"
    let ptys ← params.mapM cx.lay
    let ret ← cx.lay retC
    -- Parameters and a result declared `Nat` (S4d): a checked conversion of each.
    let anyNat := (← params.mapM natDest).any id || (← natDest retC)
    let argCs := match f.selfParam with | some _ => params.drop 1 | none => params
    let callee0 : Cx := { cx with key }
    let result (r : STm Φ Γ) : E (STm Φ Γ) := do
      let .mk _ tail _ := f.body
      if (callee0.wantAtRec u tail.sp).isSome then return r
      if natNested retC then
        let some src := callee0.tyAtRec u tail.sp | natNestedErr
        return ← natMeet cx src retC r
      if !(← natDest retC) then return r
      return ⟨.int, ← toNat (cx.temp "r") (← r.at .int "a Nat")⟩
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
    if let some (a, r) := recs.lookup rid then
      let ⟨a', arg⟩ ← packed Φ self
      if a' != a then throw s!"translator: the call of {fname} at another type"
      return ⟨r, ← Tm.call rid arg r⟩
    let callee : Cx := { st := cx.st, unit := u, key, fn := cx.freshScope rid, stack := rid :: stack, recs,
                         tempDepth := cx.tempDepth, consts := cx.consts }
    -- Inlined, unless `fname` is being inlined around this call (`Elab.calleeCx`); then a
    -- `letRec` here, which the outer inlining holds once.
    let once : E (STm Φ Γ) := do
      if stack.contains rid then throw (recErr rid)
      match f.selfParam, self, ptys with
      | some _, some r, _ :: pts =>
        match r.tm.e with
        | .var v =>
          bindParams fuel Φ Γ cx { callee with self := some v } f.params argCs pts args f.body
        | _ =>
          let sv := callee.name "self"
          let b ← bindParams fuel Φ (Γ.extend sv r.ty) cx { callee with self := some sv } f.params
            argCs pts args f.body
          return ⟨b.ty, Tm.letIn sv r.tm b.tm⟩
      | none, none, pts => bindParams fuel Φ Γ cx callee f.params argCs pts args f.body
      | _, _, _ => throw s!"translator: {fname}: self and the receiver do not match"
    tryTranslation once result fun e => do
      if e != recErr rid then throw e
      if anyNat then throw s!"translator: not yet the recursive function {fname} over Nat"
      -- A recursive call: `letRec` of the function's body, which takes one tuple and names
      -- its components as `self` and the parameters, around this call.
      let a := Front.tupTy ptys
      let Φ' := Φ.extend rid a ret
      -- The receiver again, where `fname` is in scope.
      let self' : Option (STm Φ' Γ) ← match recv with
        | some e => some <$> tr fuel Φ' Γ cx e
        | none => pure none
      let ⟨a', arg⟩ ← packed Φ' self'
      if h : a' = a then
        -- The tuple remains live while its components become source formals.
        let xa := callee.temp "args"
        let names : List (Var × Option String) :=
          (match f.selfParam with | some _ => [(callee.name "self", none)] | none => []) ++
          f.params.map fun (.mk p _ _) => (callee.name p.text, some p.text)
        let own : Cx := { callee with recs := (rid, a, ret) :: recs,
                                      self := f.selfParam.map fun _ => callee.name "self" }
        let body ← unpack fuel Φ' (Γ.extend xa a) own ptys xa names 0 ret f.body
        return ⟨ret, Tm.letRec rid xa body (← Tm.call rid (h ▸ arg) ret)⟩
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
      if _root_.Surface.Check.hasTryLet stmts then
        return ← (← trResultBlock fuel Φ Γ cx stmts tail).at ret "a Result function"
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
    List CTy → List Ty → List SArg → SBlock → E (STm Φ Γ)
  | 0, _, _, _, _, _, _, _, _, _ => fuelErr
  | fuel + 1, Φ, Γ, cx, callee, params, pcs, ptys, args, body => do
    match params, pcs, ptys, args with
    | [], [], [], [] =>
      let .mk stmts tail _ := body
      if _root_.Surface.Check.hasTryLet stmts then trResultBlock fuel Φ Γ callee stmts tail
      else trBlock fuel Φ Γ callee stmts tail
    | .mk p _ _ :: ps, c :: cs, t :: ts, .mk _ a :: as =>
      let v ← trDest fuel Φ Γ cx c t a
      let x := callee.name p.text
      let b ← bindParams fuel Φ (Γ.extend x t) cx (callee.bind p.text) ps cs ts as body
      return ⟨b.ty, Tm.letIn x v b.tm⟩
    | _, _, _, _ => throw "translator: wrong number of arguments"

/-- A step. -/
def trA : Nat → (Φ : FnTyEnv) → (Γ : TyEnv) → Cx → (F : TyEnv → Type) → Alg Φ F → Out Φ F → SExpr → E (F Γ)
  | 0, _, _, _, _, _, _, _ => fuelErr
  | fuel + 1, Φ, Γ, cx, F, alg, out, e => do
    let ret : E (F Γ) := do out.k Γ (← tr fuel Φ Γ cx e)
    match e with
    | .mk (.any binders body) _ => trAny fuel Φ Γ cx F alg out binders body
    | .mk (.block (.mk stmts tail _)) _ => trBlockA fuel Φ Γ cx F alg out stmts tail
    | .mk (.if_ c (.mk stmts tail _) (some otherwise)) _ =>
      let c ← trAt fuel Φ Γ cx .bool c
      return alg.any [alg.req c (← trBlockA fuel Φ Γ cx F alg out stmts tail),
                     alg.req (Tm.not c) (← trA fuel Φ Γ cx F alg out otherwise)]
    | .mk (.method recv m _) _ =>
      match calledAction cx e with
      | some (key, _, args) => inlineA fuel Φ Γ cx F alg key (some recv) args out
      | none => let _ := m; ret
    | .mk (.call _ _) _ =>
      -- An action called in the step's tail, `reset()`: its steps are the step's.
      match calledAction cx e with
      | some (key, _, args) => inlineA fuel Φ Γ cx F alg key none args out
      | none => ret
    | .mk (.match_ scrut arms) _ => trMatchA fuel Φ Γ cx F alg out scrut arms
    | .mk (.random x s (.mk stmts tail _)) _ =>
      -- A draw (RFD0012): of the transition system, a choice of a member of the set, then
      -- the outcome's state. The probabilities are of the probability properties only.
      let s ← tr fuel Φ Γ cx s
      let t ← setElem "random" s.ty
      let v := cx.name x.text
      let Γv := Γ.extend v t
      return alg.oneOf v (← s.at (.set t) "random's set")
        (← out.k Γv (← trBlock fuel Φ Γv (cx.bind x.text) stmts tail))
    | _ => ret

/-- A block of a step: `let`s, choices and guards, then the step. -/
def trBlockA : Nat → (Φ : FnTyEnv) → (Γ : TyEnv) → Cx → (F : TyEnv → Type) → Alg Φ F → Out Φ F → List SStmt →
    SExpr → E (F Γ)
  | 0, _, _, _, _, _, _, _, _ => fuelErr
  | fuel + 1, Φ, Γ, cx, F, alg, out, stmts, tail => do
    match stmts with
    | [] => trA fuel Φ Γ cx F alg out tail
    | .let_ (.mk (.path ⟨[x], _⟩) _) ann
        (.mk (.call (.mk (.path ⟨[oneOf], _⟩) _) [.mk _ (.mk (.call (.mk (.path ⟨[maps], _⟩) _)
          [.mk _ d, .mk _ r]) _)]) _) _ :: rest =>
      if oneOf.text == "one_of" && maps.text == "maps" then
        cx.annNoNat ann
        trOneOfMaps fuel Φ Γ cx F alg x.text d r fun Γ' cx' => trBlockA fuel Φ Γ' cx' F alg out rest tail
      else trLet fuel Φ Γ cx F alg out stmts tail
    | .let_ (.mk (.path ⟨[x], _⟩) _) ann
        (.mk (.call (.mk (.path ⟨[oneOf], _⟩) _) [.mk _ s]) _) _ :: rest =>
      if oneOf.text == "one_of" then
        cx.annNoNat ann
        let s ← tr fuel Φ Γ cx s
        let t ← setElem "one_of" s.ty
        let v := cx.name x.text
        return alg.oneOf v (← s.at (.set t) "one_of's set")
          (← trBlockA fuel Φ (Γ.extend v t) (cx.bind x.text) F alg out rest tail)
      else trLet fuel Φ Γ cx F alg out stmts tail
    | .let_ .. :: _ => trLet fuel Φ Γ cx F alg out stmts tail
    | .require c _ :: rest =>
      return alg.req (← trAt fuel Φ Γ cx .bool c) (← trBlockA fuel Φ Γ cx F alg out rest tail)
    | .requireLet pat v _ :: rest =>
      -- The step is disabled where the pattern does not match.
      let c ← cx.checkTy v.sp
      let e ← tr fuel Φ Γ cx v
      let tmp := cx.temp "l"
      let r ← matchPat .testing fuel cx.deeper pat c e.ty (fun _ => varAt tmp e.ty)
      let Γt := Γ.extend tmp e.ty
      return alg.letAct tmp e.tm (alg.req (← r.cond Γt)
        (← wrapLetsA alg r.lets Γt fun Γ' => trBlockA fuel Φ Γ' r.cx F alg out rest tail))

/-- A `let` that is not a choice: a call of an action, or a value bound to a pattern. -/
def trLet : Nat → (Φ : FnTyEnv) → (Γ : TyEnv) → Cx → (F : TyEnv → Type) → Alg Φ F → Out Φ F → List SStmt →
    SExpr → E (F Γ)
  | 0, _, _, _, _, _, _, _, _ => fuelErr
  | fuel + 1, Φ, Γ, cx, F, alg, out, stmts, tail => do
    let .let_ pat ann v _ :: rest := stmts | throw "translator: not a let"
    let tmp := cx.temp "l"
    match calledAction cx v with
    | some (key, recv, args) =>
      cx.annNoNat ann
      -- Each step of the action, its value bound to the pattern, then the rest of the block.
      let (_, _, _, retC) ← actionOf cx key
      let ret ← cx.lay retC
      let r ← matchPat .binding fuel cx.deeper pat retC ret (fun _ => varAt tmp ret)
      if !r.isTrue then throw "translator: a let with a pattern that may not match"
      let k : (Γ' : TyEnv) → STm Φ Γ' → E (F Γ') := fun Γ' w => do
        return alg.letAct tmp (← w.at ret "an action's value") (← wrapLetsA alg r.lets (Γ'.extend tmp ret) fun Γ'' =>
          trBlockA fuel Φ Γ'' r.cx F alg out rest tail)
      match cx.st.fxOps.lookup key with
      | none => inlineA fuel Φ Γ cx F alg key recv args ⟨k⟩
      | some opn =>
        -- An operation of the effect form (`Elab.elabLetCall`): its arguments, its result
        -- bound, and a handle (`preE`) where the source has the handler. The receiver is not
        -- evaluated: the handler's state is not a value of the workload.
        let (f, _, params, _) ← actionOf cx key
        let pts ← (if f.selfParam.isSome then params.drop 1 else params).mapM cx.lay
        if args.length != pts.length then throw "translator: wrong number of arguments"
        let xs ← (pts.zip args).mapM fun (t, .mk _ a) => do
          return (⟨t, ← trAt fuel Φ Γ cx t a⟩ : STm Φ Γ)
        let arg ← tupOf pts xs
        let res := cx.temp "r"
        let rTy ← match retC with
          | .def_ _ => pure .bool
          | .tuple (_ :: rest@(_ :: _)) => do pure (Front.tupTy (← rest.mapM cx.lay))
          | _ => throw s!"translator: the operation {opn} returns neither its handler nor a pair with it"
        let Γr := Γ.extend res rTy
        let value : STm Φ Γr ← match retC with
          | .def_ _ => pure ⟨.bool, Tm.boolLit false⟩
          | _ => do pure ⟨.pair .bool rTy, Tm.pair (Tm.boolLit false) (← varAt res rTy)⟩
        alg.op opn (Front.tupTy pts) rTy arg res (← k Γr value)
    | none =>
      let e ← trLetValue fuel Φ Γ cx ann v
      match pat with
      | .mk (.path ⟨[x], _⟩) _ =>
        let xv := cx.name x.text
        return alg.letAct xv e.tm (← trBlockA fuel Φ (Γ.extend xv e.ty) (cx.bind x.text) F alg out rest tail)
      | pat =>
        let c ← cx.checkTy v.sp
        let r ← matchPat .binding fuel cx.deeper pat c e.ty (fun _ => varAt tmp e.ty)
        if !r.isTrue then throw "translator: a let with a pattern that may not match"
        return alg.letAct tmp e.tm (← wrapLetsA alg r.lets (Γ.extend tmp e.ty) fun Γ' =>
          trBlockA fuel Φ Γ' r.cx F alg out rest tail)

/-- `let x = one_of(maps(d, r))`: one choice from `r` for each element of the closed set
`d`, then the map; a choice from the set of the maps where the keys depend on the state. -/
def trOneOfMaps : Nat → (Φ : FnTyEnv) → (Γ : TyEnv) → Cx → (F : TyEnv → Type) → Alg Φ F → String → SExpr → SExpr →
    ((Γ' : TyEnv) → Cx → E (F Γ')) → E (F Γ)
  | 0, _, _, _, _, _, _, _, _, _ => fuelErr
  | fuel + 1, Φ, Γ, cx, F, alg, x, d, r, rest => do
    let dT ← tr fuel Φ Γ cx d
    let rT ← tr fuel Φ Γ cx r
    let kt ← setElem "maps" dT.ty
    let vt ← setElem "maps" rT.ty
    let xv := cx.name x
    let cx' := cx.bind x
    let keys? : E (List (Tm Φ Γ kt)) := closedElems "maps" kt dT.tm.e
    match keys? with
    | .error _ =>
      return alg.oneOf xv (Tm.setMaps (← dT.at (.set kt) "a set") (← rT.at (.set vt) "a set"))
        (← rest (Γ.extend xv (.map kt vt)) cx')
    | .ok keys =>
      trPicks fuel Φ Γ cx F alg x dT.tm.e kt vt r (List.range keys.length) rest

/-- The choices of `trOneOfMaps`, one per key, innermost the map and the rest. -/
def trPicks : Nat → (Φ : FnTyEnv) → (Γ : TyEnv) → Cx → (F : TyEnv → Type) → Alg Φ F → String →
    TypedTLA.Expr → (kt vt : Ty) → SExpr → List Nat → ((Γ' : TyEnv) → Cx → E (F Γ')) → E (F Γ)
  | 0, _, _, _, _, _, _, _, _, _, _, _, _ => fuelErr
  | fuel + 1, Φ, Γ, cx, F, alg, x, d, kt, vt, r, is, rest => do
    let pick (i : Nat) : Var := cx.name s!"{x}#{i}"
    match is with
    | [] =>
      let ks : List (Tm Φ Γ kt) ← closedElems "maps" kt d
      let m ← ks.zipIdx.foldlM (fun m (k, i) => do
        return Tm.mapUpdate m k (← varAt (pick i) vt)) (Tm.mapEmpty kt vt)
      return alg.letAct (cx.name x) m (← rest (Γ.extend (cx.name x) (.map kt vt)) (cx.bind x))
    | i :: is =>
      let r' ← trAt fuel Φ Γ cx (.set vt) r
      return alg.oneOf (pick i) r' (← trPicks fuel Φ (Γ.extend (pick i) vt) cx F alg x d kt vt r is rest)

/-- `any binders { .. }`: a choice per binder, then the arms or the block. -/
def trAny : Nat → (Φ : FnTyEnv) → (Γ : TyEnv) → Cx → (F : TyEnv → Type) → Alg Φ F → Out Φ F → List SBinder →
    _root_.Surface.AnyBody → E (F Γ)
  | 0, _, _, _, _, _, _, _, _ => fuelErr
  | fuel + 1, Φ, Γ, cx, F, alg, out, binders, body => do
    match binders, body with
    | [], .arms arms => return alg.any (← arms.mapM (trA fuel Φ Γ cx F alg out))
    | [], .block (.mk stmts tail _) => trBlockA fuel Φ Γ cx F alg out stmts tail
    | b@(.mk pat dom _) :: bs, body =>
      if let some (x, d, r) := mapsBinder b then
        return ← trOneOfMaps fuel Φ Γ cx F alg x d r fun Γ' cx' => trAny fuel Φ Γ' cx' F alg out bs body
      let (d, c, _) ← binderDom fuel Φ Γ cx pat.sp dom
      let t ← setElem "a choice's domain" d.ty
      let d ← d.at (.set t) "a choice's domain"
      let (v, lets, cx') ← bindPat fuel cx pat c t
      return alg.oneOf v d (← wrapLetsA alg lets (Γ.extend v t) fun Γ' =>
        trAny fuel Φ Γ' cx' F alg out bs body)

/-- A match as a step (`Elab.elabA`): one guarded branch per constructor, its first arm. -/
def trMatchA : Nat → (Φ : FnTyEnv) → (Γ : TyEnv) → Cx → (F : TyEnv → Type) → Alg Φ F → Out Φ F → SExpr →
    List _root_.Surface.Arm → E (F Γ)
  | 0, _, _, _, _, _, _, _, _ => fuelErr
  | fuel + 1, Φ, Γ, cx, F, alg, out, scrut, arms => do
    let c ← cx.checkTy scrut.sp
    let s ← tr fuel Φ Γ cx scrut
    let (sv, pv, tmp) := (cx.matchVar, cx.name "$p", cx.name "$m")
    let Γs := Γ.extend sv s.ty
    -- A match whose arms are constructors with variables; otherwise arm by arm.
    let flat : E (F Γ) := do
      let ctors ← cx.ctorInfo c
      if !flatNames (ctors.map Prod.fst) arms then throw "translator: whole-value pattern"
      let pts ← cx.payloadTys c
      let sty := Front.sumTy pts
      let svO : Open Φ sty := fun Γ' => varAt sv sty
      let branches ← ctors.zipIdx.mapM fun ((name, fs), i) => do
        let (binds, body) ← ctorArm name (fs.map cx.patternField) fuel arms
        let ts ← fs.mapM (cx.lay ·.ty)
        let P := pts.getD i .bool
        let b ← if binds.isEmpty then trA fuel Φ Γs cx F alg out body else do
          let Γp := Γs.extend pv P
          let (ls, scope) := fieldLets (Φ := Φ) cx ts pv binds
          pure (alg.letAct pv (← payloadAt tmp pv pts i svO P Γs)
            (← wrapLetsA alg ls Γp fun Δ => trA fuel Φ Δ scope F alg out body))
        return alg.req (← isCtor tmp pts i svO Γs) b
      return alg.letAct sv s.tm (alg.any branches)
    tryTranslation flat pure fun _ => do
      return alg.letAct sv s.tm
        (← trArmsSeqA fuel Φ Γs cx F alg out c s.ty (fun _ => varAt sv s.ty) arms)

/-- A match as a step, arm by arm (S4d; `elab` refuses it): the step of the first arm whose
pattern matches the value `v` of `check`'s type `c`, as an `if` is: the arm under its
pattern's condition, the later arms under its negation. After the last arm there is no
value (spock's matches are exhaustive): the step errs. -/
def trArmsSeqA : Nat → (Φ : FnTyEnv) → (Γ : TyEnv) → Cx → (F : TyEnv → Type) → Alg Φ F → Out Φ F →
    CTy → (sty : Ty) → Open Φ sty → List _root_.Surface.Arm → E (F Γ)
  | 0, _, _, _, _, _, _, _, _, _, _ => fuelErr
  | fuel + 1, Φ, Γ, cx, F, alg, out, c, sty, v, arms => do
    match arms with
    | [] => return alg.req (Tm.unreachable .bool) (alg.any [])
    | .mk (.mk (.or alts) _) body asp :: rest =>
      trArmsSeqA fuel Φ Γ cx F alg out c sty v (alts.map (_root_.Surface.Arm.mk · body asp) ++ rest)
    | .mk pat body _ :: rest =>
      let r ← matchPat .testing fuel cx pat c sty v
      let b ← wrapLetsA alg r.lets Γ fun Γ' => trA fuel Φ Γ' r.cx F alg out body
      if r.isTrue then return b
      let cond ← r.cond Γ
      return alg.any [alg.req cond b,
                      alg.req (Tm.not cond) (← trArmsSeqA fuel Φ Γ cx F alg out c sty v rest)]

/-- A call of an action, inlined (`Elab.inlineA`): `self` bound if it is not a variable, then
each argument, then the action's body, each of whose steps goes on with `out`. -/
def inlineA : Nat → (Φ : FnTyEnv) → (Γ : TyEnv) → Cx → (F : TyEnv → Type) → Alg Φ F → String → Option SExpr →
    List SArg → Out Φ F → E (F Γ)
  | 0, _, _, _, _, _, _, _, _, _ => fuelErr
  | fuel + 1, Φ, Γ, cx, F, alg, key, recv, args, out => do
    let (f, u, params, retC) ← actionOf cx key
    let fname := f.name.text
    let rid := key
    if (cx.st.fxOps.lookup key).isSome then
      throw s!"translator: the operation {key} where its result is not bound by a let"
    -- Actions, like functions, are told apart by key: `Net::init` inside `State::init` is not
    -- a recursion. The name goes on the stack too, for a function of that name the action
    -- calls (`Elab.inlineA`).
    if cx.stack.contains rid then throw (recErr rid)
    let ptys ← params.mapM cx.lay
    let ret ← cx.lay retC
    if ← natDest retC then throw s!"translator: not yet the action {fname} to Nat"
    let argCs := match f.selfParam with | some _ => params.drop 1 | none => params
    -- Nested actions wrap the caller's continuation in their own lets.
    -- Reserve the whole chain even when this callee has no parameters.
    let callee : Cx := { st := cx.st, unit := u, key, fn := cx.freshScope rid, stack := rid :: fname :: cx.stack,
                         recs := cx.recs, tempDepth := cx.tempDepth, consts := cx.consts,
                         reserved := cx.live }
    let .mk stmts tail _ := f.body
    match f.selfParam, recv, ptys with
    | some _, some recv, _ :: pts =>
      let r ← tr fuel Φ Γ cx recv
      match r.tm.e with
      | .var v =>
        bindParamsA fuel Φ Γ cx { callee with self := some v } F alg f.params argCs pts args out
          stmts tail
      | _ =>
        let sv := callee.name "self"
        return alg.letAct sv r.tm (← bindParamsA fuel Φ (Γ.extend sv r.ty) cx
          { callee with self := some sv } F alg f.params argCs pts args out stmts tail)
    | none, none, pts =>
      bindParamsA fuel Φ Γ cx callee F alg f.params argCs pts args out stmts tail
    | _, _, _ => throw s!"translator: {fname}: self and the receiver do not match"

/-- An action's parameters bound to the arguments in order (`letAct`), then its body. -/
def bindParamsA : Nat → (Φ : FnTyEnv) → (Γ : TyEnv) → Cx → Cx → (F : TyEnv → Type) → Alg Φ F →
    List _root_.Surface.Param → List CTy → List Ty → List SArg → Out Φ F → List SStmt → SExpr →
    E (F Γ)
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _ => fuelErr
  | fuel + 1, Φ, Γ, cx, callee, F, alg, params, pcs, ptys, args, out, stmts, tail => do
    match params, pcs, ptys, args with
    | [], [], [], [] => trBlockA fuel Φ Γ callee F alg out stmts tail
    | .mk p _ _ :: ps, c :: cs, t :: ts, .mk _ a :: as =>
      let v ← trDest fuel Φ Γ cx c t a
      let x := callee.name p.text
      return alg.letAct x v (← bindParamsA fuel Φ (Γ.extend x t) cx (callee.bind p.text) F alg ps cs
        ts as out stmts tail)
    | _, _, _, _ => throw "translator: wrong number of arguments"

end

end Pipeline.Surface.Tr
