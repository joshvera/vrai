import Std.Data.HashMap
import Std.Data.HashSet
import Surface.Effects

/-!
# Pure traits (the Lean port of `spock_types::pure`)

A pure trait is an interface of `fn`s and laws, with no state, used as a bound and never as a
value (`docs/pure-traits.md`). `desugar` reads a file's pure traits away before anything else
reads the file, as `spock_types::pure::desugar` does before lowering:

- each `impl P for X` is checked against `P` (the same `fn`s, the same signatures with `Self`
  read as `X`) and becomes the inherent `impl X`, bounds kept;
- a type has at most one impl of a trait;
- each law becomes the method `__law_<name>` of every impl, its first parameter as `self`;
- each model `M` gets a model `M_laws` whose initial states are the inputs of every
  (law, instance) with at most `lawLimit` of them, and whose invariants are the laws.

The output is the Rust desugar's, item for item and span for span: `ast_dump --rewritten`
writes Rust's, and `surface rewrite` compares the two on the corpus and the pure-trait cases.
Rust's warnings for (law, instance) pairs left out of a laws model are not mirrored: they
decide neither acceptance nor meaning.

Recursion is bounded by fuel (`checkDepth` on trees, 33 levels on types, as in Rust), so every
function is total.
-/

namespace Surface.Pure

open Surface

abbrev R := Except Effects.Diag

def err {α} (span : Span) (msg : String) : R α := throw { span, msg }

def pathText (p : Path) : String := "::".intercalate (p.segments.map (·.text))

/-- The prefix of the method a law becomes. -/
def lawPrefix : String := "__law_"

/-- The most inputs a laws model enumerates for one (law, instance). -/
def lawLimit : Nat := 1000000

/-- `u128`: the sizes `size` computes are `None` past it, as Rust's checked arithmetic. -/
def u128 : Nat := 2 ^ 128

/-- Whether every member of `t` is a `fn` that takes `self` by value or no `self`. -/
def pureMembers (t : TraitItem) : Bool :=
  !t.items.isEmpty && t.items.all fun m =>
    m.kind == .fn && match m.selfParam with
      | none => true
      | some s => s.mode == .move

/-- Whether `t` is a pure trait: written `trait`, with a law, or with no type parameters and pure
members. A declaration written `effect` never is. -/
def isPure (t : TraitItem) : Bool :=
  t.keyword == .trait && (!t.laws.isEmpty || (t.typeParams.isEmpty && pureMembers t))

/-! ## Types as text -/

def exprTextAt : Nat → Expr → String
  | 0, _ => "_"
  | _ + 1, .mk (.int i) _ => toString i
  | _ + 1, .mk (.path p) _ => pathText p
  | f + 1, .mk (.unary _ e) _ => "-" ++ exprTextAt f e
  | _ + 1, _ => "_"

/-- The type as written, without spans: `Map<Alias, Lww<Bool>>`. -/
def tyTextAt : Nat → TypeExpr → String
  | 0, _ => "_"
  | f + 1, .mk k _ =>
    let list := fun (ts : List TypeExpr) => ", ".intercalate (ts.map (tyTextAt f))
    match k with
    | .path p [] => pathText p
    | .path p args => s!"{pathText p}<{list args}>"
    | .anyTrait p [] => s!"any {pathText p}"
    | .anyTrait p args => s!"any {pathText p}<{list args}>"
    | .fnType ts r => s!"fn({list ts}) -> {tyTextAt f r}"
    | .tuple ts => s!"({list ts})"
    | .range lo hi inc => exprTextAt checkDepth lo ++ (if inc then "..=" else "..") ++ exprTextAt checkDepth hi

def tyText (t : TypeExpr) : String := tyTextAt checkDepth t

/-- `Map<Alias, Lww<Bool>>` as a name part: `Map_Alias_Lww_Bool`. -/
def identText (s : String) : String := Id.run do
  let mut out := ""
  for c in s.toList do
    if c.isAlphanum then out := out.push c
    else if !out.endsWith "_" && !out.isEmpty then out := out.push '_'
  -- Rust's `trim_end_matches('_')`.
  let mut cs := out.toList.reverse
  while cs.head? == some '_' do cs := cs.tail
  return String.ofList cs.reverse

/-! ## Substitution -/

abbrev TySub := List (String × TypeExpr)

/-- `t` with its type parameters replaced. -/
def substTyAt (m : TySub) : Nat → TypeExpr → TypeExpr
  | 0, t => t
  | f + 1, t@(.mk k sp) =>
    match k with
    | .path p [] =>
      match p.segments with
      | [i] => (m.lookup i.text).getD t
      | _ => t
    | .path p args => .mk (.path p (args.map (substTyAt m f))) sp
    | .anyTrait p args => .mk (.anyTrait p (args.map (substTyAt m f))) sp
    | .tuple ts => .mk (.tuple (ts.map (substTyAt m f))) sp
    | .fnType ts r => .mk (.fnType (ts.map (substTyAt m f)) (substTyAt m f r)) sp
    | .range .. => t

def substTy (m : TySub) (t : TypeExpr) : TypeExpr :=
  if m.isEmpty then t else substTyAt m checkDepth t

def paramsTo (params : List Ident) (args : List TypeExpr) : TySub :=
  (params.zip args).map fun (p, a) => (p.text, a)

/-! ## The types an item writes -/

set_option linter.unusedVariables false in
mutual
  /-- `t` and its nested types, outermost first. -/
  def walkTy (fuel : Nat) (acc : Array TypeExpr) : TypeExpr → Array TypeExpr :=
    match fuel with
    | 0 => fun _ => acc
    | fuel + 1 => fun t@(.mk k _) =>
      let acc := acc.push t
      match k with
      | .path _ args | .anyTrait _ args | .tuple args => args.foldl (walkTy fuel) acc
      | .fnType ts r => walkTy fuel (ts.foldl (walkTy fuel) acc) r
      | .range .. => acc

  def blockTys (fuel : Nat) (acc : Array TypeExpr) : Block → Array TypeExpr :=
    match fuel with
    | 0 => fun _ => acc
    | fuel + 1 => fun (.mk stmts tail _) =>
      let acc := stmts.foldl (fun acc s => match s with
        | .let_ _ ty v _ =>
          let acc := match ty with | some t => walkTy fuel acc t | none => acc
          exprTys fuel acc v
        | .require c _ => exprTys fuel acc c
        | .requireLet _ v _ => exprTys fuel acc v) acc
      exprTys fuel acc tail

  def bindersTys (fuel : Nat) (acc : Array TypeExpr) : List Binder → Array TypeExpr :=
    match fuel with
    | 0 => fun _ => acc
    | fuel + 1 => fun bs => bs.foldl (fun acc (.mk _ d _) => match d with
      | .type t => walkTy fuel acc t
      | .in_ e => exprTys fuel acc e) acc

  def exprTys (fuel : Nat) (acc : Array TypeExpr) : Expr → Array TypeExpr :=
    match fuel with
    | 0 => fun _ => acc
    | fuel + 1 => fun (.mk k _) =>
      let e := exprTys fuel
      let es := fun (acc : Array TypeExpr) (xs : List Expr) => xs.foldl e acc
      let args := fun (acc : Array TypeExpr) (xs : List Arg) => xs.foldl (fun acc (.mk _ v) => e acc v) acc
      match k with
      | .floatLit _ | .charLit _ | .strLit _ => acc
      | .bool _ | .int _ | .bitVec _ | .path _ | .selfValue | .hole => acc
      | .genericPath _ ts _ => ts.foldl (walkTy fuel) acc
      | .tuple xs | .set xs | .seq xs => es acc xs
      | .setOf v bs f | .seqOf v bs f =>
        let acc := e (bindersTys fuel acc bs) v
        match f with | some x => e acc x | none => acc
      | .map kvs => kvs.foldl (fun acc (k, v) => e (e acc k) v) acc
      | .mapOf k v bs => e (e (bindersTys fuel acc bs) k) v
      | .struct _ ts fs b =>
        let acc := ts.foldl (walkTy fuel) acc
        let acc := fs.foldl (fun acc (_, v) => match v with | some v => e acc v | none => acc) acc
        match b with | some b => e acc b | none => acc
      | .call c as => args (e acc c) as
      | .method r _ as => args (e acc r) as
      | .field b _ | .component b _ _ => e acc b
      | .index b i => e (e acc b) i
      | .unary _ x => e acc x
      | .binary _ l r | .range l r _ => e (e acc l) r
      | .if_ c t o =>
        let acc := blockTys fuel (e acc c) t
        match o with | some o => e acc o | none => acc
      | .try_ v => e acc v
      | .guardedMatch s arms => arms.foldl (fun acc (.mk _ b _, g) =>
          e (match g with | some v => e acc v | none => acc) b) (e acc s)
      | .lambda _ ps r b =>
        let add := fun acc (t : Option TypeExpr) => match t with
          | some t => walkTy fuel acc t
          | none => acc
        e (add (ps.foldl (fun acc (.mk _ t _) => add acc t) acc) r) b
      | .match_ s arms => arms.foldl (fun acc (.mk _ b _) => e acc b) (e acc s)
      | .block b | .within _ b => blockTys fuel acc b
      | .quant _ bs b => blockTys fuel (bindersTys fuel acc bs) b
      | .any bs (.arms xs) => es (bindersTys fuel acc bs) xs
      | .any bs (.block b) => blockTys fuel (bindersTys fuel acc bs) b
      | .random _ s o => blockTys fuel (e acc s) o
      | .closure ps b => e (ps.foldl (fun acc (.mk _ t _) => walkTy fuel acc t) acc) b
end

def funcTys (acc : Array TypeExpr) (fi : FnItem) : Array TypeExpr :=
  let acc := fi.params.foldl (fun acc (.mk _ t _) => walkTy checkDepth acc t) acc
  blockTys checkDepth (walkTy checkDepth acc fi.ret) fi.body

/-- Every type expression of `item`, nested ones included, in the order they are written. -/
def itemTys (item : Item) : Array TypeExpr :=
  let ty := walkTy checkDepth
  match item with
  | .struct s => s.derived.foldl funcTys (s.fields.foldl (fun acc fd => ty acc fd.ty) #[])
  | .type t => match t.def_ with
    | .atoms => #[]
    | .alias a => ty #[] a
    | .variant cs => cs.foldl (fun acc c => match c.payload with
      | .none => acc
      | .positional ts => ts.foldl ty acc
      | .named fs => fs.foldl (fun acc fd => ty acc fd.ty) acc) #[]
  | .impl i => i.items.foldl funcTys #[]
  | .trait t => t.items.foldl (fun acc m => ty (m.params.foldl (fun acc (.mk _ t _) => ty acc t) acc) m.ret) #[]
  | .fn fi => funcTys #[] fi
  | .const c => ty #[] c.ty
  | _ => #[]

/-! ## Building items -/

def ident (text : String) (span : Span) : Ident := { text, span }
def path1 (i : Ident) : Path := { segments := [i], span := i.span }
def ex (k : ExprKind) (span : Span) : Expr := .mk k span
def block (tail : Expr) : Block := match tail with | .mk _ sp => .mk [] tail sp
def tyPath (i : Ident) (span : Span) : TypeExpr := .mk (.path (path1 i) []) span
def patPath (i : Ident) : Pattern := .mk (.path (path1 i)) i.span
def exPath (i : Ident) : Expr := ex (.path (path1 i)) i.span
def paramName : Param → Ident | .mk n _ _ => n
def paramTy : Param → TypeExpr | .mk _ t _ => t
def tySpan : TypeExpr → Span | .mk _ sp => sp

/-- The type an impl is for: `Lww<T>`, `Bool`. -/
def implType (i : ImplItem) : TypeExpr :=
  .mk (.path { segments := [i.ty], span := i.ty.span } i.tyArgs) i.ty.span

/-- Checks that `imp` gives exactly `decl`'s `fn`s, with its signatures, `Self` read as the
impl's type. -/
def conforms (decl : TraitItem) (imp : ImplItem) : R Unit := do
  let target := implType imp
  let norm := fun t => tyText (substTy [("Self", target)] t)
  for f in imp.items do
    let some m := decl.items.find? (·.name.text == f.name.text)
      | err f.name.span s!"{f.name.text} is not a member of {decl.name.text}"
    let what := s!"{decl.name.text}::{m.name.text} for {tyText target}"
    if f.kind != m.kind || f.isSpec != m.isSpec then
      err f.name.span s!"{what}: the trait declares it `{if m.isSpec then "spec fn" else "fn"}`"
    if f.selfParam.map (·.mode) != m.selfParam.map (·.mode) then
      err f.name.span s!"{what}: `self` differs from the trait's"
    if f.params.length != m.params.length then
      err f.name.span s!"{what} takes {m.params.length} parameters, as the trait says"
    for (fp, mp) in f.params.zip m.params do
      if norm (paramTy fp) != norm (paramTy mp) then
        err (tySpan (paramTy fp)) s!"{what}: {(paramName fp).text} is a {norm (paramTy mp)} in the trait"
    if norm f.ret != norm m.ret then
      err (tySpan f.ret) s!"{what} returns a {norm m.ret} in the trait"
  for m in decl.items do
    unless imp.items.any (·.name.text == m.name.text) do
      err imp.ty.span s!"this impl of {decl.name.text} has no {m.name.text}"

/-- `law name(a: Self, b: Self) { cond }` as the method `fn __law_name(self, b: X) -> Bool {
let a = self; cond }` of the impl for `X`. -/
def lawMethod (law : FnItem) (selfTy : TypeExpr) : R FnItem := do
  let some first := law.params.head?.filter fun p => tyText (paramTy p) == "Self"
    | err law.name.span s!"law {law.name.text}: its first parameter is a `Self`"
  let .mk fname _ fspan := first
  let params := law.params.drop 1 |>.map fun (.mk n t sp) => .mk n (substTy [("Self", selfTy)] t) sp
  let .mk stmts tail bsp := law.body
  let bind := Stmt.let_ (patPath fname) none (ex .selfValue fname.span) fspan
  return { isSpec := false, kind := .fn, name := ident (lawPrefix ++ law.name.text) law.name.span,
           selfParam := some { mode := .move, span := law.span }, params, ret := law.ret,
           body := .mk (bind :: stmts) tail bsp, span := law.span }

/-! ## Instances -/

/-- An impl of a pure trait, for the bounds of instances. -/
structure PureImpl where
  traitName : String
  item : ImplItem

/-- A (law, instance) the generated model checks. -/
structure Case where
  ctor : String
  law : FnItem
  inst : TypeExpr

instance : Inhabited Case :=
  let law : FnItem :=
    { isSpec := false, kind := .fn, name := default, selfParam := none, params := [],
      ret := default, body := default, span := default, typeParams := [] }
  ⟨{ ctor := "", law, inst := default }⟩

structure Desugar where
  file : File
  traits : List (String × TraitItem)
  impls : Array PureImpl := #[]

/-- Binds an impl's type parameters by matching its pattern `tyArgs` against `args`. -/
def bind (params : List Ident) (pats args : List TypeExpr) : Option TySub := Id.run do
  let names := params.map (·.text)
  let mut sub : TySub := []
  for (pat, arg) in pats.zip args do
    match pat with
    | .mk (.path ⟨[p], _⟩ []) _ =>
      if names.contains p.text then
        match sub.lookup p.text with
        | some prev => if tyText prev != tyText arg then return none
        | none => sub := sub ++ [(p.text, arg)]
        continue
      if tyText pat != tyText arg then return none
    | _ => if tyText pat != tyText arg then return none
  return some sub

/-- Whether `t` is an instance of an impl of `tr` whose bounds it meets. -/
def implementsAt (d : Desugar) : Nat → TypeExpr → String → Bool
  | 0, _, _ => false
  | f + 1, .mk (.path ⟨[h], _⟩ args) _, tr =>
    d.impls.any fun imp =>
      imp.traitName == tr && imp.item.ty.text == h.text && imp.item.tyArgs.length == args.length &&
      match bind imp.item.typeParams imp.item.tyArgs args with
      | some sub => imp.item.bounds.all fun b => b.traits.all fun bt =>
          match sub.lookup b.param.text with
          | some a => implementsAt d f a (pathText bt)
          | none => false
      | none => false
  | _ + 1, _, _ => false

/-- The declaration of the type or struct named `name`, if the file declares one. -/
def findDecl (file : File) (name : String) : Option Item :=
  file.items.find? fun
    | .type ti => ti.name.text == name
    | .struct s => s.name.text == name
    | _ => false

/-- Whether `t` has finitely many values, from the declarations of the file. -/
def finiteAt (file : File) : Nat → TypeExpr → Bool
  | 0, _ => false
  | f + 1, .mk k _ =>
    let rec_ := finiteAt file f
    match k with
    | .range .. => true
    | .anyTrait .. | .fnType .. => false
    | .tuple ts => ts.all rec_
    | .path ⟨[h], _⟩ args =>
      match h.text with
      | "Bool" => args.isEmpty
      | "Option" | "Set" | "Map" => !args.isEmpty && args.all rec_
      | name => match findDecl file name with
        | some (.type ti) =>
          let sub := paramsTo ti.typeParams args
          match ti.def_ with
          | .atoms => true
          | .alias a => rec_ (substTy sub a)
          | .variant cs => cs.all fun c => match c.payload with
            | .none => true
            | .positional ts => ts.all (rec_ <| substTy sub ·)
            | .named fs => fs.all (rec_ <| substTy sub ·.ty)
        | some (.struct s) =>
          let sub := paramsTo s.typeParams args
          s.fields.all (rec_ <| substTy sub ·.ty)
        | _ => false
    | .path .. => false

/-- Every (law, instance): the types written in the file's non-generic items that implement a
trait with laws and have finitely many values, in the order the file writes them. -/
def cases (d : Desugar) : Array Case := Id.run do
  let mut written : Array TypeExpr := #[]
  let mut seen : Std.HashSet String := {}
  let mut found : Array TypeExpr := #[]
  for item in d.file.items do
    let generic := match item with
      | .struct s => !s.typeParams.isEmpty
      | .type t => !t.typeParams.isEmpty
      | .impl i => !i.typeParams.isEmpty
      | .trait _ => true
      | _ => false
    if !generic then found := found ++ itemTys item
  -- Impls with no type parameters are instances even if no field names them.
  for imp in d.impls do
    if imp.item.typeParams.isEmpty then found := found.push (implType imp.item)
  for t in found do
    let text := tyText t
    if !seen.contains text then
      seen := seen.insert text
      written := written.push t
  let mut out : Array Case := #[]
  let mut ctors : Std.HashSet String := {}
  let sorted := d.traits.toArray.qsort (fun a b => a.1 < b.1)
  for (name, decl) in sorted do
    if decl.laws.isEmpty then continue
    for t in written do
      if !implementsAt d 33 t name || !finiteAt d.file 33 t then continue
      for law in decl.laws do
        let mut ctor := s!"{name}_{law.name.text}_{identText (tyText t)}"
        for _ in [0:checkDepth] do
          if !ctors.contains ctor then break
          ctor := ctor.push '_'
        ctors := ctors.insert ctor
        out := out.push { ctor, law, inst := t }
  return out

/-! ## Sizes -/

def intOfAt : Nat → Expr → Option Int
  | 0, _ => none
  | _ + 1, .mk (.int i) _ => some i
  | f + 1, .mk (.unary _ e) _ => (intOfAt f e).map (- ·)
  | _ + 1, _ => none

def intOf (e : Expr) : Option Int := intOfAt checkDepth e

/-- How many values the model's atom types have, and its and the file's integer constants. -/
structure Sizes where
  atoms : Std.HashMap String Nat := {}
  consts : Std.HashMap String Int := {}

def Sizes.of (entries : List ModelEntry) (file : File) : Sizes := Id.run do
  let mut s : Sizes := {}
  for item in file.items do
    if let .const c := item then
      if let some v := c.value.bind intOf then s := { s with consts := s.consts.insert c.name.text v }
  for e in entries do
    match e with
    | .atoms ty xs _ => s := { s with atoms := s.atoms.insert ty.text xs.length }
    | .const n v _ => if let some v := intOf v then s := { s with consts := s.consts.insert n.text v }
    | _ => pure ()
  return s

def Sizes.int (s : Sizes) (e : Expr) : Option Int :=
  match e with
  | .mk (.path ⟨[i], _⟩) _ => s.consts.get? i.text
  | _ => intOf e

def checkedMul (a b : Nat) : Option Nat := if a * b < u128 then some (a * b) else none

/-- `b ^ e` as Rust's `u128::checked_pow(u32::try_from(e)?)`. -/
def checkedPow (b e : Nat) : Option Nat :=
  if e ≥ 2 ^ 32 then none
  else if b ≤ 1 then some (b ^ e)
  else if e ≥ 128 then none
  else if b ^ e < u128 then some (b ^ e) else none

def prod (xs : List (Option Nat)) : Option Nat :=
  xs.foldlM (fun acc n => do checkedMul acc (← n)) 1

/-- How many values `t` has in a model with `sizes`, or `none` when that isn't known or is past
`u128`. A map's values are its partial functions, `(|V| + 1)^|K|`. -/
def sizeAt (file : File) (sizes : Sizes) : Nat → TypeExpr → Option Nat
  | 0, _ => none
  | f + 1, .mk k _ =>
    let rec_ := sizeAt file sizes f
    match k with
    | .range lo hi inc => do
      let lo ← sizes.int lo
      let hi ← sizes.int hi
      let n := hi - lo + (if inc then 1 else 0)
      return n.toNat
    | .anyTrait .. | .fnType .. => none
    | .tuple ts => prod (ts.map rec_)
    | .path ⟨[h], _⟩ args =>
      match h.text, args with
      | "Bool", [] => some 2
      | "Option", [a] => do let n ← rec_ a; if n + 1 < u128 then some (n + 1) else none
      | "Set", [a] => do checkedPow 2 (← rec_ a)
      | "Map", [k, v] => do
        let nv ← rec_ v
        if nv + 1 ≥ u128 then none
        checkedPow (nv + 1) (← rec_ k)
      | name, _ =>
        match sizes.atoms.get? name with
        | some n => some n
        | none => match findDecl file name with
          | some (.type ti) =>
            let sub := paramsTo ti.typeParams args
            match ti.def_ with
            | .atoms => none
            | .alias a => rec_ (substTy sub a)
            | .variant cs => cs.foldlM (fun acc c => do
                let n ← match c.payload with
                  | .none => some 1
                  | .positional ts => prod (ts.map (rec_ <| substTy sub ·))
                  | .named fs => prod (fs.map (rec_ <| substTy sub ·.ty))
                if acc + n < u128 then some (acc + n) else none) 0
          | some (.struct s) =>
            let sub := paramsTo s.typeParams args
            prod (s.fields.map (rec_ <| substTy sub ·.ty))
          | _ => none
    | .path .. => none

/-- A model's atoms, constants and type bindings, its bases' first. -/
def bindings (m : ModelItem) (file : File) : List ModelEntry := Id.run do
  let mut chain := [m]
  let mut cur := m
  for _ in [0:checkDepth] do
    let some base := cur.base | break
    let some b := file.items.findSome? (fun | .model b => if b.name.text == base.text then some b else none | _ => none)
      | break
    if chain.any (·.name.text == b.name.text) then break
    chain := chain ++ [b]
    cur := b
  let key : ModelEntry → String
    | .atoms ty _ _ => s!"type {ty.text}"
    | .type ty _ _ _ => s!"type {pathText ty}"
    | .const n _ _ => s!"const {n.text}"
    | _ => ""
  let mut out : Array ModelEntry := #[]
  for model in chain.reverse do
    for e in model.entries do
      let k := key e
      if k.isEmpty then continue
      out := out.filter (key · != k)
      out := out.push e
  return out.toList

/-! ## The laws model -/

/-- The names of the generated state type and its one field's variant type. -/
def stateName : String := "Laws"
def caseName : String := "Laws__Case"

/-- The items that check the laws: the state type, its impl, and one model per model of the file
that has a (law, instance) with few enough inputs. -/
def lawItems (d : Desugar) (cases : Array Case) (models : List ModelItem) : List Item := Id.run do
  let span := cases[0]!.law.span
  let st := ident stateName span
  let stTy := tyPath st span
  let case_ := ident caseName span
  let caseTy := tyPath case_ span
  let caseField := ident "case" span
  let wrap := fun (e : Expr) => match e with
    | .mk _ s => ex (.struct (path1 st) [] [(caseField, some e)] none) s
  let ctors := cases.toList.map fun c =>
    ({ name := ident c.ctor c.law.span, payload := .positional (List.replicate c.law.params.length c.inst),
       span := c.law.span } : CtorDecl)
  let tyItem := Item.type { name := case_, typeParams := [], def_ := .variant ctors, span }
  let stItem := Item.struct { name := st, typeParams := [], fields := [{ name := caseField, ty := caseTy, span }],
                              derived := [], span }
  -- `any a: T, b: T { Laws { case: Crdt_commutative_T(a, b) } }`, one per case.
  let arms := cases.map fun c =>
    let s := c.law.span
    let names := c.law.params.map paramName
    let binders := names.map fun n => Binder.mk (patPath n) (.type c.inst) s
    let args := names.map fun n => Arg.mk none (exPath n)
    let call := ex (.call (ex (.path (path1 (ident c.ctor s))) s) args) s
    ex (.any binders (.block (block (wrap call)))) s
  let next : FnItem :=
    { isSpec := false, kind := .action, name := ident "next" span, selfParam := some { mode := .move, span := span },
      params := [], ret := stTy, body := block (ex .selfValue span), span := span }
  let boolTy := tyPath (ident "Bool" span) span
  let mut fns : Array FnItem := #[next]
  for c in cases do
    let s := c.law.span
    let names := c.law.params.map paramName
    let pat := Pattern.mk (.positional (path1 (ident c.ctor s)) (names.map patPath)) s
    let call := ex (.method (ex (.path (path1 names.head!)) s) (ident (lawPrefix ++ c.law.name.text) c.law.name.span)
      ((names.drop 1).map fun n => Arg.mk none (exPath n))) s
    let arms := [Arm.mk pat call s] ++ (if cases.size > 1 then [Arm.mk (.mk .wild s) (ex (.bool true) s) s] else [])
    let scrutinee := ex (.field (ex .selfValue s) caseField) s
    let f : FnItem :=
      { isSpec := false, kind := .fn, name := ident c.ctor c.law.name.span,
        selfParam := some { mode := .move, span := s }, params := [], ret := boolTy,
        body := block (ex (.match_ scrutinee arms) s), span := s }
    fns := fns.push f
  let fnPath := fun (name : String) => ex (.path { segments := [st, ident name span], span }) span
  let mut lawsModels : Array Item := #[]
  for m in models do
    let entries := bindings m d.file
    let lawsName := s!"{m.name.text}_laws"
    let sizes := Sizes.of entries d.file
    let keep := (List.range cases.size).filter fun i =>
      let c := cases[i]!
      match (sizeAt d.file sizes 33 c.inst).bind (checkedPow · c.law.params.length) with
      | some k => k ≤ lawLimit
      | none => false
    if keep.isEmpty then continue
    let initName := s!"init_{m.name.text}"
    let f : FnItem :=
      { isSpec := false, kind := .action, name := ident initName m.name.span, selfParam := none,
        params := [], ret := stTy, body := block (ex (.any [] (.arms (keep.map (arms[·]!)))) span), span := span }
    fns := fns.push f
    let at_ := m.name.span
    let entries := entries ++ [
      .set (ident "init" at_) (fnPath initName) at_,
      .set (ident "next" at_) (fnPath "next") at_,
      .set (ident "invariants" at_) (ex (.seq (keep.map fun i => fnPath cases[i]!.ctor)) at_) at_]
    lawsModels := lawsModels.push (.model { name := ident lawsName at_, base := none, entries, span := m.span })
  let implItem := Item.impl { typeParams := [], bounds := [], traitPath := none, traitArgs := [], ty := st,
                              tyArgs := [], items := fns.toList, span }
  return [tyItem, stItem, implItem] ++ lawsModels.toList

/-! ## Fresh spans for the generated code

In the generated `Laws` methods every node carries its law's span, as Rust writes them, so one
span has several types. `check` reads the tree with each such node given a span of its own,
past any file's end (`freshBase` and up); the comparison with Rust (`surface rewrite`) keeps the
law's spans. Copied law bodies (`__law_*` methods) keep their spans: each is one body per
instance. -/

def freshBase : Nat := 2 ^ 40

abbrev F := StateM Nat

def freshSpan : F Span := modifyGet fun n => (⟨freshBase + 2 * n, freshBase + 2 * n + 1⟩, n + 1)

def freshIdent (i : Ident) : F Ident := return { i with span := ← freshSpan }

def freshPath (p : Path) : F Path := do
  let segments ← p.segments.mapM freshIdent
  return { segments, span := (segments.head?.map (·.span)).getD (← freshSpan) }

set_option linter.unusedVariables false in
mutual
  def freshPat (fuel : Nat) : Pattern → F Pattern :=
    match fuel with
    | 0 => pure
    | fuel + 1 => fun (.mk k _) => do
      let k ← match k with
        | .path p => pure (.path (← freshPath p))
        | .positional p ps => pure (.positional (← freshPath p) (← ps.mapM (freshPat fuel)))
        | k => pure k
      return .mk k (← freshSpan)

  def freshBlock (fuel : Nat) : Block → F Block :=
    match fuel with
    | 0 => pure
    | fuel + 1 => fun (.mk stmts tail _) => do
      return .mk stmts (← freshExpr fuel tail) (← freshSpan)

  def freshExpr (fuel : Nat) : Expr → F Expr :=
    match fuel with
    | 0 => pure
    | fuel + 1 => fun (.mk k _) => do
      let e := freshExpr fuel
      let k ← match k with
        | .path p => pure (.path (← freshPath p))
        | .call c as => pure (.call (← e c) (← as.mapM fun (.mk n v) => return .mk n (← e v)))
        | .method r m as => pure (.method (← e r) m (← as.mapM fun (.mk n v) => return .mk n (← e v)))
        | .struct p ts fs b => pure (.struct p ts (← fs.mapM fun (n, v) => return (n, ← v.mapM e)) (← b.mapM e))
        | .field b f => pure (.field (← e b) f)
        | .seq xs => pure (.seq (← xs.mapM e))
        | .block b => pure (.block (← freshBlock fuel b))
        | .match_ sc arms => pure (.match_ (← e sc) (← arms.mapM fun (.mk p b _) => do
            return .mk (← freshPat fuel p) (← e b) (← freshSpan)))
        | .any bs body =>
          let bs ← bs.mapM fun (.mk p d _) => do return .mk (← freshPat fuel p) d (← freshSpan)
          match body with
          | .arms xs => pure (.any bs (.arms (← xs.mapM e)))
          | .block b => pure (.any bs (.block (← freshBlock fuel b)))
        | k => pure k
      return .mk k (← freshSpan)
end

/-- `items` (what `lawItems` writes) with fresh spans in the `Laws` methods' bodies and the laws
models' settings. -/
def freshen (items : List Item) : List Item :=
  (items.mapM (m := F) fun (it : Item) => match it with
    | .impl i => do
      let fs ← i.items.mapM fun f => do
        if f.name.text.startsWith lawPrefix then return f
        return { f with body := ← freshBlock checkDepth f.body }
      return Item.impl { i with items := fs }
    | .model m => do
      let es ← m.entries.mapM fun
        | .set k v sp => do return .set k (← freshExpr checkDepth v) sp
        | e => pure e
      return Item.model { m with entries := es }
    | it => pure it).run' 0

/-! ## The desugar -/

/-- Refuses `any P` and `type P = ..` for a pure trait `P`: it is a bound, never a value. -/
def checkUses (d : Desugar) : R Unit := do
  for item in d.file.items do
    for t in itemTys item do
      if let .mk (.anyTrait p _) _ := t then
        let name := pathText p
        if (d.traits.lookup name).isSome then
          err p.span s!"{name} is a pure trait: a bound (`impl<T: {name}> ..`), not a value type (`any {name}`)"
  for item in d.file.items do
    if let .model m := item then
      for e in m.entries do
        if let .type ty _ _ span := e then
          if (d.traits.lookup (pathText ty)).isSome then
            err span s!"{pathText ty} is a pure trait: a model doesn't bind it"

def boundsHint : String := "bounds go on an impl of a pure trait: `impl<T: Crdt> Crdt for Lww<T>`"

/-- `file` with its pure traits read away, or `none` when it declares none. With `fresh`, the
generated `Laws` code has spans of its own (`freshen`); without, Rust's. -/
def desugar (file : File) (fresh : Bool := false) : R (Option File) := do
  -- Rust collects the pure traits into a map: a later trait of the same name wins.
  let traits := file.items.foldl (fun acc it => match it with
    | .trait t => if isPure t then (t.name.text, t) :: acc.filter (·.1 != t.name.text) else acc
    | _ => acc) []
  for item in file.items do
    if let .trait t := item then
      if t.keyword == .effect then
        if file.items.any (fun
            | .trait other => other.keyword == .trait && other.name.text == t.name.text
            | _ => false) then
          err t.name.span s!"{t.name.text} is declared as both trait and effect"
        if let some l := t.laws.head? then
          err l.name.span s!"{t.name.text} is an effect, which has no laws: a trait of `fn`s and laws is `trait {t.name.text}`"
        continue
      if !t.laws.isEmpty && !t.typeParams.isEmpty then
        err t.name.span s!"{t.name.text}: a trait with laws can't have type parameters"
      if !t.laws.isEmpty && !pureMembers t then
        err ((t.laws.head?.map (·.name.span)).getD t.name.span) s!"{t.name.text} has laws, so it is pure: its members are `fn`s that take `self` or no `self`, not `action`s or `&self` reads"
  if traits.isEmpty then
    let bounded := file.items.findSome? fun | .impl i => i.bounds.head? | _ => none
    if let some b := bounded then err b.param.span "a bound names a pure trait: a trait of `fn`s and laws"
    return none
  let mut d : Desugar := { file, traits }
  checkUses d
  let mut heads : List (String × String) := []
  let mut out : Array Item := #[]
  for item in file.items do
    let .impl i := item | out := out.push item; continue
    for b in i.bounds do
      unless i.typeParams.any (·.text == b.param.text) do
        err b.param.span s!"{b.param.text} is not a type parameter of this impl"
      for t in b.traits do
        if t.segments.length != 1 || (traits.lookup (pathText t)).isNone then
          err t.span s!"{pathText t} is not a pure trait of this file"
    let decl? := match i.traitPath with
      | some tr@⟨[_], _⟩ => (traits.lookup (pathText tr)).map (tr, ·)
      | _ => none
    let some (tr, decl) := decl?
      | if let some b := i.bounds.head? then err b.param.span boundsHint
        out := out.push item; continue
    unless i.traitArgs.isEmpty do err tr.span s!"{decl.name.text} takes no type arguments"
    if heads.contains (decl.name.text, i.ty.text) then
      err i.ty.span s!"a second impl of {decl.name.text} for {i.ty.text}: a type has at most one impl of a trait"
    heads := (decl.name.text, i.ty.text) :: heads
    conforms decl i
    let selfTy := implType i
    let mut items := i.items
    for law in decl.laws do
      items := items ++ [← lawMethod law selfTy]
    let i := { i with items }
    d := { d with impls := d.impls.push { traitName := decl.name.text, item := i } }
    -- The bounds stay: an instance gets the impl only when it meets them.
    out := out.push (.impl { i with traitPath := none })
  let models := file.items.filterMap fun | .model m => some m | _ => none
  let cs := cases d
  let kept := out.filter fun | .trait t => (traits.lookup t.name.text).isNone | _ => true
  if cs.isEmpty then return some ⟨kept.toList⟩
  let names := models.map (·.name.text)
  for m in models do
    let name := s!"{m.name.text}_laws"
    if names.contains name then
      err m.name.span s!"{name} is the model that checks {m.name.text}'s laws: rename it"
  let laws := lawItems d cs models
  return some ⟨kept.toList ++ (if fresh then freshen laws else laws)⟩

/-- `file` as `check` reads it: pure traits read away (`desugar`, with fresh spans in the
generated code), the file itself when it declares none. -/
def read (file : File) : R File := return (← desugar file (fresh := true)).getD file

end Surface.Pure
