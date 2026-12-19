import Std.Data.HashMap
import Std.Data.HashSet
import Surface.Check.BoundSyntax
import Surface.Effects
import Surface.Pure

/-!
# `check`: names and types of the `.spock` surface (F0019 S2)

The static semantics of a model: which source graphs and models are well formed, and the type of
every expression. It follows `spock_types::lower` (the Vrai repo's `spock/crates/spock_types`)
pass for pass and rule for rule, without building IR: where `lower.rs` decides a type from the
IR it built (a literal, a negated literal), `check` keeps the same fact beside the type (`V`).

`check` is an executable definition, in the sense of F0019 §"Semantic decisions" 1: the
algorithm is the definition. D0 compares its verdict with `lower.rs`'s on the corpus; D0.5
compares the types.

Mirrored: the source graph's units and `use` givens; model inheritance; types, aliases, ranges,
`Option`, structs, variants and atoms; constants and their order; functions, actions, methods
and derived fields; every expression form, bidirectionally with `lower.rs`'s expected types,
`Nat` boundaries, sibling widening and `Option` coercions; patterns and Maranget's
exhaustiveness; action steps; model settings; temporal formulas and fairness; refinements; the
recursive-action check.

Not mirrored (each only rejects, so `check` accepts a superset): the effect checks (see
`Surface.Effects`); `crate::order::order_consts` (constants whose values call functions that read
later constants); `Program::probability_model`; the `log` action's call-chain shape; the depth
bounds of branching and past formulas; nesting-depth limits (`MAX_EXPR_DEPTH`).
-/

namespace Surface.Check
open Surface

/-! ## Types -/

/-- A type, as `spock_ir::Type` with interned ids replaced by structure: `Option<T>` is its own
constructor (`lower.rs` makes one variant per inner type), and a range's bounds are keys in `St.boundExprs`.
Display names are kept separately in `St.boundNames`. -/
inductive Ty where
  | bool | int | nat
  | range (lo hi : String)
  | def_ (id : Nat)
  | option (inner : Ty)
  | set (t : Ty)
  | seq (t : Ty)
  | map (k v : Ty)
  | tuple (ts : List Ty)
  | rational | float (bits : Nat) | char | str
  | bv (signed : Bool) (bits : Nat)
  deriving Inhabited, Repr

-- Deriving BEq for the nested occurrence in tuple would make the comparison
-- partial. Recurse on the first type and its list of tuple elements together.
mutual
def instBEqTy.beq : Ty → Ty → Bool
  | .bool, .bool | .int, .int | .nat, .nat => true
  | .range l h, .range l' h' => l == l' && h == h'
  | .def_ i, .def_ j => i == j
  | .option a, .option b | .set a, .set b | .seq a, .seq b => instBEqTy.beq a b
  | .map k v, .map k' v' => instBEqTy.beq k k' && instBEqTy.beq v v'
  | .tuple xs, .tuple ys => instBEqTy.beqList xs ys
  | .rational, .rational | .char, .char | .str, .str => true
  | .float w, .float v => w == v
  | .bv s w, .bv s' w' => s == s' && w == w'
  | _, _ => false

def instBEqTy.beqList : List Ty → List Ty → Bool
  | [], [] => true
  | a :: as_, b :: bs => instBEqTy.beq a b && instBEqTy.beqList as_ bs
  | _, _ => false
end

instance instBEqTy : BEq Ty := ⟨instBEqTy.beq⟩

theorem Ty.beq_iff_eq (a b : Ty) : (a == b) = true ↔ a = b := by
  change instBEqTy.beq a b = true ↔ a = b
  revert b
  apply Ty.rec (motive_1 := fun x => ∀ y, instBEqTy.beq x y = true ↔ x = y)
      (motive_2 := fun xs => ∀ ys, instBEqTy.beqList xs ys = true ↔ xs = ys) <;>
    intros <;> rename_i y <;> cases y <;> simp_all [instBEqTy.beq, instBEqTy.beqList]

instance : LawfulBEq Ty where
  rfl := (Ty.beq_iff_eq _ _).2 rfl
  eq_of_beq := (Ty.beq_iff_eq _ _).1

structure Field where
  name : String
  ty : Ty
  deriving Inhabited

structure Ctor where
  name : String
  fields : List Field
  deriving Inhabited

inductive DefKind where
  | atoms (names : List String)
  | abstract
  | struct (fields : List Field)
  | variant (ctors : List Ctor)
  deriving Inhabited

structure TypeDef where
  name : String
  kind : DefKind
  deriving Inhabited

inductive TypeName where
  | def_ (id : Nat)
  /-- An alias, or a type a `use` gives, with the unit whose names its target means. -/
  | alias (target : TypeExpr) (unit : Nat)

instance : Inhabited File := ⟨⟨[]⟩⟩
instance : Inhabited FnItem :=
  ⟨{ isSpec := false, kind := .fn, name := default, selfParam := none, params := [], ret := default,
     body := default, span := default }⟩

inductive Callable where
  | fn (params : List Ty) (ret : Ty)
  | action (params : List Ty) (ret : Ty)
  | formula (item : FnItem) (fairness : Bool) (unit : Nat)
  deriving Inhabited

def bvType? (s : String) : Option Ty :=
  let signed? := if s.startsWith "u" then some false else if s.startsWith "i" then some true else none
  signed?.bind fun signed =>
    match (s.drop 1).toString with
    | "8" => some (.bv signed 8) | "16" => some (.bv signed 16)
    | "32" => some (.bv signed 32) | "64" => some (.bv signed 64)
    | _ => none

/-- A fixed-width literal's type: digits, then `u8`..`i64`. -/
def bvLiteral? (raw : String) : Option Ty :=
  let suffix := raw.dropWhile (fun c => c != 'u' && c != 'i')
  bvType? suffix.toString

/-! ## State -/

structure Diag where
  file : Option String := none
  span : Span
  msg : String
  deriving Repr, Inhabited

structure SrcUnit where
  file : File
  path : String
  pre : String
  used : Option (UseItem × Nat)
  uses : List (String × Nat)

instance : Inhabited SrcUnit := ⟨⟨default, "", "", none, []⟩⟩

structure ResolvedModel where
  name : Ident
  span : Span
  entries : List ModelEntry

instance : Inhabited ResolvedModel := ⟨⟨default, default, []⟩⟩

structure ConstDef where
  item : ConstItem
  unit : Nat
  value : Option Expr
  valueUnit : Nat
  fromModel : Bool

instance : Inhabited ConstItem := ⟨⟨default, default, none, default⟩⟩
instance : Inhabited ConstDef := ⟨⟨default, 0, none, 0, false⟩⟩

inductive Ctx where
  | fn | action
  | const (model : Bool)
  | formula
  deriving BEq, Inhabited

/-- Like Rust's `Opaque`, this tracks the trait used for dispatch separately
from the concrete type. Tuple components can carry different traits. -/
inductive Opaque where
  | none
  | iface (name : String)
  | tuple (items : List Opaque)
  deriving Inhabited

def Opaque.pack (items : List Opaque) : Opaque :=
  if items.all (fun | .none => true | _ => false) then .none else .tuple items

def Opaque.component (value : Opaque) (i : Nat) : Opaque :=
  match value with
  | .tuple items => items[i]?.getD .none
  | _ => .none

/-- `type_expr_opaque` on the supported local, non-generic trait fragment. -/
def Opaque.ofType (t : TypeExpr) (self : Opaque := .none) : Opaque := go checkDepth t
where
  go : Nat → TypeExpr → Opaque
    | 0, _ => .none
    | _ + 1, .mk (.path ⟨[i], _⟩ []) _ => if i.text == "Self" then self else .none
    | _ + 1, .mk (.anyTrait ⟨[i], _⟩ []) _ => .iface i.text
    | n + 1, .mk (.tuple ts) _ => .pack (ts.map (go n))
    | _ + 1, _ => .none

structure Body where
  /-- Innermost scope first, latest binding first. Each local retains its concrete
  type and, for an opaque receiver, the plain trait used for method lookup. -/
  scopes : List (List (String × Ty × Opaque)) := [[]]
  hasSelf : Bool := false
  selfTy : Ty := .bool
  owner : Option Ty := none
  ctx : Ctx
  deriving Inhabited

/-- What a name in an expression is (F0019 S4e: the translator reads `check`'s resolution). -/
inductive Res where
  | local_ (name : String)
  | const (key : String)
  /-- Atom `idx` of the type `tid`. -/
  | atom (tid idx : Nat)
  /-- Constructor `idx` of the variant `vt`. -/
  | ctor (vt : Ty) (idx : Nat)
  /-- A function or action, by its key. -/
  | fn (key : String)
  deriving Inhabited, Repr, BEq

/-- A monomorphised method whose body is checked after its signature is declared
(`generics::MonoBody`): an inherent method of a generic struct's instance, or of a built-in
type or alias (pure traits). -/
structure Pending where
  unit : Nat
  owner : Ty
  key : String
  item : FnItem
  subst : List (String × Ty)

/-- A refinement `refines Spec via map` as `check` resolved it: the spec's settings, its unit,
its state type, the keys of its `init` and `next`, and the mapping's key. -/
structure RefineRec where
  settings : List (String × Expr)
  unit : Nat
  state : Ty
  init : String
  next : String
  map : String
  deriving Inhabited

/-- Independent recording tables may legitimately use the same source span. -/
inductive TypeSite where
  | expression | pattern | coercion
  deriving BEq, Hashable

/-- Provenance of the retained expression. Only type parameters actually
read in an endpoint affect its identity. The owner is for recording reads. -/
structure BoundInfo where
  display : String
  owner : String
  subst : List (String × Ty)
  selfTy? : Option Ty

/-- A test pattern can introduce a local even on a variant. Preserve the
decision from the visit, before later declarations complete the variant. -/
inductive PatternRole where
  | binding
  | ctor (owner : Ty) (index : Nat)
  deriving BEq, Repr

structure St where
  units : Array SrcUnit
  cur : Nat := 0
  model : ResolvedModel
  types : Array TypeDef := #[]
  /-- The unit that declares each type of `types`, by id. -/
  typeUnits : Array Nat := #[]
  /-- How a reader numbers each type of atoms, by its atoms: from the base given, else from 0
  (the translator under a symmetry, as `Elab.symBlocks`). `check` leaves it empty. -/
  atomBases : List (List String × Nat) := []
  /-- The model's bound interfaces, as `elab`'s effect form reads them: each interface, its
  handler struct, and the interface's operations in order (recorded only). -/
  effects : List (String × String × List String) := []
  /-- Types a reader lays out as a Boolean: in the effect form, the handlers' structs outside
  their own actions, whose values are handles (`FxModel.preE`). `check` leaves it empty. -/
  opaqueTys : List Nat := []
  /-- Actions a reader keeps as operations, by key, with the operation's name: in the effect
  form, the bound handlers' actions called from outside them. `check` leaves it empty. -/
  fxOps : List (String × String) := []
  /-- The model's refinements, in order (recorded only). -/
  refined : Array RefineRec := #[]
  names : Std.HashMap String TypeName := {}
  aliasStack : List String := []
  aliasTys : Std.HashMap String Ty := {}
  ctors : Std.HashMap String (List (Nat × Nat)) := {}
  consts : Std.HashMap String ConstDef := {}
  constOrder : List String := []
  constTys : Std.HashMap String Ty := {}
  constStack : List String := []
  atoms : Std.HashMap String (List (Nat × Nat)) := {}
  /-- Local plain trait selections. A shared concrete type need not imply shared methods. -/
  plain : Effects.Subst := []
  plainFields : Std.HashMap (Nat × String) Opaque := {}
  plainReturns : Std.HashMap String Opaque := {}
  callables : Std.HashMap String Callable := {}
  /-- Specialized method keys, newest first. Unlike ordinary callable
  declarations these cannot be enumerated by fnItems after pending drains. -/
  callableOrder : List String := []
  specs : Std.HashMap String (SpecItem × Nat) := {}
  /-- Derived fields: owner type, name, the method's key, and type. -/
  derived : List (Nat × String × String × Ty) := []
  body : Body := { ctx := .fn }
  /-- `self_ty`: the type `Self` names, inside an `impl` (its signatures and bodies). -/
  selfTy? : Option Ty := none
  /-- The callable whose body is being checked, for the recursive-action check. -/
  within : Option String := none
  /-- For each callable, the callables its body calls, asks `enabled` of, or steps. -/
  refs : Std.HashMap String (List String) := {}
  /-- For each action, the actions its body takes steps of. -/
  stepped : Std.HashMap String (List String) := {}
  /-- Each range bound's name, as the first constant `lower.rs` made for it is named. -/
  boundNames : Std.HashMap String BoundInfo := {}
  /-- Every expression's type, with its file and span, when `record` (D0.5). -/
  record : Bool := false
  /-- Extra 0.18 typing rules for the differential only. Proof front ends leave this off. -/
  staticOnly : Bool := false
  typed : Array (String × Span × Ty) := #[]
  /-- Every expression's type by its unit and span, when `record`: what `elab` reads (S4e).
  Two expressions of one unit at one span with different types are an error, so this is a
  function of the tree. -/
  tyAt : Std.HashMap (Nat × Nat × Nat) Ty := {}
  /-- The model's state type. -/
  stateTy : Option Ty := none
  /-- Every name's resolution by its unit and span, when `record`. -/
  resAt : Std.HashMap (Nat × Nat × Nat) Res := {}
  /-- Every function and action, by its key, with its unit. -/
  fnDefs : Std.HashMap String (FnItem × Nat) := {}
  /-- Each range bound (a key of `Ty.range`): its expression, the unit whose names it uses,
  and whether the bound is that expression minus one (an exclusive upper bound). -/
  boundExprs : Std.HashMap String (Expr × Nat × Bool) := {}
  /-- The type of each binder's pattern, by (unit, span), when `record`. -/
  patTy : Std.HashMap (Nat × Nat × Nat) Ty := {}
  /-- Where a value meets an expected type it is coerced to (`coerce_expr`), by (unit, span):
  that type, when `record`. A literal `>= 0` meeting a `Nat` is retyped instead (`tyAt`).
  What the translator reads to put spock's `ToNat` where spock does (RFD0018). -/
  wantAt : Std.HashMap (Nat × Nat × Nat) Ty := {}
  /-- What the model's `expect` setting says, as text. -/
  expect : String := "ok"
  /-- The type parameters' types, inside a generic item's instance (`ty_subst`). -/
  tySubst : List (String × Ty) := []
  /-- Generic `type` items and `struct`s by key, with their unit; their instances by key and
  type arguments, each instance's origin, and the instances whose impls are declared. -/
  genericTypes : Std.HashMap String (TypeItem × Nat) := {}
  genericStructs : Std.HashMap String (StructItem × Nat) := {}
  /-- Inherent impls of generic structs by the struct's key, with their unit. -/
  genericImpls : Std.HashMap String (List (Nat × ImplItem)) := {}
  /-- Inherent impls on a built-in type or an alias (pure traits), with their unit. -/
  builtinImpls : List (Nat × ImplItem) := []
  monoTypes : List ((String × List Ty) × Ty) := []
  monoStack : List (String × List Ty) := []
  monoOrigin : Std.HashMap Nat (String × List Ty) := {}
  monoDone : List Nat := []
  pending : List Pending := []
  /-- Inside a monomorphised body: it is checked once per instance, so one span can have
  several types, and `tyAt`, `resAt` and `patTy` (one entry per span) skip it. -/
  inMono : Bool := false
  /-- Inside a body the pure-trait desugar wrote (`lawCopy`): its spans are its law's, so
  nothing in it is recorded. -/
  synthetic : Bool := false
  /-- Inside those bodies (`inMono` or `synthetic`), when `record`: each expression's type, name
  resolution and pattern type by the enclosing function instance's key (`within`), unit and
  span, for the typed translator. The first record of a key wins; `monoClash` lists the keys
  where a later expression's type differed (the generated `Laws` methods, whose expressions
  all carry their law's span). -/
  monoTy : Std.HashMap (String × Nat × Nat × Nat) Ty := {}
  monoRes : Std.HashMap (String × Nat × Nat × Nat) Res := {}
  monoPat : Std.HashMap (String × Nat × Nat × Nat) Ty := {}
  /-- `wantAt` inside a function instance, by (instance key, unit, lo, hi). -/
  monoWant : Std.HashMap (String × Nat × Nat × Nat) Ty := {}
  monoClash : Std.HashSet (String × Nat × Nat × Nat) := {}
  /-- Conflicting resolutions are sticky, including when the original value is
  restored. Ordinary writes use none, instance writes use their exact key. -/
  resClash : Std.HashSet (Option String × Nat × Nat × Nat) := {}
  /-- Only for comparisons with Spock built with experimental-upstream. -/
  structLets : Bool := false
  /-- A conflicting type, pattern or destination survives restoring the old value.
  Keep this separate from the resolution history at the same span. -/
  typeClash : Std.HashSet (TypeSite × Option String × Nat × Nat × Nat) := {}
  /-- The pattern's own span, including synthesized shorthand. -/
  patternRoles : Std.HashMap (Option String × Nat × Nat × Nat) (Ty × PatternRole) := {}

/-- As with recordBound, retain the first observation. Reusing a range
must not replace its original occurrence or its recording owner. -/
def St.observePattern (s : St) (sp : Span) (t : Ty) (role : PatternRole) :=
  if !s.record then s.patternRoles else
  let owner := if s.inMono || s.synthetic then s.within else none
  s.patternRoles.insertIfNew (owner,s.cur,sp.lo,sp.hi) (t,role)

/-- Compare before insertion, in the table that actually receives the write.
A nonnegative literal narrows in place, so the expected predecessor there
is its own inferred type. Everywhere else it is the new value. -/
def St.afterType (s : St) (table : TypeSite) (owner : Option String) (sp : Span) (expected : Ty) :=
  let k := (s.cur, sp.lo, sp.hi)
  let old := match table, owner with
    | .expression, none => s.tyAt.get? k
    | .expression, some f => s.monoTy.get? (f, k)
    | .pattern, none => s.patTy.get? k
    | .pattern, some f => s.monoPat.get? (f, k)
    | .coercion, none => s.wantAt.get? k
    | .coercion, some f => s.monoWant.get? (f, k)
  if old.any (· != expected) then s.typeClash.insert (table, owner, k) else s.typeClash

/-- Keep this reducible so scope and type updates commute with recording
by projection. Only the two resolution tables and their history matter. -/
abbrev St.afterRes (s : St) (owner : Option String) (u lo hi : Nat) (r : Res) :=
  let old := match owner with
    | none => s.resAt.get? (u, lo, hi)
    | some k => s.monoRes.get? (k, u, lo, hi)
  if old.any (· != r) then s.resClash.insert (owner, u, lo, hi) else s.resClash


abbrev M := StateT St (Except Diag)


def err {α} (span : Span) (msg : String) : M α := throw { span, msg }

/-- `err` at `M Unit`, for `unless` and `if` without `else`. -/
def bad (span : Span) (msg : String) : M Unit := err span msg

def unit : M SrcUnit := do let s ← get; return s.units[s.cur]!

/-- Records what the name at `sp` resolves to, when `record`. -/
def noteRes (sp : Span) (r : Res) : M Unit := do
  let s ← get
  if !s.record then return
  if s.inMono || s.synthetic then
    if let some k := s.within then
      set { s with monoRes := s.monoRes.insertIfNew (k, s.cur, sp.lo, sp.hi) r,
                   resClash := s.afterRes (some k) s.cur sp.lo sp.hi r }
  else set { s with resAt := s.resAt.insert (s.cur, sp.lo, sp.hi) r,
                    resClash := s.afterRes none s.cur sp.lo sp.hi r }

/-- Records the type of the pattern at `sp`, when `record`. -/
def notePat (sp : Span) (t : Ty) : M Unit := do
  let s ← get
  if !s.record then return
  if s.inMono || s.synthetic then
    if let some k := s.within then
      set { s with monoPat := s.monoPat.insertIfNew (k, s.cur, sp.lo, sp.hi) t,
                   typeClash := s.afterType .pattern (some k) sp t }
  else set { s with patTy := s.patTy.insert (s.cur, sp.lo, sp.hi) t,
                    typeClash := s.afterType .pattern none sp t }

def q (name : String) : M String := return (← unit).pre ++ name

/-- Runs `f` with `u`'s names, and puts an error without a file in `u`'s file. -/
def inUnit {α} (u : Nat) (f : M α) : M α := do
  let outer := (← get).cur
  modify fun s => { s with cur := u }
  let path := (← get).units[u]!.path
  let r ← tryCatch f fun d => do
    modify fun s => { s with cur := outer }
    throw (if d.file.isNone then { d with file := some path } else d)
  modify fun s => { s with cur := outer }
  return r

def pathText (p : Path) : String := "::".intercalate (p.segments.map (·.text))

/-- The unit a path's leading `use` names lead to, and the rest of the path. -/
def scopedPath (p : Path) : M (Nat × List Ident) := do
  let s ← get
  let rec go (u : Nat) : List Ident → Nat × List Ident
    | r@(h :: t@(_ :: _)) => match s.units[u]!.uses.lookup h.text with
      | some c => go c t
      | none => (u, r)
    | r => (u, r)
  return go s.cur p.segments

def implOwner (ty iface : String) : String := s!"<{ty} as {iface}>"

def qualify (p : Path) : M String := do
  let (u, rest) ← scopedPath p
  if u == 0 then
    if let [i, m] := rest then
      if let some t := (← get).plain.lookup i.text then
        return s!"{implOwner t i.text}::{m.text}"
  return (← get).units[u]!.pre ++ "::".intercalate (rest.map (·.text))

def defOf (id : Nat) : M TypeDef := return (← get).types[id]!

def showTy (t : Ty) : M String := do
  match t with
  | .bool => return "Bool" | .int => return "Int" | .nat => return "Nat"
  | .rational => return "Rational"
  | .float w => return s!"f{w}"
  | .char => return "Char"
  | .str => return "String"
  | .bv s b => return s!"{if s then "i" else "u"}{b}"
  | .range lo hi =>
    let n := (← get).boundNames
    let display := fun k => ((n.get? k).map (·.display)).getD k
    return s!"{display lo}..={display hi}"
  | .def_ id => return (← defOf id).name
  | .option i => return s!"Option<{← showTy i}>"
  | .set t => return s!"Set<{← showTy t}>"
  | .seq t => return s!"Seq<{← showTy t}>"
  | .map k v => return s!"Map<{← showTy k}, {← showTy v}>"
  | .tuple ts => return s!"({", ".intercalate (← ts.mapM showTy)})"

def showQ (t : Ty) : M String := return s!"`{← showTy t}`"

def isInt : Ty → Bool
  | .int | .range .. | .nat => true
  | _ => false

def isDecimal : Ty → Bool
  | .rational | .float _ => true
  | _ => false

def floatWidth? : String → Option Nat
  | "f8" => some 8 | "f16" => some 16 | "f32" => some 32 | "f64" => some 64
  | _ => none

def scalarType? (name : String) : M (Option Ty) := do
  let st ← get
  let key ← q name
  if !st.staticOnly || st.names.contains key || st.genericTypes.contains key ||
      st.genericStructs.contains key || (st.tySubst.lookup name).isSome then return none
  return match name with
    | "Rational" => some .rational
    | "String" => some .str
    | "Char" => some .char
    | _ => (floatWidth? name).map Ty.float

/-- Type a parser decimal without rounding through the host's floating point.
Rational.parse_decimal scales in i128, then requires both reduced parts to fit i64. -/
def decimalType? (raw : String) (want : Option Ty) : Option Ty := do
  let (body, width) ← match (raw.replace "_" "").splitOn "f" with
    | [body] => some (body, none)
    | [body, w] => do pure (body, some (← floatWidth? ("f" ++ w)))
    | _ => none
  let (mantissa, exponent) ← match (body.replace "E" "e").splitOn "e" with
    | [m] => some (m, (0 : Int))
    | [m, e] => do
      let e := if e.startsWith "+" then (e.drop 1).toString else e
      pure (m, ← e.toInt?)
    | _ => none
  -- The parser folds a leading minus into the Float token, including in
  -- Rational context. Keep its sign for the asymmetric signed i64 limits.
  let negative := mantissa.startsWith "-"
  let magnitude := if negative then (mantissa.drop 1).toString else mantissa
  let (whole, frac) ← match magnitude.splitOn "." with
    | [w] => some (w, "")
    | [w, f] => some (w, f)
    | _ => none
  guard (!whole.isEmpty && whole.toList.all Char.isDigit && frac.toList.all Char.isDigit)
  if want == some .rational then
    guard (width.isNone && exponent >= -(2^31) && exponent < 2^31)
    let digits := (frac.toList.reverse.dropWhile (· == '0')).reverse
    let n ← (whole ++ String.ofList digits).toNat?
    if n != 0 then
      let scale := exponent - Int.ofNat digits.length
      guard (scale.natAbs <= 38)
      let num := n * 10 ^ scale.toNat
      let den := 10 ^ (-scale).toNat
      guard (num < 2^127)
      let common := Nat.gcd num den
      let limit : Nat := if negative then 2^63 else 2^63 - 1
      guard (num / common <= limit && den / common < 2^63)
    return .rational
  let fallback := match want with | some (.float w) => w | _ => 64
  return .float (width.getD fallback)

def isBv : Ty → Bool
  | .bv .. => true
  | _ => false

/-- Whether the integer `n` is a value of the fixed-width type `t`. -/
def bvFits : Ty → Int → Bool
  | .bv false w, n => decide (0 ≤ n ∧ n < 2 ^ w)
  | .bv true w, n => decide (-(2 ^ (w - 1) : Int) ≤ n ∧ n < 2 ^ (w - 1))
  | _, _ => false

/-- `fixed_width_literal`: the fixed-width type an unsuffixed literal `n` takes from `want`,
if `want` is one. A value outside the type is an error, as `300u8` is. -/
def bvWant (n : Int) (want : Option Ty) (span : Span) : M (Option Ty) := do
  match want with
  | some t@(.bv ..) =>
    unless bvFits t n do bad span s!"integer {n} does not fit in {← showTy t}"
    return some t
  | _ => return none

/-- `untyped_literal`: an integer literal without a suffix, or one negated. -/
def untypedLiteral : Expr → Bool
  | .mk (.int _) _ => true
  | .mk (.unary .neg (.mk (.int _) _)) _ => true
  | _ => false

/-- `literal_set`: a set literal of untyped literals, `{1, 8}`. -/
def literalSet : Expr → Bool
  | .mk (.set items) _ => !items.isEmpty && items.all untypedLiteral
  | _ => false

def structFields (t : Ty) : M (Option (Nat × List Field)) := do
  match t with
  | .def_ id => match (← defOf id).kind with
    | .struct fs => return some (id, fs)
    | _ => return none
  | _ => return none

/-- A variant's constructors; `Option<T>` is `None | Some(T)`. -/
def variantCtors (t : Ty) : M (Option (List Ctor)) := do
  match t with
  | .option i => return some [⟨"None", []⟩, ⟨"Some", [⟨"0", i⟩]⟩]
  | .def_ id => match (← defOf id).kind with
    | .variant cs => return some cs
    | _ => return none
  | _ => return none

/-- `Type::Def`'s name, for method keys. -/
def defName? (t : Ty) : M (Option String) := do
  match t with
  | .def_ id => return some (← defOf id).name
  | _ => return none

/-! ## Compatibility, `Nat` and coercions (lower.rs `compatible`, `needs_coerce`, nat.rs) -/

def narrowsToNat (from_ to : Ty) : Bool :=
  (match from_ with | .int | .range .. => true | _ => false) && to == .nat

mutual
def needsCoerce (from_ to : Ty) : Bool :=
  if from_ == to then false
  else if narrowsToNat from_ to then true
  else match from_, to with
    | .option _, .option _ => true
    | .set a, .set b | .seq a, .seq b => needsCoerce a b
    | .map k1 v1, .map k2 v2 => needsCoerce k1 k2 || needsCoerce v1 v2
    | .tuple as_, .tuple bs => as_.length == bs.length && needsCoerceAny as_ bs
    | _, _ => false
/-- Some pair of the two lists, zipped, needs a coercion. -/
def needsCoerceAny : List Ty → List Ty → Bool
  | a :: as_, b :: bs => needsCoerce a b || needsCoerceAny as_ bs
  | _, _ => false
end

/-- The type of `coerce_expr(e, want)` when `e` has type `from_`. -/
def coerceTy (from_ want : Ty) : Ty :=
  if !needsCoerce from_ want then from_
  else if narrowsToNat from_ want then .nat
  else match from_, want with
    | .option _, .option _ | .tuple _, .tuple _ | .set _, .set _ | .map .., .map .. => want
    | _, _ => from_

mutual
def compatible (from_ to : Ty) : Bool :=
  if from_ == to then true
  else match from_, to with
    | a, b => if isInt a && isInt b then true else match a, b with
      | .option ia, .option ib => compatible ia ib
      | .set a, .set b => compatible a b
      | .seq a, .seq b => compatible a b && !needsCoerce a b
      | .map ka va, .map kb vb => compatible ka kb && !needsCoerce ka kb && compatible va vb
      | .tuple as_, .tuple bs => as_.length == bs.length && compatibleAll as_ bs
      | _, _ => false
/-- Every pair of the two lists, zipped, is compatible. -/
def compatibleAll : List Ty → List Ty → Bool
  | a :: as_, b :: bs => compatible a b && compatibleAll as_ bs
  | _, _ => true
end

/-- `Nat` read as `Int`, everywhere (nat.rs `sibling_ty`). -/
def siblingTy : Ty → Ty
  | .nat => .int
  | .option i => .option (siblingTy i)
  | .set t => .set (siblingTy t)
  | .seq t => .seq (siblingTy t)
  | .map k v => .map (siblingTy k) (siblingTy v)
  | .tuple ts => .tuple (ts.map siblingTy)
  | t => t

/-- Ranges and `Nat` read as `Int` (lower.rs `erase`). -/
def erase : Ty → Ty
  | .range .. | .nat => .int
  | .option i => .option (erase i)
  | .set t => .set (erase t)
  | .seq t => .seq (erase t)
  | .map k v => .map (erase k) (erase v)
  | .tuple ts => .tuple (ts.map erase)
  | t => t

def probeTy : Ty → Ty
  | .nat => .int
  | .set .nat => .set .int
  | t => t

def operandTy (op : BinaryOp) (left : Ty) : Ty :=
  match op with
  | .sub | .intersect => probeTy left
  | _ => left

def joinSiblings (first : Ty) (tys : List Ty) : Ty :=
  if tys.all (· == first) then first else siblingTy first

/-- What `check` knows of an expression: its type, and the facts `lower.rs` reads from the IR
it built: whether it is an integer literal (`ExprKind::Int`), and whether it is a negated
positive literal (`Unary(Neg, Int(n > 0))`). -/
structure V where
  ty : Ty
  /-- Trait of an opaque field or local, independent of its concrete IR type. -/
  plain : Opaque := .none
  lit : Option Int := none
  /-- `-n` for a negated positive literal `Unary(Neg, Int(n))`. -/
  negLit : Option Int := none
  deriving Inhabited

def V.natural (v : V) : Bool := v.ty == .nat || (v.lit.map (fun n => decide (n ≥ 0))).getD false

def expectTy (found want : Ty) (span : Span) : M Unit := do
  unless compatible found want do
    bad span s!"expected {← showQ want}, found {← showQ found}"

/-- `coerce_expr`: the value `v` as a `want`. -/
def coerce (v : V) (want : Ty) : V :=
  if !needsCoerce v.ty want then v
  else if narrowsToNat v.ty want then
    match v.lit with
    | some n => if n ≥ 0 then { v with ty := .nat } else { ty := .nat }
    | none => { ty := .nat }
  else { ty := coerceTy v.ty want }

/-- `program.finite(ty)`. -/
def finite (t : Ty) : M Bool := do
  let rec go (t : Ty) (open_ : List Nat) : Nat → M Bool
  | 0 => throw { span := default, msg := "type nests too deeply" }
  | n + 1 => do
    let go (t : Ty) (open_ : List Nat) := go t open_ n
    match t with
    | .bool | .range .. => return true
    | .rational | .float .. | .char | .str | .int | .nat | .seq _ | .bv .. => return false
    | .set t => go t open_
    | .map k v => return (← go k open_) && (← go v open_)
    | .tuple ts => ts.allM (go · open_)
    | .option i => go i open_
    | .def_ id =>
      if open_.contains id then return false
      let fs : List Ty := match (← defOf id).kind with
        | .atoms _ | .abstract => []
        | .struct fs => fs.map (·.ty)
        | .variant cs => cs.flatMap (·.fields.map (·.ty))
      fs.allM (go · (id :: open_))
  go t [] checkDepth

/-! ## Bodies -/

def bind (name : String) (t : Ty) (plain : Opaque := .none) : M Unit :=
  modify fun s => { s with body := { s.body with scopes := match s.body.scopes with
    | sc :: rest => ((name, t, plain) :: sc) :: rest
    | [] => [[(name, t, plain)]] } }

def lookup (name : String) : M (Option (Ty × Opaque)) := do
  let b := (← get).body
  return b.scopes.findSome? fun sc => sc.lookup name

def enter : M Unit := modify fun s => { s with body := { s.body with scopes := [] :: s.body.scopes } }
def leave : M Unit := modify fun s => { s with body := { s.body with scopes := s.body.scopes.tail } }

/-- Runs `f` inside a new scope, leaving it after, also on an error. -/
def scope {α} (f : M α) : M α := do
  enter
  let r ← tryCatch f fun d => do leave; throw d
  leave
  return r

/-- Runs `f` with the body `b`, restoring the current body after. -/
def withBody {α} (b : Body) (f : M α) : M α := do
  let outer := (← get).body
  modify fun s => { s with body := b }
  let r ← tryCatch f fun d => do modify (fun s => { s with body := outer }); throw d
  modify fun s => { s with body := outer }
  return r

/-- Runs `f` with `Self` naming `t`, restoring the outer one after. -/
def withSelfTy {α} (t : Option Ty) (f : M α) : M α := do
  let outer := (← get).selfTy?
  modify fun s => { s with selfTy? := t }
  let r ← tryCatch f fun d => do modify (fun s => { s with selfTy? := outer }); throw d
  modify fun s => { s with selfTy? := outer }
  return r

/-- Runs `f` with the type parameters bound to `sub`, and no others (`with_subst`). -/
def withSubst {α} (sub : List (String × Ty)) (f : M α) : M α := do
  let outer := (← get).tySubst
  modify fun s => { s with tySubst := sub }
  let r ← tryCatch f fun d => do modify (fun s => { s with tySubst := outer }); throw d
  modify fun s => { s with tySubst := outer }
  return r

/-- Whether `t` names one of `params` (fuel `n`). -/
def mentions (params : List String) : Nat → TypeExpr → Bool
  | 0, _ => false
  | n + 1, .mk (.path p args) _ =>
    (match p.segments with | [h] => params.contains h.text | _ => false) || args.any (mentions params n)
  | n + 1, .mk (.fnType ts r) _ => ts.any (mentions params n) || mentions params n r
  | n + 1, .mk (.tuple ts) _ => ts.any (mentions params n)
  | _, _ => false

/-- Whether a function is a copy the pure-trait desugar makes (`spock_types::pure`): a law
as a method `__law_<name>` of each impl, and the generated `Laws` model's functions. They share
their law's spans, and none of their expressions is recorded. -/
def lawCopy (owner : Option Ident) (f : FnItem) : Bool :=
  f.name.text.startsWith "__law_" || owner.any (·.text == "Laws")

/-- The built-in types an inherent impl may name (pure traits). -/
def implBuiltins : List String := ["Bool", "Int", "Nat", "Option", "Set", "Seq", "Map"]

def freshBody (ctx : Ctx) : Body := { ctx }

/-- A declaration has its own lexical and recording scope. Keep the
resolution stacks and the tables, including all writes by the callee. -/
def inDeclaration {α} (u : Nat) (sub : List (String × Ty)) (f : M α) : M α := do
  let outer ← get
  let restore := modify fun (s : St) => { s with
    within := outer.within, inMono := outer.inMono, synthetic := outer.synthetic }
  modify fun s => { s with within := none, inMono := false, synthetic := false }
  let a ← tryCatch (inUnit u <| withSubst sub <| withSelfTy none <| withBody (freshBody .fn) f)
    fun d => do restore; throw d
  restore
  return a

def addRef (callee : String) : M Unit := do
  if let some w := (← get).within then
    modify fun s => { s with refs := s.refs.insert w ((s.refs.getD w []) ++ [callee]) }

def addStep (callee : String) : M Unit := do
  addRef callee
  if let some w := (← get).within then
    modify fun s => { s with stepped := s.stepped.insert w ((s.stepped.getD w []) ++ [callee]) }

/-! ## Syntactic helpers -/

def builtinTypes : List String :=
  ["Bool", "Int", "Nat", "Set", "Map", "Seq", "Option", "Temporal", "Fairness"]

def isUpper (c : Char) : Bool := c.isUpper

/-- Every name `e` mentions (lower.rs `names_in`): the text of each path, and the names of
calls and struct literals. -/
def namesIn (e : Expr) : List String :=
  let rec ex : Nat → Expr → List String
    | 0, _ => []
    | n + 1, .mk k _ =>
      let ex := ex n
      let bl := bl n
      let bd := bd n
      match k with
      | .path p => [pathText p]
      | .tuple xs | .set xs | .seq xs => xs.flatMap ex
      | .setOf v bs f | .seqOf v bs f => ex v ++ bs.flatMap bd ++ (f.map ex).getD []
      | .map kvs => kvs.flatMap fun (k, v) => ex k ++ ex v
      | .mapOf k v bs => ex k ++ ex v ++ bs.flatMap bd
      | .struct p _ fs b => [pathText p] ++ fs.flatMap (fun (n, v) => (v.map ex).getD [n.text]) ++ (b.map ex).getD []
      | .call c args => ex c ++ args.flatMap fun (.mk _ v) => ex v
      | .method r _ args => ex r ++ args.flatMap fun (.mk _ v) => ex v
      | .field b _ | .component b _ _ => ex b
      | .index b i => ex b ++ ex i
      | .unary _ e => ex e
      | .binary _ l r => ex l ++ ex r
      | .range lo hi _ => ex lo ++ ex hi
      | .if_ c t o => ex c ++ bl t ++ (o.map ex).getD []
      | .try_ v | .lambda _ _ _ v => ex v
      | .guardedMatch s arms => ex s ++ arms.flatMap fun (.mk _ b _, g) => (g.map ex).getD [] ++ ex b
      | .match_ s arms => ex s ++ arms.flatMap fun (.mk _ b _) => ex b
      | .block b | .within _ b => bl b
      | .quant _ bs b => bs.flatMap bd ++ bl b
      | .any bs (.arms xs) => bs.flatMap bd ++ xs.flatMap ex
      | .any bs (.block b) => bs.flatMap bd ++ bl b
      | .random _ s o => ex s ++ bl o
      | .closure _ b => ex b
      | _ => []
  ,  bl : Nat → Block → List String
    | 0, _ => []
    | n + 1, .mk stmts tail _ =>
      let ex := ex n
      stmts.flatMap (fun
        | .let_ _ _ v _ => ex v
        | .require c _ => ex c
        | .requireLet _ v _ => ex v) ++ ex tail
  ,  bd : Nat → Binder → List String
    | 0, _ => []
    | n + 1, .mk _ (.in_ e) _ => ex n e
    | _, .mk _ (.type _) _ => []
  ex checkDepth e

def patternNames : Pattern → List String
  | .mk (.path p) _ => [pathText p]
  | .mk (.tuple ps) _ => ps.flatMap patternNames
  | _ => []

/-- A negative literal, written `-n` or `n < 0` (nat.rs `negative_literal`), read through the
blocks without statements that lower to their tail. -/
def V.negative (v : V) : Option Int :=
  match v.negLit, v.lit with
  | some n, _ => some n
  | none, some n => if n < 0 then some n else none
  | none, none => none

/-- An exclusive bound can share a key with its inclusive predecessor only
when both are valid Int literals. Supplied graphs can exceed the parser's range. -/
def boundPred? (n : Int) : Option Int :=
  if bvFits (.bv true 64) n && bvFits (.bv true 64) (n - 1) then some (n - 1) else none

/-- `bound_text`: render paths in the declaring unit, while it is still current.
The display name is separate from the lookup key. -/
def boundText (e : Expr) (minusOne : Bool) : M String := do
  if !minusOne then return ← text checkDepth e
  if let .mk (.int n) _ := e then
    if let some pred := boundPred? n then return toString pred
  return s!"{side e (← text checkDepth e)} - 1"
where
  side (e : Expr) (name : String) : String := match e with
    | .mk (.binary ..) _ => s!"({name})"
    | _ => name
  text : Nat → Expr → M String
    | 0, _ => return ".."
    | _ + 1, .mk (.int n) _ => return toString n
    | _ + 1, .mk (.path p) _ => qualify p
    | d + 1, .mk (.unary .neg x) _ => return s!"-{side x (← text d x)}"
    | d + 1, .mk (.binary op l r) _ =>
      return s!"{side l (← text d l)} {opSym op} {side r (← text d r)}"
    | _ + 1, _ => return ".."
  opSym : BinaryOp → String
    | .implies => "==>" | .or => "||" | .and => "&&" | .eq => "==" | .ne => "!="
    | .lt => "<" | .le => "<=" | .gt => ">" | .ge => ">=" | .in_ => "in" | .union => "|"
    | .intersect => "&" | .xor => "^" | .shl => "<<" | .shr => ">>" | .add => "+" | .sub => "-"
    | .concat => "++" | .mul => "*" | .div => "/" | .rem => "%"

/-- Semantic identity excludes both the recording owner and the span. -/
inductive BoundId where
  | literal (n : Int)
  | constant (home : Nat) (key : String) (exclusive : Bool)
  | computed (syntaxKey : Option String) (exclusive : Bool)
  deriving DecidableEq, Repr

def _root_.Surface.Expr.sp : Expr → Span | .mk _ s => s

abbrev BoundPayload := Expr × Nat × Bool

/-- Match lower.rs's checked literal fold. Leave the minimum integer's
exclusive endpoint intact for exclBounds, which handles the empty range. -/
def boundPayload (e : Expr) (u : Nat) (exclusive : Bool) : BoundPayload :=
  match e, exclusive with
  | .mk (.int n) sp, true =>
    if -(2^63 : Int) < n && n < 2^63 then (.mk (.int (n-1)) sp, u, false)
    else (e,u,true)
  | _, _ => (e,u,exclusive)

/-- Use structural type arguments, including nominal ids and endpoint
keys. Type display strings can coincide for distinct arguments. -/
def Ty.code (t : Ty) : String :=
  let tag := BoundSyntax.node
  match t with
  | .int => "Int" | .bool => "Bool" | .nat => "Nat" | .rational => "Rational"
  | .char => "Char" | .str => "String"
  | .float w => tag "float" [toString w]
  | .bv a w => tag "bv" [toString a,toString w]
  | .def_ i => tag "nominal" [toString i]
  | .range l h => tag "range" [l,h]
  | .set a => tag "set" [a.code]
  | .seq a => tag "seq" [a.code]
  | .option a => tag "option" [a.code]
  | .map a b => tag "map" [a.code,b.code]
  | .tuple ts => tag "tuple" (ts.map Ty.code)

def boundScope (s : St) (u : Nat) : BoundSyntax.Scope :=
  let path := fun p : Path =>
    let (home,rest) := scopedPath.go s u p.segments
    BoundSyntax.node "path" (toString home :: rest.map (·.text))
  let typePath := fun p : Path =>
    match p.segments with
    | [x] =>
      match s.tySubst.lookup x.text <|> (if x.text == "Self" then s.selfTy? else none) with
      | some t => BoundSyntax.node "argument" [t.code]
      | none => path p
    | _ => path p
  ⟨path,typePath⟩

def St.boundOwner (s : St) (key : String) : String :=
  ((s.boundNames.get? key).map (·.owner)).getD ""

def St.boundContext (s : St) (key : String) : St :=
  match s.boundNames.get? key with
  | some i => { s with tySubst := i.subst, selfTy? := i.selfTy? }
  | none => s

def St.boundInfo (s : St) (name : String) : BoundInfo :=
  let owner := if s.inMono || s.synthetic then s.within.getD "" else ""
  ⟨name,owner,s.tySubst,s.selfTy?⟩

/-- Strip spans throughout the expression. Keep the import-resolved
declaration for a bare constant, including an empty block around it. -/
def boundId (s : St) (b : BoundPayload) : BoundId :=
  let (e,u,dec) := b
  let computed := BoundId.computed (BoundSyntax.expr (boundScope s u) checkDepth e) dec
  match e, dec with
  | .mk (.int n) _, false => .literal n
  | _, _ =>
    match barePath checkDepth e with
    | some p =>
      match scopedPath.go s u p.segments with
      | (home,[name]) =>
        let k := s.units[home]!.pre ++ name.text
        if s.consts.contains k then .constant home k dec else computed
      | _ => computed
    | none => computed
where
  barePath : Nat → Expr → Option Path
    | _+1, .mk (.path p) _ => some p
    | d+1, .mk (.block (.mk [] t _)) _ => barePath d t
    | _, _ => none

/-- These strings are indices only. Equality of the strings is never
sufficient to reuse a stored payload, including on arbitrary graphs. -/
def BoundId.key : BoundId → String
  | .literal n => toString n
  | .constant _ k false => k
  | .constant _ k true => s!"({k} - 1)"
  | .computed code dec => BoundSyntax.node "computed" [toString dec,code.getD ""]

def recordBound (s : St) (b : BoundPayload) (name : String) : Except Diag (String × St) :=
  let id := boundId s b
  let k := id.key
  if let .computed none _ := id then
    .error { span := b.1.sp, msg := "check: endpoint deeper than checkDepth" }
  else match s.boundExprs.get? k with
  | some old =>
    if boundId (s.boundContext k) old = id then .ok (k,s)
    else .error { span := b.1.sp, msg := "check: conflicting range bound identities" }
  | none =>
    .ok (k, { s with boundNames := s.boundNames.insert k (s.boundInfo name),
                     boundExprs := s.boundExprs.insert k b })

end Surface.Check
