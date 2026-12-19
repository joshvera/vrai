import Pipeline.Surface.Tr.Base
import Pipeline.Surface.SeqOps
import Pipeline.Surface.Limits

/-!
# The translator's context and term helpers (F0019 S4e)

`Cx` is where an expression is translated: `check`'s state and the names in scope. The rest
are small typed builders shared by the translator's parts, each in `elab`'s encoding.
-/

namespace Pipeline.Surface.Tr

open TypedTLA
open Pipeline.Surface.Front (CTy)

/-- Typed TLA's types (not `elab`'s `Pipeline.Surface.Ty`). -/
abbrev Ty := TypedTLA.Ty

abbrev SExpr := _root_.Surface.Expr
abbrev SBlock := _root_.Surface.Block
abbrev SStmt := _root_.Surface.Stmt
abbrev SBinder := _root_.Surface.Binder
abbrev SArg := _root_.Surface.Arg
abbrev SFn := _root_.Surface.FnItem
abbrev SSpan := _root_.Surface.Span

/-- Where an expression is translated: `check`'s state, the unit whose names the expression
uses, the source locals by the variables they are, the function being
inlined (the prefix of its locals, as `elab`'s `Cx.name`), `self`, and the functions being
inlined around it. -/
structure Cx where
  st : _root_.Surface.Check.St
  unit : Nat
  locals : List (String × Var) := []
  fn : String
  self : Option Var := none
  /-- Current frame label followed by enclosing declaration keys. A root
  can be labelled with a display name. Use `active` for recursion. -/
  stack : List String := []
  /-- The recursive functions being defined around the expression (`letRec`), with their
  argument and result types: a call of one is a `call`. -/
  recs : List (String × Ty × Ty) := []
  /-- The constants whose values are being translated around the expression: a constant
  that needs itself has no value (spock: "constant C needs itself"). -/
  consts : List String := []
  /-- The expression whose coercion to its expected type (`St.wantAt`) is being applied
  around its translation: translated once more without it. -/
  met : Option (Nat × Nat × Nat) := none
  /-- The key of the function instance being translated (`check`'s `St.within`): inside a
  generic item's instance or a pure-trait copy, `check` records types and resolutions by it
  (`monoTy`, `monoRes`, `monoPat`, `monoWant`). -/
  key : String := ""
  /-- The declaration entered with this frame. Following a retained bound
  changes the recording key without changing the enclosing declaration. -/
  decl : String := key
  /-- Lexical depth of generated scopes, independent of the recursion allowance. -/
  tempDepth : Nat := 0
  /-- Variables needed when an enclosing action resumes. They constrain
  allocation without making the caller's locals visible in the callee. -/
  reserved : List Var := []

/-- The resolved declaration identifies the current frame, independently
of its display label or the recording owner of a subexpression. -/
def Cx.active (c : Cx) : List String :=
  match c.stack with
  | [] => []
  | _ :: callers => c.decl :: callers

theorem Cx.active_entry (st : _root_.Surface.Check.St) (u : Nat)
    (key scope label : String) (callers : List String) :
    ({ st, unit := u, key, fn := scope, stack := label :: callers } : Cx).active =
      key :: callers := rfl

theorem Cx.active_recording (c : Cx) (u : Nat) (owner : String) :
    ({ c with unit := u, key := owner } : Cx).active = c.active := rfl

/-- Start a callable in its own recording scope and extend the active
declarations by the same resolved key. -/
abbrev Cx.forCall (st : _root_.Surface.Check.St) (unit : Nat) (key scope : String)
    (callers : List String := []) (self : Option Var := none) : Cx :=
  { st, unit, key, fn := scope, self, stack := key :: callers }

mutual
/-- Whether a type mentions `Nat` other than through a named type. -/
def mentionsNat : CTy → Bool
  | .nat => true
  | .option t | .set t | .seq t => mentionsNat t
  | .map k v => mentionsNat k || mentionsNat v
  | .tuple ts => mentionsNatAny ts
  | _ => false
def mentionsNatAny : List CTy → Bool
  | [] => false
  | t :: ts => mentionsNat t || mentionsNatAny ts
end

/-- `Nat` inside an option, a tuple or a collection: not translated (S4d). spock rebuilds
such a value with a checked conversion of each part where it meets a declared type
(RFD0018), and `check` does not record where. -/
def natNested (c : CTy) : Bool := c != .nat && mentionsNat c

def natNestedErr {α : Type} : E α := throw "translator: not yet Nat inside an option, a tuple or a collection"

/-- Whether a declared type is `Nat`: a value that meets it goes through `toNat`. A type
with `Nat` inside goes through `natMeet`. -/
def natDest (c : CTy) : E Bool := pure (c == .nat)

namespace Cx

/-- What `check` recorded at `sp` of unit `u`: inside a function instance, by its key
(`monoTy` and the rest), else by the span alone. -/
def tyAtRec (cx : Cx) (u : Nat) (sp : SSpan) : Option CTy :=
  (cx.st.monoTy.get? (cx.key, u, sp.lo, sp.hi)).orElse fun _ => cx.st.tyAt.get? (u, sp.lo, sp.hi)
def resAtRec (cx : Cx) (u : Nat) (sp : SSpan) : Option _root_.Surface.Check.Res :=
  (cx.st.monoRes.get? (cx.key, u, sp.lo, sp.hi)).orElse fun _ => cx.st.resAt.get? (u, sp.lo, sp.hi)
def patTyRec (cx : Cx) (u : Nat) (sp : SSpan) : Option CTy :=
  (cx.st.monoPat.get? (cx.key, u, sp.lo, sp.hi)).orElse fun _ => cx.st.patTy.get? (u, sp.lo, sp.hi)
def wantAtRec (cx : Cx) (u : Nat) (sp : SSpan) : Option CTy :=
  (cx.st.monoWant.get? (cx.key, u, sp.lo, sp.hi)).orElse fun _ => cx.st.wantAt.get? (u, sp.lo, sp.hi)

def name (cx : Cx) (x : String) : Var := cx.fn ++ "." ++ x

/-- Targets a later argument or suspended continuation can still read. -/
def live (cx : Cx) : List Var := cx.locals.map Prod.snd ++ cx.self.toList ++ cx.reserved

/-- Reserve a whole namespace before inlining. Keep existing names when
possible. On collision use more dollars than any live target contains.
This depends on lexical scope alone, independently of translation fuel. -/
def freshScope (cx : Cx) (base : String) : String :=
  if cx.live.any (fun v => (base ++ ".").toList.isPrefixOf v.toList) then
    let counts := cx.live.map (fun v => v.toList.count '$')
    String.ofList (List.replicate ((0 :: counts).max (by simp) + 1) '$')
  else base

theorem freshScope_avoids (cx : Cx) (base x : String) :
    cx.freshScope base ++ "." ++ x ∉ cx.live := by
  unfold freshScope
  split
  · intro hit
    have bound := List.le_max_of_mem (List.mem_cons_of_mem 0
      (List.mem_map_of_mem (f := fun v : Var => v.toList.count '$') hit))
    simp only [String.toList_append, String.toList_ofList, List.count_append,
      List.count_replicate_self] at bound
    omega
  · next free =>
    intro hit
    exact free (List.any_eq_true.mpr ⟨_, hit, by simp⟩)

/-- A shadow needs a fresh target. Unrelated binders retain their names. -/
def quantVar (cx : Cx) (x : String) : Cx :=
  { cx with fn := if cx.name x ∈ cx.live then cx.freshScope cx.fn else cx.fn }

theorem quantVar_avoids (cx : Cx) (x : String) :
    (cx.quantVar x).name x ∉ cx.live := by
  by_cases h : cx.name x ∈ cx.live
  · simp only [quantVar, h, ↓reduceIte]
    exact cx.freshScope_avoids cx.fn x
  · simp [quantVar, h]

/-- Destructuring can bind several names, so reserve the whole prefix. -/
def quantScope (cx : Cx) : _root_.Surface.Pattern → Cx
  | .mk (.path ⟨[x], _⟩) _ => cx.quantVar x.text
  | _ => { cx with fn := cx.freshScope cx.fn }

/-- Roles distinguish binders introduced together. Siblings reuse slots. -/
def temp (cx : Cx) (role : String) : Var :=
  generated role (":" ++ toString cx.tempDepth ++ ":" ++ cx.fn)

theorem temp_ne_name (cx other : Cx) (role x : String) :
    cx.temp role ≠ other.name x := generated_ne_source role _ other.fn x

def deeper (cx : Cx) : Cx := { cx with tempDepth := cx.tempDepth + 1 }

/-- The source local `x` as the variable `v`. -/
def bindVar (cx : Cx) (x : String) (v : Var) : Cx := { cx with locals := (x, v) :: cx.locals }

def bind (cx : Cx) (x : String) : Cx := cx.bindVar x (cx.name x)

/-- The number of the first atom of the type of atoms `tid` (`Elab.baseOf`). -/
def atomBase (cx : Cx) (tid : Nat) : Nat :=
  match cx.st.types[tid]? with
  | some { kind := .atoms as, .. } => (cx.st.atomBases.lookup as).getD 0
  | _ => 0

/-- `check`'s type in `elab`'s layout. -/
def lay (cx : Cx) (c : CTy) : E Ty :=
  match Front.lay cx.st Front.layDepth c with
  | some τ => pure τ
  | none => throw "translator: a type elab does not lay out"

/-- `check`'s type of the node at `sp`. -/
def checkTy (cx : Cx) (sp : SSpan) : E CTy :=
  match cx.tyAtRec cx.unit sp with
  | some c => pure c
  | none => throw s!"translator: no type at {sp.lo}-{sp.hi}"

def tyAt (cx : Cx) (sp : SSpan) : E Ty := do cx.lay (← cx.checkTy sp)

def res (cx : Cx) (sp : SSpan) : E _root_.Surface.Check.Res :=
  match cx.resAtRec cx.unit sp with
  | some r => pure r
  | none => throw s!"translator: no resolution at {sp.lo}-{sp.hi}"

/-- The fields of a struct `check` names by id, in order. -/
def structFields (cx : Cx) (c : CTy) : E (List _root_.Surface.Check.Field) :=
  match c with
  | .def_ id => match cx.st.types[id]? with
    | some { kind := .struct fs, .. } => pure fs
    | _ => throw "translator: not a struct"
  | _ => throw "translator: not a struct"

/-- The type of a `let`'s annotation, as `check` resolves it in the expression's unit. -/
def annTy (cx : Cx) (te : _root_.Surface.TypeExpr) : E CTy :=
  match (_root_.Surface.Check.ty te).run { cx.st with cur := cx.unit } with
  | .ok (c, _) => pure c
  | .error d => throw s!"translator: a let's type: {d.msg}"

/-- A choice's or a step's `let`: an annotation that mentions `Nat` is not translated. -/
def annNoNat (cx : Cx) (ann : Option _root_.Surface.TypeExpr) : E Unit := do
  let some te := ann | return
  if mentionsNat (← cx.annTy te) then
    throw "translator: not yet a choice or a step bound at a type with Nat"

/-- The key of the method that is the derived field `f` (F0012) of the struct `c`. -/
def derivedKey (cx : Cx) (c : CTy) (f : String) : Option String :=
  match c with
  | .def_ id =>
    if cx.st.derived.any fun (o, n, _) => o == id && n == f then
      cx.st.types[id]?.map fun d => s!"{d.name}::{f}"
    else none
  | _ => none

/-- The constructors of a variant `check` names (an `Option` is `None | Some(T)`). -/
def ctors (cx : Cx) (c : CTy) : E (List (List CTy)) :=
  match c with
  | .def_ id => match cx.st.types[id]? with
    | some { kind := .variant cs, .. } => pure (cs.map fun k => k.fields.map (·.ty))
    | _ => throw "translator: not a variant"
  | .option t => pure [[], [t]]
  | _ => throw "translator: not a variant"

/-- The payload types of a variant's constructors, laid out. -/
def payloadTys (cx : Cx) (c : CTy) : E (List Ty) := do
  (← cx.ctors c).mapM fun fs => do return Front.payloadTy (← fs.mapM cx.lay)

/-- The constructors of a variant or an option type: names and fields. -/
def ctorInfo (cx : Cx) (c : CTy) : E (List (String × List _root_.Surface.Check.Field)) :=
  match c with
  | .def_ id => match cx.st.types[id]? with
    | some { kind := .variant cs, .. } => pure (cs.map fun k => (k.name, k.fields))
    | _ => throw "translator: not a variant"
  | .option t => pure [("None", []), ("Some", [{ name := "0", ty := t }])]
  | _ => throw "translator: not a variant"

/-- `Elab.Ty.closedValues`: a type no expression's value leaves (booleans, atoms, and sets
of these), so that its values may be enumerated in place of a set of it. -/
def closedValues (cx : Cx) : CTy → Bool
  | .bool => true
  | .def_ id => match cx.st.types[id]? with
    | some { kind := .atoms _, .. } => true
    | _ => false
  | .set t => cx.closedValues t
  | _ => false

end Cx

def exhausted := "translator: out of fuel"
def fuelErr {α : Type} : E α := throw exhausted

/-- Retry a refused strategy, never an unfinished one. A larger budget could
otherwise turn the first attempt into a success with a different term. -/
def tryTranslation {α β : Type} (x : E α) (ok : α → E β) (retry : String → E β) : E β :=
  match x with
  | .ok v => ok v
  | .error msg => if msg = exhausted then fuelErr else retry msg

/-- A term as a `Tm` of the type it has, or an error. -/
def STm.at {Φ Γ} (t : STm Φ Γ) (τ : Ty) (what : String) : E (Tm Φ Γ τ) := t.tm.at? τ what

/-- The type of a set's elements. -/
def setElem (what : String) : Ty → E Ty
  | .set t => pure t
  | _ => throw s!"translator: {what} is not a set"

/-- A set literal: `Layout.setOf`. -/
def setLit {Φ Γ} (τ : Ty) : List (Tm Φ Γ τ) → Tm Φ Γ (.set τ)
  | [] => Tm.setEmpty τ
  | x :: xs => Tm.setInsert x (setLit τ xs)

/-- A sequence literal: `Seq.lit`. -/
def seqLit {Φ Γ} (τ : Ty) : List (Tm Φ Γ τ) → Tm Φ Γ (.seq τ)
  | [] => Tm.seqEmpty τ
  | x :: xs => Tm.seqAppend (Tm.seqSingle x) (seqLit τ xs)

/-- Keep failed negations strict, even when another fold could bring the result
back into range. The operand itself can be out of range in a supplied graph. -/
def negIntLit {Φ Γ} (n : Int) : Tm Φ Γ .int :=
  if inI64b n && inI64b (-n) then Tm.intLit (-n)
  else Tm.sub (Tm.intLit 0) (Tm.intLit n)

/-- A contextual literal must fit before BitVec.ofInt can truncate it. -/
def checkedBvLit {Φ Γ} (s : Signedness) (w : IntWidth) (n : Int) : E (Tm Φ Γ (.bv s w)) := do
  unless inBvBounds s w n do throw s!"translator: fixed-width literal out of range: {n}"
  return Tm.bvLit s w n

/-- An exclusive bound must itself be valid before replacing it by its predecessor. -/
def rangeExcl {Φ Γ} (lo hi : Tm Φ Γ .int) : Tm Φ Γ (.set .int) :=
  match hi.e with
  | .intLit n =>
    if inI64b n && inI64b (n - 1) then Tm.rangeSet lo (Tm.intLit (n - 1))
    else Tm.setDiff (Tm.rangeSet lo hi) (setLit .int [hi])
  | _ => Tm.setDiff (Tm.rangeSet lo hi) (setLit .int [hi])

/-- The variant constructor `i` with no payload. -/
def nullary {Φ Γ} (ts : List Ty) (i : Nat) : E (Tm Φ Γ (Front.sumTy ts)) :=
  Tm.inject ts i ⟨.bool, Tm.boolLit false⟩

mutual
/-- A value as a literal of type `τ` (`Elab.quote`), typed. -/
def quoteAt {Φ Γ} : (τ : Ty) → Val → Option (Tm Φ Γ τ)
  | .bool, .bool b => some (Tm.boolLit b)
  | .int, .int n => some (Tm.intLit n)
  | .atom, .atom a => some (Tm.atomLit a)
  | .pair a b, .pair x y => do return Tm.pair (← quoteAt a x) (← quoteAt b y)
  | .sum a b, .inl v => do return Tm.inl b (← quoteAt a v)
  | .sum a b, .inr v => do return Tm.inr a (← quoteAt b v)
  | .set t, .set vs => do return setLit t (← quoteAllAt t vs)
  | .seq t, .seq vs => do return seqLit t (← quoteAllAt t vs)
  | .map k v, .map es => quotePairsAt k v es
  | _, _ => none
def quoteAllAt {Φ Γ} (τ : Ty) : List Val → Option (List (Tm Φ Γ τ))
  | [] => some []
  | v :: vs => do return (← quoteAt τ v) :: (← quoteAllAt τ vs)
/-- A map's entries, as updates of the empty map. -/
def quotePairsAt {Φ Γ} (k v : Ty) : List (Val × Val) → Option (Tm Φ Γ (.map k v))
  | [] => some (Tm.mapEmpty k v)
  | (x, y) :: es => do return Tm.mapUpdate (← quotePairsAt k v es) (← quoteAt k x) (← quoteAt v y)
end

/-- The elements of a closed set, as literals (`Elab.closedElems`). -/
def closedElems {Φ Γ} (what : String) (τ : Ty) (d : TypedTLA.Expr) : E (List (Tm Φ Γ τ)) :=
  match TypedTLA.evalM elabCfg .empty (fun _ => none) d with
  | .ok (.set vs) => match quoteAllAt τ vs with
    | some es => pure es
    | none => throw s!"translator: {what}: elements that are not literals"
  | _ => throw s!"translator: {what}: not a closed set"

/-- `Elab.exclBounds`: the inclusive bounds of `lo..<hi`. -/
def exclBounds {Φ Γ} (lo hi : Tm Φ Γ .int) : Tm Φ Γ .int × Tm Φ Γ .int :=
  let sub := Tm.sub hi (Tm.intLit 1)
  match TypedTLA.evalM elabCfg .empty (fun _ => none) hi.e with
  | .ok (.int n) =>
    if !inI64b n then (lo, sub)
    else if !inI64b (n - 1) then
      -- Every range ending before MIN is empty, but its lower bound can still fail.
      match TypedTLA.evalM elabCfg .empty (fun _ => none) lo.e with
      | .ok (.int _) => (Tm.intLit 1, Tm.intLit 0)
      | _ => (Tm.letIn "_" lo (Tm.intLit 1), Tm.intLit 0)
    else match hi.e with
      | .intLit _ => (lo, Tm.intLit (n - 1))
      | _ => (lo, sub)
  | _ => (lo, sub)

/-- The terms of `xs` typed `ts`, as one record (`Layout.tup`). -/
def tupOf {Φ Γ} (ts : List Ty) (xs : List (STm Φ Γ)) : E (Tm Φ Γ (Front.tupTy ts)) :=
  if h : xs.map (·.ty) = ts then pure (Tm.tup ts xs h) else throw "translator: a record's fields"

/-- `Elab.payloadOf`: a constructor's fields as its payload. -/
def payloadOf {Φ Γ} (ts : List Ty) (xs : List (STm Φ Γ)) : E (STm Φ Γ) := do
  if ts.isEmpty then return ⟨.bool, Tm.boolLit false⟩
  return ⟨Front.tupTy ts, ← tupOf ts xs⟩

/-- `Elab.tyVals`' product: one value per column, the first column outermost. -/
def product {α : Type} (cols : List (List α)) : List (List α) :=
  cols.foldr (fun col acc => col.flatMap fun v => acc.map (v :: ·)) [[]]

/-- The name of an expression's form, for refusals. -/
def kindName : _root_.Surface.ExprKind → String
  | .setOf .. => "a set comprehension" | .mapOf .. => "a map comprehension"
  | .seqOf .. => "a sequence comprehension" | .struct .. => "a struct literal"
  | .match_ .. => "a match" | .any .. => "any" | .if_ _ _ none => "an if without else"
  | .genericPath .. => "a generic path" | .within .. => "within" | .random .. => "random"
  | .closure .. => "a closure" | .bitVec _ => "a bit vector" | .hole => "a hole"
  | .quant .. => "this quantifier" | _ => "this expression"

/-- A variant literal may have been inferred without an expected type.
Use its recorded constructor, checking both ownership and the payload index. -/
def Cx.literalCtor (cx : Cx) (t : CTy) (recorded : Option _root_.Surface.Check.Res) :
    Option (Nat × List _root_.Surface.Check.Field) := do
  let some (.ctor owner i) := recorded | none
  guard (owner == t)
  let .ok cs := cx.ctorInfo t | none
  let (_,fs) ← cs[i]?
  return (i,fs)

/-- Resolve a pattern path at the checked type in the caller's source unit.
A singleton declared on this type wins immediately, as in Check.resolveCtor.
For every other spelling let the checker scope the path and resolve aliases,
generic owners and unique global names. An identifier can contain literal
`::` characters. Only the declaration index selects the payload. -/
def Cx.lookupCtor (cx : Cx) (t : CTy) (p : _root_.Surface.Path) :
    Option (Nat × String × List _root_.Surface.Check.Field) := do
  let .ok (first :: rest) := cx.ctorInfo t | none
  let cs := first :: rest
  if let [x] := p.segments then
    if let some i := cs.findIdx? (·.1 == x.text) then return (i, ← cs[i]?)
  guard (cx.unit < cx.st.units.size)
  let .ok (some (owner,i),_) :=
    (_root_.Surface.Check.resolveCtor p (some t)).run { cx.st with cur := cx.unit } | none
  guard (owner == t)
  return (i, ← cs[i]?)

/-- A payload path is a binding only if constructor resolution at this
field's checked type misses. Shorthand uses the same path as the checker. -/
abbrev PatternField := String × (_root_.Surface.Path → Bool)

def Cx.patternField (cx : Cx) (f : _root_.Surface.Check.Field) : PatternField :=
  (f.name, fun p => (cx.lookupCtor f.ty p).isSome)

/-- The flat loop dispatches by declared name. Only use it when that name
is the final identifier of the resolved path. Whole-value bindings and
noncanonical spellings go through the ordered matcher with the full path. -/
def Cx.flatCtor (cx : Cx) (t : CTy) (p : _root_.Surface.Path) : Bool :=
  match cx.lookupCtor t p with
  | some (_,name,_) => p.segments.getLast?.any (·.text == name)
  | none => false

mutual
def flatPattern (cx : Cx) (t : CTy) : _root_.Surface.Pattern → Bool
  | .mk (.path p) _ | .mk (.positional p _) _ | .mk (.named p _ _) _ => cx.flatCtor t p
  | .mk (.or alts) _ => flatAlts cx t alts
  | _ => true
termination_by structural p => p

def flatAlts (cx : Cx) (t : CTy) : List _root_.Surface.Pattern → Bool
  | [] => true
  | p :: ps => flatPattern cx t p && flatAlts cx t ps
termination_by structural ps => ps

end

def flatNames (cx : Cx) (t : CTy) (arms : List _root_.Surface.Arm) : Bool :=
  arms.all fun (.mk pat _ _) => flatPattern cx t pat

/-- `Elab.patBinds`: whether a pattern is for the constructor `name` with fields `fields`,
and the fields it binds, by index, to variables. -/
def patBinds (name : String) (fields : List PatternField) : Nat → _root_.Surface.Pattern →
    Option (E (List (Nat × String)))
  | 0, _ => some fuelErr
  | fuel + 1, .mk k _ =>
    let isC (p : _root_.Surface.Path) := p.segments.getLast?.map (·.text) == some name
    let bindField (i : Nat) (test : _root_.Surface.Path → Bool) (x : _root_.Surface.Ident) :
        E (Option (Nat × String)) := do
      if test ⟨[x],x.span⟩ then throw "translator: nested constructor pattern"
      pure (some (i, x.text))
    match k with
    | .wild => some (pure [])
    | .path p => if isC p then some (pure []) else none
    | .positional p pats =>
      if !isC p then none else some do
        if pats.length != fields.length then throw s!"translator: pattern {name}: wrong number of fields"
        let bs ← (pats.zip fields).zipIdx.mapM fun
          | ((.mk .wild _, _), _) => pure none
          | ((.mk (.path ⟨[v], _⟩) _, (_, test)), i) => bindField i test v
          | _ => throw "translator: not yet a nested pattern"
        pure (bs.filterMap id)
    | .named p fs _ =>
      if !isC p then none else some do
        let bs ← fs.mapM fun (f, pat) => do
          let some ((_, test), i) := fields.zipIdx.find? (·.1.1 == f.text)
            | throw s!"translator: pattern {name}: no field {f.text}"
          match pat with
          | none => bindField i test f
          | some (.mk .wild _) => pure none
          | some (.mk (.path ⟨[v], _⟩) _) => bindField i test v
          | some _ => throw "translator: not yet a nested pattern"
        pure (bs.filterMap id)
    | .or alts => alts.findSome? (patBinds name fields fuel)
    | _ => some (throw "translator: not yet a match on a literal or tuple pattern")

/-- The first matching arm, keeping exhaustion distinct from no match. -/
def ctorArm (name : String) (fields : List PatternField) (fuel : Nat)
    (arms : List _root_.Surface.Arm) : E (List (Nat × String) × SExpr) := do
  let some (binds, body) := arms.findSome? fun (.mk pat body _) =>
      (patBinds name fields fuel pat).map (·, body)
    | throw s!"translator: a match without an arm for {name}"
  return (← binds, body)

/-- The error of a call of `f` inside `f`, which makes `f` a `letRec`. -/
def recErr (f : String) : String := s!"translator: {f} is recursive"

/-- `Tm.var` at a type. -/
def varAt {Φ Γ} (v : Var) (τ : Ty) : E (Tm Φ Γ τ) := do (← (Tm.var v : E (STm Φ Γ))).at τ "a variable"

/-- spock's `ToNat` (RFD0018) where a value meets a declared `Nat`: the integer, or an error
where it is negative, `let x = e in if 0 ≤ x then x else CHOOSE _ ∈ {} : TRUE`. A literal
that is not negative is itself. -/
def toNat {Φ Γ} (x : Var) (e : Tm Φ Γ .int) : E (Tm Φ Γ .int) := do
  if let .intLit n := e.e then
    if 0 ≤ n then return e
  let xv ← varAt (Φ := Φ) (Γ := Γ.extend x .int) x .int
  return Tm.letIn x e (Tm.ite (Tm.le (Tm.intLit 0) xv) xv (Tm.unreachable .int))

/-- Where a value of `check`'s type `src` meets a declared type `dst` with `Nat` inside
(`lower.rs`'s `needs_coerce` and `coerce_expr`, RFD0018): the condition that every `Int` it
carries into a `Nat` is not negative, if it carries one. spock rebuilds an `Option`'s payload,
a tuple's components, a set's elements and a map's values, converting each `Int` that meets a
`Nat` with `ToNat`; it rebuilds neither a sequence's elements nor a map's keys, where `check`
lets no `Int` meet a `Nat`. A rebuilt value equals the value whenever no part is negative, so
the condition is all the conversion adds. -/
def natParts {Φ : FnTyEnv} (cx : Cx) : Nat → (Γ : TyEnv) → CTy → CTy → STm Φ Γ → E (Option (Tm Φ Γ .bool))
  | 0, _, _, _, _ => fuelErr
  | n + 1, Γ, src, dst, v => do
    if src == dst then return none
    let x := cx.temp s!"natElement{n}"
    match src, dst with
    | .int, .nat | .range .., .nat =>
      return some (Tm.le (Tm.intLit 0) (← v.tm.at? .int "an Int meeting a Nat"))
    | .option a, .option b =>
      let .sum l r := v.ty | throw "translator: an Option that is not a sum"
      let Γy := Γ.extend x r
      let some p ← natParts cx n Γy a b ⟨r, ← varAt (Φ := Φ) (Γ := Γy) x r⟩ | return none
      return some (Tm.matchSum (← v.tm.at? (.sum l r) "an Option") (cx.temp s!"natOption{n}")
        (Tm.boolLit true) x p)
    | .set a, .set b =>
      let .set t := v.ty | throw "translator: a set that is not a set"
      let Γy := Γ.extend x t
      let some p ← natParts cx n Γy a b ⟨t, ← varAt (Φ := Φ) (Γ := Γy) x t⟩ | return none
      return some (Tm.forallIn x (← v.tm.at? (.set t) "a set") p)
    | .map _ a, .map _ b =>
      let .map k t := v.ty | throw "translator: a map that is not a map"
      let m := cx.temp s!"natValue{n}"
      let Γm := Γ.extend m (.map k t)
      let Γy := Γm.extend x k
      let mv ← varAt (Φ := Φ) (Γ := Γy) m (.map k t)
      let some p ← natParts cx n Γy a b ⟨t, Tm.mapIdx mv (← varAt x k)⟩ | return none
      let mv' ← varAt (Φ := Φ) (Γ := Γm) m (.map k t)
      return some (Tm.letIn m (← v.tm.at? (.map k t) "a map") (Tm.forallIn x (Tm.mapDom mv') p))
    | .tuple as, .tuple bs =>
      if as.length != bs.length then return none
      let ts ← bs.mapM cx.lay
      let tv := cx.temp s!"natTuple{n}"
      let Γt := Γ.extend tv v.ty
      let whole ← varAt (Φ := Φ) (Γ := Γt) tv (Front.tupTy ts)
      let mut ps : List (Tm Φ Γt .bool) := []
      for ((a, b), i) in (as.zip bs).zipIdx do
        if let some p ← natParts cx n Γt a b (← Tm.field ts i whole) then ps := ps ++ [p]
      match ps with
      | [] => return none
      | p :: rest => return some (Tm.letIn tv v.tm (rest.foldl Tm.and p))
    | _, _ => return none

/-- `v`, of `check`'s type `src`, where it meets the declared type `dst`: unchanged, or erring
where a part it carries into a `Nat` is negative (`natParts`). -/
def natMeet {Φ Γ} (cx : Cx) (src dst : CTy) (v : STm Φ Γ) : E (STm Φ Γ) := do
  let x := cx.temp "natMap"
  let Γx := Γ.extend x v.ty
  let some p ← natParts cx 64 Γx src dst ⟨v.ty, ← varAt (Φ := Φ) (Γ := Γx) x v.ty⟩
    | return v
  return ⟨v.ty, Tm.letIn x v.tm (Tm.ite p (← varAt x v.ty) (Tm.unreachable v.ty))⟩

/-- `Seq.elems a i s`: the set of the elements of `s`, `s[i - 1]` for `i` in `1..=len(s)`. -/
def seqElems {Φ Γ} {t : Ty} (a i : Var) (s : Tm Φ Γ (.seq t)) : E (Tm Φ Γ (.set t)) := do
  let Γa := Γ.extend a (.seq t)
  let Γi := Γa.extend i .int
  let av ← varAt (Φ := Φ) (Γ := Γa) a (.seq t)
  let av' ← varAt (Φ := Φ) (Γ := Γi) a (.seq t)
  let iv ← varAt (Φ := Φ) (Γ := Γi) i .int
  return Tm.letIn a s (Tm.comp i (Tm.rangeSet (Tm.intLit 1) (Tm.seqLen av)) (Tm.boolLit true)
    (Tm.seqIdx av' (Tm.sub iv (Tm.intLit 1))))

/-- `s.min()` or `s.max()` (`Elab`'s, with `once`): `CHOOSE x ∈ s : ∀ y ∈ s : x ≤ y`. -/
def minMax (Φ : FnTyEnv) (Γ : TyEnv) (cx : Cx) (isMin : Bool) (r : Tm Φ Γ (.set .int)) :
    E (Tm Φ Γ .int) := do
  let (x, y) := (cx.temp "minX", cx.temp "minY")
  let mk (Γ0 : TyEnv) (sv : Var) : E (Tm Φ Γ0 .int) := do
    let s1 ← varAt (Φ := Φ) (Γ := Γ0) sv (.set .int)
    let s2 ← varAt (Φ := Φ) (Γ := Γ0.extend x .int) sv (.set .int)
    let Γxy := (Γ0.extend x .int).extend y .int
    let xv ← varAt (Φ := Φ) (Γ := Γxy) x .int
    let yv ← varAt (Φ := Φ) (Γ := Γxy) y .int
    return Tm.choose x s1 (Tm.forallIn y s2 (if isMin then Tm.le xv yv else Tm.le yv xv))
  match r.e with
  | .var z => mk Γ z
  | _ =>
    let sn := cx.temp "minSet"
    return Tm.letIn sn r (← mk (Γ.extend sn (.set .int)) sn)


end Pipeline.Surface.Tr
