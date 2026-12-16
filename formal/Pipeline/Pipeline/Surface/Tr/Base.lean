import Pipeline.Layout
import Pipeline.FxTyping
import Pipeline.Surface.Front

/-!
# The translator's terms: Typed TLA with their typing (F0019 S4e)

The translator (`Pipeline/Surface/Tr`) reads `check`'s tree with the types and name resolution
`check` records, and gives Typed TLA terms in `elab`'s layout. Every term it builds is a `Tm`:
the term with a derivation of `HasTypeM` at the type it is built at. So a model the translator
gives is well typed by construction (part (A) of S4e); no proof about the translator is needed
for that, only the constructors here.

`Tm Φ Γ τ` is a term of type `τ` under functions `Φ` and locals `Γ`. The smart constructors
below build the term and its derivation together, and check what the typing rule needs of
the parts' types, failing otherwise: the failure is the translator's, never a wrong term.
-/

namespace Pipeline.Surface.Tr

open TypedTLA

/-- All compiler binders are dollar-prefixed and dot-free. Escape scope
separators even in identifiers supplied directly in a graph. -/
private def fragment (s : String) : String :=
  let escape (c : Char) := if c == '.' then ['%', 'd'] else if c == '%' then ['%', '%'] else [c]
  String.ofList (s.toList.flatMap escape)

def generated (role : String) (suffix : String := "") : Var :=
  "$" ++ fragment role ++ fragment suffix

theorem generated_ne_source (role suffix scope x : String) :
    generated role suffix ≠ scope ++ "." ++ x := by
  intro h
  have dot : '.' ∈ (generated role suffix).toList := by
    rw [h]
    simp [show ".".toList = ['.'] from rfl]
  have clean (s : String) : '.' ∉ (fragment s).toList := by
    simp only [fragment, String.toList_ofList, List.mem_flatMap]
    rintro ⟨c, _, h⟩
    split at h
    · simp at h
    · split at h <;> simp_all <;> subst c <;> contradiction
  simp [generated, clean, show "$".toList = ['$'] from rfl] at dot

theorem generated_ne_state (role suffix : String) :
    generated role suffix ≠ "self" ∧ generated role suffix ≠ "next" := by
  have head : (generated role suffix).toList.head? = some '$' := by
    simp [generated, show "$".toList = ['$'] from rfl]
  constructor <;> intro eq <;> rw [eq] at head <;> revert head <;> decide

/-- A term with its typing. -/
structure Tm (Φ : FnTyEnv) (Γ : TyEnv) (τ : Ty) where
  e : Expr
  ok : HasTypeM Φ Γ e τ

/-- A term of some type. -/
structure STm (Φ : FnTyEnv) (Γ : TyEnv) where
  ty : Ty
  tm : Tm Φ Γ ty

abbrev E := Except String

namespace Tm

variable {Φ : FnTyEnv} {Γ : TyEnv}

/-- A term at a type equal to its own. -/
def cast {τ τ' : Ty} (t : Tm Φ Γ τ) (h : τ = τ') : Tm Φ Γ τ' := ⟨t.e, h ▸ t.ok⟩

/-- `t` at type `τ'`, or an error naming what was built. -/
def at? {τ : Ty} (t : Tm Φ Γ τ) (τ' : Ty) (what : String) : E (Tm Φ Γ τ') :=
  if h : τ = τ' then pure (t.cast h) else throw s!"translator: {what} has the wrong type"

def boolLit (b : Bool) : Tm Φ Γ .bool := ⟨.boolLit b, .boolLit⟩
def intLit (n : Int) : Tm Φ Γ .int := ⟨.intLit n, .intLit⟩
def atomLit (a : Nat) : Tm Φ Γ .atom := ⟨.atomLit a, .atomLit⟩

def var (x : Var) : E (STm Φ Γ) :=
  match h : Γ x with
  | some τ => pure ⟨τ, ⟨.var x, .var h⟩⟩
  | none => throw s!"translator: unbound {x}"

def not (a : Tm Φ Γ .bool) : Tm Φ Γ .bool := ⟨.not a.e, .not a.ok⟩
def and (a b : Tm Φ Γ .bool) : Tm Φ Γ .bool := ⟨.and a.e b.e, .and a.ok b.ok⟩
def or (a b : Tm Φ Γ .bool) : Tm Φ Γ .bool := ⟨.or a.e b.e, .or a.ok b.ok⟩
def imp (a b : Tm Φ Γ .bool) : Tm Φ Γ .bool := ⟨.imp a.e b.e, .imp a.ok b.ok⟩
def eq {τ} (a b : Tm Φ Γ τ) : Tm Φ Γ .bool := ⟨.eq a.e b.e, .eq a.ok b.ok⟩
def ite {τ} (c : Tm Φ Γ .bool) (a b : Tm Φ Γ τ) : Tm Φ Γ τ := ⟨.ite c.e a.e b.e, .ite c.ok a.ok b.ok⟩
def add (a b : Tm Φ Γ .int) : Tm Φ Γ .int := ⟨.add a.e b.e, .add a.ok b.ok⟩
def sub (a b : Tm Φ Γ .int) : Tm Φ Γ .int := ⟨.sub a.e b.e, .subOp a.ok b.ok⟩
def mul (a b : Tm Φ Γ .int) : Tm Φ Γ .int := ⟨.mul a.e b.e, .mul a.ok b.ok⟩
def div (a b : Tm Φ Γ .int) : Tm Φ Γ .int := ⟨.div a.e b.e, .div a.ok b.ok⟩
def mod (a b : Tm Φ Γ .int) : Tm Φ Γ .int := ⟨.mod a.e b.e, .mod a.ok b.ok⟩
def lt (a b : Tm Φ Γ .int) : Tm Φ Γ .bool := ⟨.lt a.e b.e, .lt a.ok b.ok⟩
def le (a b : Tm Φ Γ .int) : Tm Φ Γ .bool := ⟨.le a.e b.e, .le a.ok b.ok⟩
def pair {a b} (x : Tm Φ Γ a) (y : Tm Φ Γ b) : Tm Φ Γ (.pair a b) := ⟨.pair x.e y.e, .pair x.ok y.ok⟩
def fst {a b} (x : Tm Φ Γ (.pair a b)) : Tm Φ Γ a := ⟨.fst x.e, .fst x.ok⟩
def snd {a b} (x : Tm Φ Γ (.pair a b)) : Tm Φ Γ b := ⟨.snd x.e, .snd x.ok⟩
def inl {a} (b : Ty) (x : Tm Φ Γ a) : Tm Φ Γ (.sum a b) := ⟨.inl x.e, .inl x.ok⟩
def inr {b} (a : Ty) (x : Tm Φ Γ b) : Tm Φ Γ (.sum a b) := ⟨.inr x.e, .inr x.ok⟩
def setEmpty (τ : Ty) : Tm Φ Γ (.set τ) := ⟨.setEmpty, .setEmpty⟩
def setInsert {τ} (x : Tm Φ Γ τ) (s : Tm Φ Γ (.set τ)) : Tm Φ Γ (.set τ) :=
  ⟨.setInsert x.e s.e, .setInsert x.ok s.ok⟩
def rangeSet (lo hi : Tm Φ Γ .int) : Tm Φ Γ (.set .int) := ⟨.rangeSet lo.e hi.e, .rangeSet lo.ok hi.ok⟩
def mem {τ} (x : Tm Φ Γ τ) (s : Tm Φ Γ (.set τ)) : Tm Φ Γ .bool := ⟨.mem x.e s.e, .mem x.ok s.ok⟩
def setUnion {τ} (a b : Tm Φ Γ (.set τ)) : Tm Φ Γ (.set τ) := ⟨.setUnion a.e b.e, .setUnion a.ok b.ok⟩
def setInter {τ} (a b : Tm Φ Γ (.set τ)) : Tm Φ Γ (.set τ) := ⟨.setInter a.e b.e, .setInter a.ok b.ok⟩
def setDiff {τ} (a b : Tm Φ Γ (.set τ)) : Tm Φ Γ (.set τ) := ⟨.setDiff a.e b.e, .setDiff a.ok b.ok⟩
/-! Fixed-width integers (`u8..u64`, `i8..i64`): Typed TLA's own bit vectors (`Ty.bv`). -/
def bvLit (s : Signedness) (w : IntWidth) (n : Int) : Tm Φ Γ (.bv s w) :=
  ⟨.bvLit s w (BitVec.ofInt w.bits n), .bvLit⟩
def bvArith {s w} (mode : ArithMode) (op : BvArithOp) (a b : Tm Φ Γ (.bv s w)) : Tm Φ Γ (.bv s w) :=
  ⟨.bvArith mode op a.e b.e, .bvArith a.ok b.ok⟩
def bvDivRem {s w} (isRem : Bool) (a b : Tm Φ Γ (.bv s w)) : Tm Φ Γ (.bv s w) :=
  ⟨.bvDivRem isRem a.e b.e, .bvDivRem a.ok b.ok⟩
def bvBitwise {s w} (op : BvBitOp) (a b : Tm Φ Γ (.bv s w)) : Tm Φ Γ (.bv s w) :=
  ⟨.bvBitwise op a.e b.e, .bvBitwise a.ok b.ok⟩
def bvNot {s w} (a : Tm Φ Γ (.bv s w)) : Tm Φ Γ (.bv s w) := ⟨.bvNot a.e, .bvNot a.ok⟩
/-- Checked conversion of an integer to a fixed-width type (`to_u8`). -/
def bvCastInt (s : Signedness) (w : IntWidth) (a : Tm Φ Γ .int) : Tm Φ Γ (.bv s w) :=
  ⟨.bvCast s w a.e, .bvCastInt a.ok⟩
/-- Checked conversion between fixed-width types (`to_u16` of a `u8`). -/
def bvCastBv {s' w'} (s : Signedness) (w : IntWidth) (a : Tm Φ Γ (.bv s' w')) : Tm Φ Γ (.bv s w) :=
  ⟨.bvCast s w a.e, .bvCastBv a.ok⟩
/-- A fixed-width integer's value (`to_int`). -/
def bvToInt {s w} (a : Tm Φ Γ (.bv s w)) : Tm Φ Γ .int := ⟨.bvToInt a.e, .bvToInt a.ok⟩
/-- `a < b` (`strict`) or `a ≤ b`, by the type's signedness. -/
def bvCmp {s w} (strict : Bool) (a b : Tm Φ Γ (.bv s w)) : Tm Φ Γ .bool :=
  ⟨.bvCmp strict a.e b.e, .bvCmp a.ok b.ok⟩

def setCard {τ} (a : Tm Φ Γ (.set τ)) : Tm Φ Γ .int := ⟨.setCard a.e, .setCard a.ok⟩
def bigUnion {τ} (a : Tm Φ Γ (.set (.set τ))) : Tm Φ Γ (.set τ) := ⟨.bigUnion a.e, .bigUnion a.ok⟩
def powerset {τ} (a : Tm Φ Γ (.set τ)) : Tm Φ Γ (.set (.set τ)) := ⟨.powerset a.e, .powerset a.ok⟩
def setMaps {k v} (d : Tm Φ Γ (.set k)) (r : Tm Φ Γ (.set v)) : Tm Φ Γ (.set (.map k v)) :=
  ⟨.setMaps d.e r.e, .setMaps d.ok r.ok⟩
def mapEmpty (k v : Ty) : Tm Φ Γ (.map k v) := ⟨.mapEmpty, .mapEmpty⟩
def mapIdx {k v} (m : Tm Φ Γ (.map k v)) (x : Tm Φ Γ k) : Tm Φ Γ v := ⟨.mapIdx m.e x.e, .mapIdx m.ok x.ok⟩
def mapUpdate {k v} (m : Tm Φ Γ (.map k v)) (x : Tm Φ Γ k) (y : Tm Φ Γ v) : Tm Φ Γ (.map k v) :=
  ⟨.mapUpdate m.e x.e y.e, .mapUpdate m.ok x.ok y.ok⟩
def mapDom {k v} (m : Tm Φ Γ (.map k v)) : Tm Φ Γ (.set k) := ⟨.mapDom m.e, .mapDom m.ok⟩
def seqEmpty (τ : Ty) : Tm Φ Γ (.seq τ) := ⟨.seqEmpty, .seqEmpty⟩
def seqSingle {τ} (x : Tm Φ Γ τ) : Tm Φ Γ (.seq τ) := ⟨.seqSingle x.e, .seqSingle x.ok⟩
def head {τ} (s : Tm Φ Γ (.seq τ)) : Tm Φ Γ τ := ⟨.head s.e, .head s.ok⟩
def tail {τ} (s : Tm Φ Γ (.seq τ)) : Tm Φ Γ (.seq τ) := ⟨.tail s.e, .tail s.ok⟩
def seqAppend {τ} (a b : Tm Φ Γ (.seq τ)) : Tm Φ Γ (.seq τ) := ⟨.seqAppend a.e b.e, .seqAppend a.ok b.ok⟩
def seqLen {τ} (s : Tm Φ Γ (.seq τ)) : Tm Φ Γ .int := ⟨.seqLen s.e, .seqLen s.ok⟩
def seqIdx {τ} (s : Tm Φ Γ (.seq τ)) (i : Tm Φ Γ .int) : Tm Φ Γ τ := ⟨.seqIdx s.e i.e, .seqIdx s.ok i.ok⟩
def seqSlice {τ} (s : Tm Φ Γ (.seq τ)) (lo hi : Tm Φ Γ .int) : Tm Φ Γ (.seq τ) :=
  ⟨.seqSlice s.e lo.e hi.e, .seqSlice s.ok lo.ok hi.ok⟩

def letIn {a b} (x : Var) (v : Tm Φ Γ a) (body : Tm Φ (Γ.extend x a) b) : Tm Φ Γ b :=
  ⟨.letIn x v.e body.e, .letIn v.ok body.ok⟩
def forallIn {τ} (x : Var) (d : Tm Φ Γ (.set τ)) (body : Tm Φ (Γ.extend x τ) .bool) : Tm Φ Γ .bool :=
  ⟨.forallIn x d.e body.e, .forallIn d.ok body.ok⟩
def existsIn {τ} (x : Var) (d : Tm Φ Γ (.set τ)) (body : Tm Φ (Γ.extend x τ) .bool) : Tm Φ Γ .bool :=
  ⟨.existsIn x d.e body.e, .existsIn d.ok body.ok⟩
def comp {a b} (x : Var) (d : Tm Φ Γ (.set a)) (p : Tm Φ (Γ.extend x a) .bool)
    (body : Tm Φ (Γ.extend x a) b) : Tm Φ Γ (.set b) :=
  ⟨.comp x d.e p.e body.e, .comp d.ok p.ok body.ok⟩
def mapOf {a b} (x : Var) (d : Tm Φ Γ (.set a)) (body : Tm Φ (Γ.extend x a) b) : Tm Φ Γ (.map a b) :=
  ⟨.mapOf x d.e body.e, .mapOf d.ok body.ok⟩
def choose {τ} (x : Var) (d : Tm Φ Γ (.set τ)) (p : Tm Φ (Γ.extend x τ) .bool) : Tm Φ Γ τ :=
  ⟨.choose x d.e p.e, .choose d.ok p.ok⟩
def matchSum {a b τ} (s : Tm Φ Γ (.sum a b)) (x : Var) (l : Tm Φ (Γ.extend x a) τ) (y : Var)
    (r : Tm Φ (Γ.extend y b) τ) : Tm Φ Γ τ :=
  ⟨.matchSum s.e x l.e y r.e, .matchSum s.ok l.ok r.ok⟩

/-- `f arg`, where `Φ` gives `f` the argument type of `arg` and the result type `r`. -/
def call {a} (f : Var) (arg : Tm Φ Γ a) (r : Ty) : E (Tm Φ Γ r) :=
  match h : Φ f with
  | some (a', r') =>
    if ha : a' = a ∧ r' = r then pure ⟨.call f arg.e, .call (by rw [h, ha.1, ha.2]) arg.ok⟩
    else throw s!"translator: the call of {f} at another type"
  | none => throw s!"translator: no recursive function {f} in scope"
/-- `e` with `f` the recursive function `fun x => body`. -/
def letRec {a r τ} (f x : Var) (body : Tm (Φ.extend f a r) (Γ.extend x a) r)
    (e : Tm (Φ.extend f a r) Γ τ) : Tm Φ Γ τ :=
  ⟨.letRec f x body.e e.e, .letRec body.ok e.ok⟩

/-- `CHOOSE x ∈ {} : TRUE`, of every type: errs where evaluated (`Elab.unreachable`). -/
def unreachable (τ : Ty) : Tm Φ Γ τ :=
  ⟨.choose (generated "ignore") .setEmpty (.boolLit true), .choose .setEmpty .boolLit⟩

/-! ## Records and variants in `elab`'s layout (`Front.tupTy`, `Front.sumTy`) -/

/-- `Layout.tup`, typed. -/
def tup : (ts : List Ty) → (xs : List (STm Φ Γ)) → xs.map (·.ty) = ts → Tm Φ Γ (Front.tupTy ts)
  | [], [], _ => ⟨.boolLit true, .boolLit⟩
  | [t], [x], h => by simp at h; exact ⟨x.tm.e, h ▸ x.tm.ok⟩
  | t :: t' :: ts, x :: x' :: xs, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    obtain ⟨h1, h2⟩ := h
    let rest := tup (t' :: ts) (x' :: xs) (by simp [h2])
    exact ⟨.pair x.tm.e rest.e, .pair (h1 ▸ x.tm.ok) rest.ok⟩
  | [], _ :: _, h | _ :: _, [], h => by simp at h

theorem tup_e : (ts : List Ty) → (xs : List (STm Φ Γ)) → (h : xs.map (·.ty) = ts) →
    (tup ts xs h).e = Pipeline.tup (xs.map (·.tm.e))
  | [], [], _ => rfl
  | [_], [_], _ => rfl
  | _ :: _ :: _, _ :: _ :: _, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    simp only [tup, List.map_cons, Pipeline.tup]
    exact congrArg _ (tup_e _ (_ :: _) (by simp [h.2]))
  | [], _ :: _, h | _ :: _, [], h => by simp at h

/-- Field `i` of a record (`Layout.fld i ts.length`), typed. -/
def field : (ts : List Ty) → (i : Nat) → Tm Φ Γ (Front.tupTy ts) → E (STm Φ Γ)
  | [t], 0, x => pure ⟨t, x⟩
  | t :: _ :: _, 0, x => pure ⟨t, fst x⟩
  | _ :: t' :: ts, i + 1, x => field (t' :: ts) i (snd x)
  | _, _, _ => throw "translator: no such field"

/-- Constructor `i` of a variant whose payload types are `ts` (`Elab.inject`), typed. -/
def inject : (ts : List Ty) → (i : Nat) → STm Φ Γ → E (Tm Φ Γ (Front.sumTy ts))
  | [t], 0, p => p.tm.at? t "a constructor's payload"
  | t :: t' :: ts, 0, p => do return inl (Front.sumTy (t' :: ts)) (← p.tm.at? t "a constructor's payload")
  | t :: t' :: ts, i + 1, p => do return inr t (← inject (t' :: ts) i p)
  | _, _, _ => throw "translator: no such constructor"

end Tm

end Pipeline.Surface.Tr

namespace Pipeline.Surface.Tr

open TypedTLA

/-- An action with its typing: every state it yields has type `τ`. -/
structure Ta (Φ : FnTyEnv) (Γ : TyEnv) (τ : Ty) where
  a : Action
  ok : HasActionTypeM Φ Γ a τ

namespace Ta

variable {Φ : FnTyEnv} {Γ : TyEnv} {τ : Ty}

def ret (e : Tm Φ Γ τ) : Ta Φ Γ τ := ⟨.ret e.e, .ret e.ok⟩
def letAct {t} (x : Var) (e : Tm Φ Γ t) (a : Ta Φ (Γ.extend x t) τ) : Ta Φ Γ τ :=
  ⟨.letAct x e.e a.a, .letAct e.ok a.ok⟩
def req (c : Tm Φ Γ .bool) (a : Ta Φ Γ τ) : Ta Φ Γ τ := ⟨.req c.e a.a, .req c.ok a.ok⟩
def oneOf {t} (x : Var) (d : Tm Φ Γ (.set t)) (a : Ta Φ (Γ.extend x t) τ) : Ta Φ Γ τ :=
  ⟨.oneOf x d.e a.a, .oneOf d.ok a.ok⟩
/-- The branches of an `any`, with the typing of the `any`. -/
def branches : List (Ta Φ Γ τ) → { bs : List Action // HasActionTypeM Φ Γ (.any bs) τ }
  | [] => ⟨[], .anyNil⟩
  | a :: rest => let r := branches rest; ⟨a.a :: r.1, .anyCons a.ok r.2⟩
def any (as : List (Ta Φ Γ τ)) : Ta Φ Γ τ := let r := branches as; ⟨.any r.1, r.2⟩

end Ta

end Pipeline.Surface.Tr

namespace Pipeline.Surface.Tr

open TypedTLA

/-- An action that may perform operations, with its typing (`FActTyped`). -/
structure Tf (O : OpTys) (Φ : FnTyEnv) (Γ : TyEnv) (τ : Ty) where
  a : FAct
  ok : FActTyped O Φ Γ a τ

namespace Tf

variable {O : OpTys} {Φ : FnTyEnv} {Γ : TyEnv} {τ : Ty}

def ret (e : Tm Φ Γ τ) : Tf O Φ Γ τ := ⟨.ret e.e, .ret e.ok⟩
def letAct {t} (x : Var) (e : Tm Φ Γ t) (a : Tf O Φ (Γ.extend x t) τ) : Tf O Φ Γ τ :=
  ⟨.letAct x e.e a.a, .letAct e.ok a.ok⟩
def req (c : Tm Φ Γ .bool) (a : Tf O Φ Γ τ) : Tf O Φ Γ τ := ⟨.req c.e a.a, .req c.ok a.ok⟩
def oneOf {t} (x : Var) (d : Tm Φ Γ (.set t)) (a : Tf O Φ (Γ.extend x t) τ) : Tf O Φ Γ τ :=
  ⟨.oneOf x d.e a.a, .oneOf d.ok a.ok⟩
def branches : List (Tf O Φ Γ τ) → { bs : List FAct // FActTyped O Φ Γ (.any bs) τ }
  | [] => ⟨[], .anyNil⟩
  | a :: rest => let r := branches rest; ⟨a.a :: r.1, .anyCons a.ok r.2⟩
def any (as : List (Tf O Φ Γ τ)) : Tf O Φ Γ τ := let r := branches as; ⟨.any r.1, r.2⟩
/-- `op n arg x k`, if `O` gives `n` the argument and result types the source does. -/
def op (n : OpName) (a r : Ty) (arg : Tm Φ Γ a) (x : Var) (k : Tf O Φ (Γ.extend x r) τ) :
    E (Tf O Φ Γ τ) :=
  if h : O n = some (a, r) then pure ⟨.op n arg.e x k.a, .op h arg.ok k.ok⟩
  else throw s!"translator: the operation {n} at types the handler does not have"

end Tf

/-- What a step is read as: an action (`Ta`), or the predicate that it has a step
(`Elab.enabledOf`). The translator of steps builds one of these by these operations. -/
structure Alg (Φ : FnTyEnv) (F : TyEnv → Type) where
  letAct : {Γ : TyEnv} → {t : Ty} → (x : Var) → Tm Φ Γ t → F (Γ.extend x t) → F Γ
  req : {Γ : TyEnv} → Tm Φ Γ .bool → F Γ → F Γ
  any : {Γ : TyEnv} → List (F Γ) → F Γ
  oneOf : {Γ : TyEnv} → {t : Ty} → (x : Var) → Tm Φ Γ (.set t) → F (Γ.extend x t) → F Γ
  /-- Perform operation `n` (argument type `a`, result type `r`) and go on with its result as
  `x`: the effect form's operations. A reading without operations refuses it. -/
  op : {Γ : TyEnv} → (n : OpName) → (a r : Ty) → Tm Φ Γ a → (x : Var) → F (Γ.extend x r) →
    E (F Γ)

/-- `Alg.op` of a reading without operations. -/
def noOp {Φ : FnTyEnv} {F : TyEnv → Type} {Γ : TyEnv} (n : OpName) (a r : Ty) (_ : Tm Φ Γ a)
    (x : Var) (_ : F (Γ.extend x r)) : E (F Γ) :=
  throw s!"translator: the operation {n} outside the effect form"

/-- Steps as actions yielding values of type `τ`. -/
def Alg.act (Φ : FnTyEnv) (τ : Ty) : Alg Φ (fun Γ => Ta Φ Γ τ) where
  letAct := Ta.letAct
  req := Ta.req
  any := Ta.any
  oneOf := Ta.oneOf
  op := noOp (F := fun Γ => Ta Φ Γ τ)

/-- Steps of the effect form, with operations typed by `O`. -/
def Alg.fx (O : OpTys) (Φ : FnTyEnv) (τ : Ty) : Alg Φ (fun Γ => Tf O Φ Γ τ) where
  letAct := Tf.letAct
  req := Tf.req
  any := Tf.any
  oneOf := Tf.oneOf
  op := Tf.op

/-- `Elab.enabledAny`: a disjunction, `false` for none. -/
def enabledAny {Φ Γ} : List (Tm Φ Γ .bool) → Tm Φ Γ .bool
  | [] => Tm.boolLit false
  | [a] => a
  | a :: as => Tm.or a (enabledAny as)

/-- Steps as the predicate that there is one (`Elab.enabledOf`): `any` a disjunction, a
choice an `exists`, a guard a conjunction. -/
def Alg.enabled (Φ : FnTyEnv) : Alg Φ (fun Γ => Tm Φ Γ .bool) where
  letAct := Tm.letIn
  req := Tm.and
  any := enabledAny
  oneOf := Tm.existsIn
  op := noOp (F := fun Γ => Tm Φ Γ .bool)

end Pipeline.Surface.Tr
