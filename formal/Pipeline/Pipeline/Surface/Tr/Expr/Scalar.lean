import Pipeline.Surface.Tr.Cx

/-! # Bitvectors and integer ranges (F0019 S4e) -/

namespace Pipeline.Surface.Tr

open TypedTLA
open Pipeline.Surface.Front (CTy)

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
  let x := generated "bounds"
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
  let x := generated "range"
  let t := Ty.pair .int (.pair .int .int)
  let v ← varAt (Φ := Φ) (Γ := Γ.extend x t) x t
  let n := Tm.fst v
  let l := Tm.fst (Tm.snd v)
  let h := Tm.snd (Tm.snd v)
  return Tm.letIn x (Tm.pair a (Tm.pair lo hi))
    (Tm.and (Tm.le l n) (if inclusive then Tm.le n h else Tm.lt n h))

end Pipeline.Surface.Tr
