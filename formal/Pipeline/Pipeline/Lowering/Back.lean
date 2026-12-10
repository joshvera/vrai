import Pipeline.Surface.Diff
import Pipeline.IR.Values
import SpockIR.Sorted

/-!
# IR values in `elabModel`'s layout (F0020, L2)

`bk p` reads an IR value of program `p` as the Typed TLA value `elabModel` computes with: a
struct or tuple is its fields as right-nested pairs (`tupV`), constructor `i` of a variant with
`n` constructors is `injectV i n` of its fields, an atom is its index, sets, sequences and maps
keep their elements in order. It is `Pipeline.Surface.back` made total and structural: `back`
re-sorts sets and maps, `bk` does not need to, because on the values below it preserves the
order.

`VT p t v` is the typing that makes that so: `v` has the shape of the IR type `t`, and every set
in it is strictly increasing (and every map strictly increasing by key) in spock's order. Integer
types are one shape: `int`, `nat` and ranges type every integer (ranges are checked on states,
not here).

* `cmp_bk`: on two values of one type, `bk` preserves spock's order (Typed TLA's `Val.cmp` of
  the images is `SpockIR.Val.cmp`).
* `canon_bk`: the image of a typed value is canonical (`Pipeline.IR.Canon`).
* `beq_bk`: spock's equality test on two values of one type is equality of the images.
* `VT.of_compat`: a value of type `t` has every type `compat` accepts for `t`.
-/

namespace Pipeline.Lowering

open TypedTLA (Val)
open Pipeline.Surface (tupV payloadV injectV)
open SpockIR (Program TyId TypeId TypeDefKind)

abbrev IVal := SpockIR.Val

/-- The kind of type definition `d`. -/
def kindOf (p : Program) (d : TypeId) : Option TypeDefKind := (p.types[d]?).map (·.kind)

/-- The number of constructors of the variant `d` (`0` if it is none). -/
def nCtors (p : Program) (d : TypeId) : Nat :=
  match kindOf p d with
  | some (.variant cs) => cs.length
  | _ => 0

mutual
/-- **An IR value in `elabModel`'s layout.** -/
def bk (p : Program) : IVal → Val
  | .bool b => .bool b
  | .int n => .int n
  | .atom _ i => .atom i
  | .struct _ fs => tupV (bkL p fs)
  | .tuple es => tupV (bkL p es)
  | .ctor d i fs => injectV i (nCtors p d) (payloadV (bkL p fs))
  | .set es => .set (bkL p es)
  | .seq es => .seq (bkL p es)
  | .map es => .map (bkP p es)
def bkL (p : Program) : List IVal → List Val
  | [] => []
  | x :: xs => bk p x :: bkL p xs
def bkP (p : Program) : List (IVal × IVal) → List (Val × Val)
  | [] => []
  | (k, v) :: es => (bk p k, bk p v) :: bkP p es
end

theorem bkL_eq_map (p : Program) : ∀ xs : List IVal, bkL p xs = xs.map (bk p)
  | [] => rfl
  | x :: xs => by simp [bkL, bkL_eq_map p xs]

theorem bkP_eq_map (p : Program) :
    ∀ es : List (IVal × IVal), bkP p es = es.map fun e => (bk p e.1, bk p e.2)
  | [] => rfl
  | (k, v) :: es => by simp [bkP, bkP_eq_map p es]

theorem length_bkL (p : Program) (xs : List IVal) : (bkL p xs).length = xs.length := by
  simp [bkL_eq_map]

theorem length_bkP (p : Program) (es : List (IVal × IVal)) : (bkP p es).length = es.length := by
  simp [bkP_eq_map]

/-- An integer type: every integer has it. -/
def IsInt (p : Program) (t : TyId) : Prop :=
  p.tys[t]? = some .int ∨ p.tys[t]? = some .nat ∨ ∃ lo hi, p.tys[t]? = some (.range lo hi)

/-- Strictly increasing in spock's order. -/
abbrev IInc (xs : List IVal) : Prop := xs.Pairwise fun a b => SpockIR.Val.cmp a b = .lt

/-- Strictly increasing by key in spock's order. -/
abbrev IIncK (es : List (IVal × IVal)) : Prop :=
  es.Pairwise fun a b => SpockIR.Val.cmp a.1 b.1 = .lt

mutual
/-- **`v` is a value of the IR type `t`**, with its sets and maps in spock's canonical form. -/
def VT (p : Program) (t : TyId) : IVal → Prop
  | .bool _ => p.tys[t]? = some .bool
  | .int _ => IsInt p t
  | .atom d i => p.tys[t]? = some (.defn d) ∧ ∃ ns, kindOf p d = some (.atoms ns) ∧ i < ns.length
  | .struct d fs => p.tys[t]? = some (.defn d) ∧
      ∃ flds, kindOf p d = some (.struct flds) ∧ VTL p (flds.map (·.ty)) fs
  | .ctor d i fs => p.tys[t]? = some (.defn d) ∧
      ∃ cs c, kindOf p d = some (.variant cs) ∧ cs[i]? = some c ∧ VTL p (c.fields.map (·.ty)) fs
  | .tuple es => ∃ ts, p.tys[t]? = some (.tuple ts) ∧ VTL p ts es
  | .set es => ∃ e, p.tys[t]? = some (.set e) ∧ VTE p e es ∧ IInc es
  | .seq es => ∃ e, p.tys[t]? = some (.seq e) ∧ VTE p e es
  | .map es => ∃ k v, p.tys[t]? = some (.map k v) ∧ VTM p k v es ∧ IIncK es
/-- Each value has its type, in order. -/
def VTL (p : Program) : List TyId → List IVal → Prop
  | [], [] => True
  | t :: ts, x :: xs => VT p t x ∧ VTL p ts xs
  | _, _ => False
/-- Every value has the type `e`. -/
def VTE (p : Program) (e : TyId) : List IVal → Prop
  | [] => True
  | x :: xs => VT p e x ∧ VTE p e xs
/-- Every key has the type `k` and every value the type `v`. -/
def VTM (p : Program) (k v : TyId) : List (IVal × IVal) → Prop
  | [] => True
  | (a, b) :: es => (VT p k a ∧ VT p v b) ∧ VTM p k v es
end

variable {p : Program}

theorem VTE_iff {e : TyId} : ∀ {xs : List IVal}, VTE p e xs ↔ ∀ x ∈ xs, VT p e x
  | [] => by simp [VTE]
  | x :: xs => by simp [VTE, VTE_iff (xs := xs)]

theorem VTM_iff {k v : TyId} :
    ∀ {es : List (IVal × IVal)}, VTM p k v es ↔ ∀ q ∈ es, VT p k q.1 ∧ VT p v q.2
  | [] => by simp [VTM]
  | (a, b) :: es => by simp [VTM, VTM_iff (es := es)]

theorem VTL.length : ∀ {ts : List TyId} {xs : List IVal}, VTL p ts xs → ts.length = xs.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by simp [VTL.length h.2]
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem VTE.replicate {e : TyId} : ∀ {xs : List IVal}, VTE p e xs →
    VTL p (List.replicate xs.length e) xs
  | [], _ => trivial
  | _ :: _, h => ⟨h.1, VTE.replicate h.2⟩

/-! ### The layout preserves the order -/

theorem cmp_tupV : ∀ {xs ys : List Val}, xs.length = ys.length →
    Val.cmp (tupV xs) (tupV ys) = Val.cmpList xs ys
  | [], [], _ => by simp [tupV, Val.cmp, Val.cmpList]
  | [x], [y], _ => by
    simp only [tupV, Val.cmpList]
    cases Val.cmp x y <;> rfl
  | x :: x' :: xs, y :: y' :: ys, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    simp only [tupV, Val.cmp, Val.cmpList]
    rw [cmp_tupV (xs := x' :: xs) (ys := y' :: ys) (by simp [h])]
    cases Val.cmp x y <;> rfl
  | [], _ :: _, h | _ :: _, [], h => by simp at h
  | [_], _ :: _ :: _, h | _ :: _ :: _, [_], h => by simp at h

theorem cmp_payloadV {xs ys : List Val} (h : xs.length = ys.length) :
    Val.cmp (payloadV xs) (payloadV ys) = Val.cmpList xs ys := by
  cases xs with
  | nil =>
    cases ys with
    | nil => simp [payloadV, Val.cmp, Val.cmpList]
    | cons => simp at h
  | cons x xs =>
    cases ys with
    | nil => simp at h
    | cons y ys => simp only [payloadV]; exact cmp_tupV h

theorem cmp_injectV : ∀ {i j n : Nat} {a b : Val}, i < n → j < n →
    Val.cmp (injectV i n a) (injectV j n b) =
      match compare i j with
      | .eq => Val.cmp a b
      | o => o
  | 0, 0, 1, a, b, _, _ => by simp [injectV]
  | 0, 0, n + 2, a, b, _, _ => by simp [injectV, Val.cmp]
  | 0, j + 1, n + 2, a, b, _, _ => by
    simp only [injectV, Val.cmp, Val.tagRank]
    rfl
  | i + 1, 0, n + 2, a, b, _, _ => by
    simp only [injectV, Val.cmp, Val.tagRank]
    rfl
  | i + 1, j + 1, n + 2, a, b, hi, hj => by
    simp only [injectV, Val.cmp]
    rw [cmp_injectV (n := n + 1) (by omega) (by omega)]
    simp [compare, compareOfLessAndEq]
  | 0, _ + 1, 1, _, _, _, hj | _ + 1, _, 1, _, _, hi, _ => by omega
  | _, _, 0, _, _, hi, _ => by omega

theorem compare_self' (n : Nat) : compare n n = .eq := Nat.compare_eq_eq.2 rfl

/-- The shape the IR type `t` gives its values, numbered as `SpockIR.Val.tagRank`. -/
def shapeOf (p : Program) (t : TyId) : Nat :=
  match p.tys[t]? with
  | some .bool => 0
  | some .int | some .nat | some (.range _ _) => 1
  | some (.defn d) => match kindOf p d with
    | some (.atoms _) => 2
    | some (.struct _) => 3
    | some (.variant _) => 4
    | _ => 9
  | some (.tuple _) => 5
  | some (.set _) => 6
  | some (.seq _) => 7
  | some (.map _ _) => 8
  | _ => 9

theorem shape_VT {t : TyId} {a : IVal} (h : VT p t a) : shapeOf p t = a.tagRank := by
  cases a with
  | bool => simp only [VT] at h; simp [shapeOf, h, SpockIR.Val.tagRank]
  | int =>
    simp only [VT, IsInt] at h
    rcases h with h | h | ⟨_, _, h⟩ <;> simp [shapeOf, h, SpockIR.Val.tagRank]
  | atom => obtain ⟨h, _, hk, -⟩ := h; simp [shapeOf, h, hk, SpockIR.Val.tagRank]
  | struct => obtain ⟨h, _, hk, -⟩ := h; simp [shapeOf, h, hk, SpockIR.Val.tagRank]
  | ctor => obtain ⟨h, _, _, hk, -⟩ := h; simp [shapeOf, h, hk, SpockIR.Val.tagRank]
  | tuple => obtain ⟨_, h, -⟩ := h; simp [shapeOf, h, SpockIR.Val.tagRank]
  | set => obtain ⟨_, h, -⟩ := h; simp [shapeOf, h, SpockIR.Val.tagRank]
  | seq => obtain ⟨_, h, -⟩ := h; simp [shapeOf, h, SpockIR.Val.tagRank]
  | map => obtain ⟨_, _, h, -⟩ := h; simp [shapeOf, h, SpockIR.Val.tagRank]

mutual
/-- **`bk` preserves the order on values of one type.** -/
theorem cmp_bk : ∀ (a b : IVal) {t : TyId}, VT p t a → VT p t b →
    Val.cmp (bk p a) (bk p b) = SpockIR.Val.cmp a b := by
  intro a b t ha hb
  have h := (shape_VT ha).symm.trans (shape_VT hb)
  cases a <;> cases b <;> simp only [SpockIR.Val.tagRank, reduceCtorEq] at h <;> (try omega)
  case bool.bool => simp only [bk, Val.cmp, SpockIR.Val.cmp]
  case int.int => simp only [bk, Val.cmp, SpockIR.Val.cmp]
  case atom.atom => simp only [bk, Val.cmp, SpockIR.Val.cmp]
  case struct.struct d xs d' ys =>
    obtain ⟨h1, fs, hk, hx⟩ := ha
    obtain ⟨h1', fs', hk', hy⟩ := hb
    rw [h1] at h1'; cases h1'
    rw [hk] at hk'; cases hk'
    simp only [bk, SpockIR.Val.cmp]
    rw [cmp_tupV (by rw [length_bkL, length_bkL, ← hx.length, ← hy.length]), cmpL_bk xs ys hx hy]
  case tuple.tuple xs ys =>
    obtain ⟨ts, h1, hx⟩ := ha
    obtain ⟨ts', h1', hy⟩ := hb
    rw [h1] at h1'; cases h1'
    simp only [bk, SpockIR.Val.cmp]
    rw [cmp_tupV (by rw [length_bkL, length_bkL, ← hx.length, ← hy.length]), cmpL_bk xs ys hx hy]
  case ctor.ctor d i xs d' j ys =>
    obtain ⟨h1, cs, c, hk, hc, hx⟩ := ha
    obtain ⟨h1', cs', c', hk', hc', hy⟩ := hb
    rw [h1] at h1'; cases h1'
    rw [hk] at hk'; cases hk'
    have hn : nCtors p d = cs.length := by simp [nCtors, hk]
    have hi : i < cs.length := (List.getElem?_eq_some_iff.1 hc).1
    have hj : j < cs.length := (List.getElem?_eq_some_iff.1 hc').1
    simp only [bk, SpockIR.Val.cmp, hn]
    rw [cmp_injectV hi hj]
    by_cases hij : i = j
    · subst hij
      rw [hc] at hc'; cases hc'
      simp only [compare_self']
      rw [cmp_payloadV (by rw [length_bkL, length_bkL, ← hx.length, ← hy.length]),
        cmpL_bk xs ys hx hy]
    · cases h : compare i j
      · rfl
      · exact absurd (Nat.compare_eq_eq.1 h) hij
      · rfl
  case set.set xs ys =>
    obtain ⟨e, h1, hx, -⟩ := ha
    obtain ⟨e', h1', hy, -⟩ := hb
    rw [h1] at h1'; cases h1'
    simp only [bk, Val.cmp, SpockIR.Val.cmp, length_bkL]
    by_cases hl : xs.length = ys.length
    · have := cmpL_bk xs ys (hx.replicate) (hl ▸ hy.replicate)
      rw [hl, compare_self']; simp only [this]
    · cases h : compare xs.length ys.length
      · rfl
      · exact absurd (Nat.compare_eq_eq.1 h) hl
      · rfl
  case seq.seq xs ys =>
    obtain ⟨e, h1, hx⟩ := ha
    obtain ⟨e', h1', hy⟩ := hb
    rw [h1] at h1'; cases h1'
    simp only [bk, Val.cmp, SpockIR.Val.cmp, length_bkL]
    by_cases hl : xs.length = ys.length
    · have := cmpL_bk xs ys (hx.replicate) (hl ▸ hy.replicate)
      rw [hl, compare_self']; simp only [this]
    · cases h : compare xs.length ys.length
      · rfl
      · exact absurd (Nat.compare_eq_eq.1 h) hl
      · rfl
  case map.map xs ys =>
    obtain ⟨k, v, h1, hx, -⟩ := ha
    obtain ⟨k', v', h1', hy, -⟩ := hb
    rw [h1] at h1'; cases h1'
    simp only [bk, Val.cmp, SpockIR.Val.cmp, length_bkP]
    by_cases hl : xs.length = ys.length
    · rw [hl, compare_self']; simp only [cmpP_bk xs ys hx hy hl]
    · cases h : compare xs.length ys.length
      · rfl
      · exact absurd (Nat.compare_eq_eq.1 h) hl
      · rfl
theorem cmpL_bk : ∀ (xs ys : List IVal) {ts : List TyId}, VTL p ts xs → VTL p ts ys →
    Val.cmpList (bkL p xs) (bkL p ys) = SpockIR.Val.cmpL xs ys
  | [], [], _, _, _ => rfl
  | x :: xs, y :: ys, _ :: _, hx, hy => by
    simp only [bkL, Val.cmpList, SpockIR.Val.cmpL, cmp_bk x y hx.1 hy.1, cmpL_bk xs ys hx.2 hy.2]
    cases SpockIR.Val.cmp x y <;> rfl
  | [], _ :: _, [], _, hy | _ :: _, [], [], hx, _ => by first | exact hy.elim | exact hx.elim
  | [], _ :: _, _ :: _, hx, _ | _ :: _, [], _ :: _, _, hy => by first | exact hx.elim | exact hy.elim
  | _ :: _, _ :: _, [], hx, _ => hx.elim
theorem cmpP_bk : ∀ (xs ys : List (IVal × IVal)) {k v : TyId}, VTM p k v xs → VTM p k v ys →
    xs.length = ys.length →
    Val.cmpPairs (bkP p xs) (bkP p ys) = SpockIR.Val.cmpP xs ys
  | [], [], _, _, _, _, _ => rfl
  | (a, x) :: xs, (b, y) :: ys, _, _, hx, hy, hl => by
    simp only [bkP, Val.cmpPairs, SpockIR.Val.cmpP, cmp_bk a b hx.1.1 hy.1.1,
      cmp_bk x y hx.1.2 hy.1.2, cmpP_bk xs ys hx.2 hy.2 (by simpa using hl)]
    cases SpockIR.Val.cmp a b <;> cases SpockIR.Val.cmp x y <;> rfl
  | [], _ :: _, _, _, _, _, hl | _ :: _, [], _, _, _, _, hl => by simp at hl
end

/-! ### Images are canonical -/

open Pipeline.IR (Canon CanonL CanonP Inc IncK canonL_iff canonP_iff)

theorem canon_tupV : ∀ {xs : List Val}, (∀ x ∈ xs, Canon x) → Canon (tupV xs)
  | [], _ => by simp [tupV, Canon]
  | [x], h => by simpa [tupV] using h
  | x :: x' :: xs, h => by
    simp only [tupV, Canon]
    exact ⟨h x (by simp), canon_tupV fun y hy => h y (List.mem_cons_of_mem _ hy)⟩

theorem canon_payloadV {xs : List Val} (h : ∀ x ∈ xs, Canon x) : Canon (payloadV xs) := by
  cases xs with
  | nil => simp [payloadV, Canon]
  | cons => exact canon_tupV h

theorem canon_injectV : ∀ {i n : Nat} {v : Val}, Canon v → Canon (injectV i n v)
  | 0, 1, _, h => by simpa [injectV] using h
  | 0, 0, _, h | 0, _ + 2, _, h => by simp only [injectV, Canon]; exact h
  | _ + 1, 0, _, h => by simpa [injectV] using h
  | i + 1, n + 1, _, h => by simp only [injectV, Canon]; exact canon_injectV h

theorem inc_bkL {e : TyId} : ∀ {xs : List IVal}, VTE p e xs → IInc xs → Inc (bkL p xs)
  | [], _, _ => List.Pairwise.nil
  | x :: xs, hv, hi => by
    have hi := List.pairwise_cons.1 hi
    rw [bkL, Inc, List.pairwise_cons]
    refine ⟨fun y hy => ?_, inc_bkL hv.2 hi.2⟩
    rw [bkL_eq_map] at hy
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
    rw [cmp_bk x z hv.1 (VTE_iff.1 hv.2 z hz)]
    exact hi.1 z hz

theorem incK_bkP {k v : TyId} : ∀ {es : List (IVal × IVal)}, VTM p k v es → IIncK es →
    IncK (bkP p es)
  | [], _, _ => List.Pairwise.nil
  | (a, b) :: es, hv, hi => by
    have hi := List.pairwise_cons.1 hi
    rw [bkP, IncK, List.pairwise_cons]
    refine ⟨fun q hq => ?_, incK_bkP hv.2 hi.2⟩
    rw [bkP_eq_map] at hq
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hq
    rw [cmp_bk a z.1 hv.1.1 (VTM_iff.1 hv.2 z hz).1]
    exact hi.1 z hz

mutual
/-- **The image of a typed value is canonical.** -/
theorem canon_bk : ∀ {t : TyId} (a : IVal), VT p t a → Canon (bk p a)
  | _, .bool _, _ | _, .int _, _ | _, .atom .., _ => by simp [bk, Canon]
  | _, .struct _ fs, h => by
    obtain ⟨-, _, -, hx⟩ := h
    exact canon_tupV (canonL_iff.1 (canonL_bk fs hx))
  | _, .tuple fs, h => by
    obtain ⟨_, -, hx⟩ := h
    exact canon_tupV (canonL_iff.1 (canonL_bk fs hx))
  | _, .ctor _ _ fs, h => by
    obtain ⟨-, _, _, -, -, hx⟩ := h
    exact canon_injectV (canon_payloadV (canonL_iff.1 (canonL_bk fs hx)))
  | _, .set xs, h => by
    obtain ⟨_, -, hx, hi⟩ := h
    exact ⟨canonL_bk xs hx.replicate, inc_bkL hx hi⟩
  | _, .seq xs, h => by
    obtain ⟨_, -, hx⟩ := h
    exact canonL_bk xs hx.replicate
  | _, .map es, h => by
    obtain ⟨_, _, -, hx, hi⟩ := h
    exact ⟨canonP_bk es hx, incK_bkP hx hi⟩
theorem canonL_bk : ∀ {ts : List TyId} (xs : List IVal), VTL p ts xs → CanonL (bkL p xs)
  | [], [], _ => trivial
  | _ :: _, x :: xs, h => ⟨canon_bk x h.1, canonL_bk xs h.2⟩
  | [], _ :: _, h | _ :: _, [], h => h.elim
theorem canonP_bk : ∀ {k v : TyId} (es : List (IVal × IVal)), VTM p k v es → CanonP (bkP p es)
  | _, _, [], _ => trivial
  | _, _, (a, b) :: es, h => ⟨⟨canon_bk a h.1.1, canon_bk b h.1.2⟩, canonP_bk es h.2⟩
end

/-- **Spock's equality test on two values of one type is equality of their images.** -/
theorem beq_bk {t : TyId} {a b : IVal} (ha : VT p t a) (hb : VT p t b) :
    (SpockIR.Val.cmp a b == .eq) = decide (bk p a = bk p b) := by
  rw [← cmp_bk a b ha hb]
  by_cases h : bk p a = bk p b
  · simp [h, (Val.cmp_eq_iff _ _).2 rfl]
  · have : Val.cmp (bk p a) (bk p b) ≠ .eq := fun e => h ((Val.cmp_eq_iff _ _).1 e)
    simp [h, this]

/-! ### Typed values are compatible -/

mutual
/-- Two values of one type are compatible (`SpockIR.Val.compat`), so that the IR's sorted-list
lemmas (`SpockIR.Sorted`) apply to them. -/
theorem compat_VT : ∀ (a b : IVal) {t : TyId}, VT p t a → VT p t b →
    SpockIR.Val.compat a b = true := by
  intro a b t ha hb
  have h := (shape_VT ha).symm.trans (shape_VT hb)
  cases a <;> cases b <;> simp only [SpockIR.Val.tagRank, reduceCtorEq] at h <;> (try omega)
  case bool.bool => rfl
  case int.int => rfl
  case atom.atom d i d' j =>
    obtain ⟨h1, -⟩ := ha; obtain ⟨h1', -⟩ := hb
    rw [h1] at h1'; cases h1'; simp [SpockIR.Val.compat]
  case struct.struct d xs d' ys =>
    obtain ⟨h1, fs, hk, hx⟩ := ha; obtain ⟨h1', fs', hk', hy⟩ := hb
    rw [h1] at h1'; cases h1'; rw [hk] at hk'; cases hk'
    simp [SpockIR.Val.compat, compatZ_VT xs ys hx hy]
  case tuple.tuple xs ys =>
    obtain ⟨ts, h1, hx⟩ := ha; obtain ⟨ts', h1', hy⟩ := hb
    rw [h1] at h1'; cases h1'
    simp [SpockIR.Val.compat, compatZ_VT xs ys hx hy]
  case ctor.ctor d i xs d' j ys =>
    obtain ⟨h1, cs, c, hk, hc, hx⟩ := ha; obtain ⟨h1', cs', c', hk', hc', hy⟩ := hb
    rw [h1] at h1'; cases h1'; rw [hk] at hk'; cases hk'
    by_cases hij : i = j
    · subst hij; rw [hc] at hc'; cases hc'
      simp [SpockIR.Val.compat, compatZ_VT xs ys hx hy]
    · simp [SpockIR.Val.compat, hij]
  case set.set xs ys =>
    obtain ⟨e, h1, hx, -⟩ := ha; obtain ⟨e', h1', hy, -⟩ := hb
    rw [h1] at h1'; cases h1'
    simp only [SpockIR.Val.compat]; exact compatA_VT xs ys hx hy
  case seq.seq xs ys =>
    obtain ⟨e, h1, hx⟩ := ha; obtain ⟨e', h1', hy⟩ := hb
    rw [h1] at h1'; cases h1'
    simp only [SpockIR.Val.compat]; exact compatA_VT xs ys hx hy
  case map.map xs ys =>
    obtain ⟨k, v, h1, hx, -⟩ := ha; obtain ⟨k', v', h1', hy, -⟩ := hb
    rw [h1] at h1'; cases h1'
    simp only [SpockIR.Val.compat]; exact compatP_VT xs ys hx hy
theorem compatZ_VT : ∀ (xs ys : List IVal) {ts : List TyId}, VTL p ts xs → VTL p ts ys →
    SpockIR.Val.compatZ xs ys = true
  | [], [], _, _, _ => rfl
  | x :: xs, y :: ys, _ :: _, hx, hy => by
    simp [SpockIR.Val.compatZ, compat_VT x y hx.1 hy.1, compatZ_VT xs ys hx.2 hy.2]
  | [], _ :: _, [], _, hy | _ :: _, [], [], hx, _ => by first | exact hy.elim | exact hx.elim
  | [], _ :: _, _ :: _, hx, _ | _ :: _, [], _ :: _, _, hy => by first | exact hx.elim | exact hy.elim
  | _ :: _, _ :: _, [], hx, _ => hx.elim
theorem compatA_VT : ∀ (xs ys : List IVal) {e : TyId}, VTE p e xs → VTE p e ys →
    SpockIR.Val.compatA xs ys = true
  | [], _, _, _, _ => by simp [SpockIR.Val.compatA]
  | x :: xs, ys, _, hx, hy => by
    simp only [SpockIR.Val.compatA, Bool.and_eq_true, List.all_eq_true]
    exact ⟨fun y hy' => compat_VT x y hx.1 (VTE_iff.1 hy y hy'), compatA_VT xs ys hx.2 hy⟩
theorem compatP_VT : ∀ (xs ys : List (IVal × IVal)) {k v : TyId}, VTM p k v xs → VTM p k v ys →
    SpockIR.Val.compatP xs ys = true
  | [], _, _, _, _, _ => by simp [SpockIR.Val.compatP]
  | (a, b) :: xs, ys, _, _, hx, hy => by
    simp only [SpockIR.Val.compatP, Bool.and_eq_true, List.all_eq_true]
    exact ⟨fun q hq => by
      simp [compat_VT a q.1 hx.1.1 (VTM_iff.1 hy q hq).1, compat_VT b q.2 hx.1.2 (VTM_iff.1 hy q hq).2],
      compatP_VT xs ys hx.2 hy⟩
end

/-- Values of one type are pairwise compatible. -/
theorem pc_VTE {e : TyId} {xs : List IVal} (h : VTE p e xs) : SpockIR.Val.PC xs :=
  fun a ha b hb => compat_VT a b (VTE_iff.1 h a ha) (VTE_iff.1 h b hb)

/-! ### Deciding the typing of a value -/

/-- `t` is an integer type, decided. -/
def isIntB (p : Program) (t : TyId) : Bool :=
  match p.tys[t]? with
  | some .int | some .nat | some (.range _ _) => true
  | _ => false

theorem isInt_of {t : TyId} (h : isIntB p t = true) : IsInt p t := by
  unfold isIntB at h; unfold IsInt
  split at h <;> simp_all

/-- Each element less than the next. -/
def chainB : List IVal → Bool
  | x :: y :: rest => SpockIR.Val.cmp x y == .lt && chainB (y :: rest)
  | _ => true

/-- Each key less than the next. -/
def chainKB : List (IVal × IVal) → Bool
  | x :: y :: rest => SpockIR.Val.cmp x.1 y.1 == .lt && chainKB (y :: rest)
  | _ => true

mutual
/-- `VT p t v`, decided. -/
def vtB (p : Program) (t : TyId) : IVal → Bool
  | .bool _ => match p.tys[t]? with
    | some .bool => true
    | _ => false
  | .int _ => isIntB p t
  | .atom d i => match p.tys[t]? with
    | some (.defn d') => d' == d && match kindOf p d with
      | some (.atoms ns) => decide (i < ns.length)
      | _ => false
    | _ => false
  | .struct d fs => match p.tys[t]? with
    | some (.defn d') => d' == d && match kindOf p d with
      | some (.struct flds) => vtBL p (flds.map (·.ty)) fs
      | _ => false
    | _ => false
  | .ctor d i fs => match p.tys[t]? with
    | some (.defn d') => d' == d && match kindOf p d with
      | some (.variant cs) => match cs[i]? with
        | some c => vtBL p (c.fields.map (·.ty)) fs
        | none => false
      | _ => false
    | _ => false
  | .tuple es => match p.tys[t]? with
    | some (.tuple ts) => vtBL p ts es
    | _ => false
  | .set es => match p.tys[t]? with
    | some (.set e) => vtBE p e es && chainB es
    | _ => false
  | .seq es => match p.tys[t]? with
    | some (.seq e) => vtBE p e es
    | _ => false
  | .map es => match p.tys[t]? with
    | some (.map k v) => vtBM p k v es && chainKB es
    | _ => false
def vtBL (p : Program) : List TyId → List IVal → Bool
  | [], [] => true
  | t :: ts, x :: xs => vtB p t x && vtBL p ts xs
  | _, _ => false
def vtBE (p : Program) (e : TyId) : List IVal → Bool
  | [] => true
  | x :: xs => vtB p e x && vtBE p e xs
def vtBM (p : Program) (k v : TyId) : List (IVal × IVal) → Bool
  | [] => true
  | (a, b) :: es => (vtB p k a && vtB p v b) && vtBM p k v es
end

theorem inc_of_chain {e : TyId} : ∀ {xs : List IVal}, VTE p e xs → chainB xs = true → IInc xs
  | [], _, _ => List.Pairwise.nil
  | [_], _, _ => List.pairwise_singleton _ _
  | x :: y :: rest, hv, hc => by
    simp only [chainB, Bool.and_eq_true, beq_iff_eq] at hc
    have ih := inc_of_chain hv.2 hc.2
    refine List.Pairwise.cons (fun z hz => ?_) ih
    rcases List.mem_cons.1 hz with rfl | hz
    · exact hc.1
    · have hyz := List.rel_of_pairwise_cons ih hz
      have hx := hv.1; have hy := hv.2.1; have hz' := VTE_iff.1 hv.2.2 z hz
      rw [← cmp_bk x y hx hy] at hc
      rw [← cmp_bk y z hy hz'] at hyz
      rw [← cmp_bk x z hx hz']
      exact Val.cmp_lt_trans hc.1 hyz

theorem incK_of_chain {k v : TyId} : ∀ {es : List (IVal × IVal)}, VTM p k v es →
    chainKB es = true → IIncK es
  | [], _, _ => List.Pairwise.nil
  | [_], _, _ => List.pairwise_singleton _ _
  | x :: y :: rest, hv, hc => by
    simp only [chainKB, Bool.and_eq_true, beq_iff_eq] at hc
    have ih := incK_of_chain hv.2 hc.2
    refine List.Pairwise.cons (fun z hz => ?_) ih
    rcases List.mem_cons.1 hz with rfl | hz
    · exact hc.1
    · have hyz := List.rel_of_pairwise_cons ih hz
      have hx := hv.1.1; have hy := hv.2.1.1; have hz' := (VTM_iff.1 hv.2.2 z hz).1
      rw [← cmp_bk x.1 y.1 hx hy] at hc
      rw [← cmp_bk y.1 z.1 hy hz'] at hyz
      rw [← cmp_bk x.1 z.1 hx hz']
      exact Val.cmp_lt_trans hc.1 hyz

mutual
theorem vt_of : ∀ {t : TyId} (v : IVal), vtB p t v = true → VT p t v
  | t, .bool _, h => by
    simp only [vtB] at h; simp only [VT]; split at h <;> simp_all
  | t, .int _, h => isInt_of h
  | t, .atom d i, h => by
    simp only [vtB] at h; split at h
    · next d' hd =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, h⟩ := h
      split at h
      · next ns hk => exact ⟨hd, ns, hk, by simpa using h⟩
      · cases h
    · cases h
  | t, .struct d fs, h => by
    simp only [vtB] at h; split at h
    · next d' hd =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, h⟩ := h
      split at h
      · next flds hk => exact ⟨hd, flds, hk, vtL_of fs h⟩
      · cases h
    · cases h
  | t, .ctor d i fs, h => by
    simp only [vtB] at h; split at h
    · next d' hd =>
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨rfl, h⟩ := h
      split at h
      · next cs hk =>
        split at h
        · next c hc => exact ⟨hd, cs, c, hk, hc, vtL_of fs h⟩
        · cases h
      · cases h
    · cases h
  | t, .tuple es, h => by
    simp only [vtB] at h; split at h
    · next ts hd => exact ⟨ts, hd, vtL_of es h⟩
    · cases h
  | t, .set es, h => by
    simp only [vtB] at h; split at h
    · next e hd =>
      simp only [Bool.and_eq_true] at h
      have hv := vtE_of es h.1
      exact ⟨e, hd, hv, inc_of_chain hv h.2⟩
    · cases h
  | t, .seq es, h => by
    simp only [vtB] at h; split at h
    · next e hd => exact ⟨e, hd, vtE_of es h⟩
    · cases h
  | t, .map es, h => by
    simp only [vtB] at h; split at h
    · next k v hd =>
      simp only [Bool.and_eq_true] at h
      have hv := vtM_of es h.1
      exact ⟨k, v, hd, hv, incK_of_chain hv h.2⟩
    · cases h
theorem vtL_of : ∀ {ts : List TyId} (xs : List IVal), vtBL p ts xs = true → VTL p ts xs
  | [], [], _ => trivial
  | _ :: _, x :: xs, h => by
    simp only [vtBL, Bool.and_eq_true] at h
    exact ⟨vt_of x h.1, vtL_of xs h.2⟩
  | [], _ :: _, h | _ :: _, [], h => by simp [vtBL] at h
theorem vtE_of : ∀ {e : TyId} (xs : List IVal), vtBE p e xs = true → VTE p e xs
  | _, [], _ => trivial
  | _, x :: xs, h => by
    simp only [vtBE, Bool.and_eq_true] at h
    exact ⟨vt_of x h.1, vtE_of xs h.2⟩
theorem vtM_of : ∀ {k v : TyId} (es : List (IVal × IVal)), vtBM p k v es = true → VTM p k v es
  | _, _, [], _ => trivial
  | _, _, (a, b) :: es, h => by
    simp only [vtBM, Bool.and_eq_true] at h
    exact ⟨⟨vt_of a h.1.1, vt_of b h.1.2⟩, vtM_of es h.2⟩
end

end Pipeline.Lowering
