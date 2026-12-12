import Discipline.TrSpec

/-!
# The meaning of a translated step

`Tr` (`Discipline.TrSpec`) relates a step to its term. This file proves that the term means the
step. The IR runs the step in the real environment `real`; the term threads the placeholder
environment `ph` as its frame datum and keeps handles in the calculus environment `env`. The
invariant `Loc` relates the three by the shape of each local (`RelV`). Under it,

* `tr_fwd`: a successor of the step (`SpockIR.Steps`) is a good run of the term, once the
  returned handle is put into the carrier field;
* `tr_bwd`: a run of the term is a successor of the step in the same way, unless the step can
  fail.

The expressions that pass a handler on are related case by case (`let_rel`, `recv_rel`,
`yield_rel`); every other expression is clean and has one value in both environments
(`Discipline.Clean`).
-/

namespace SpockIR.Val
private theorem ncmp_self (n : Nat) : compare n n = .eq := Nat.compare_eq_eq.mpr rfl
mutual
/-- Spock's order is reflexive. -/
theorem cmp_self : (v : Val) → cmp v v = .eq
  | .bool b => by cases b <;> rfl
  | .int n => by simp [cmp]
  | .atom _ i => by simp [cmp]
  | .struct _ xs => by simp only [cmp]; exact cmpL_self xs
  | .ctor _ i xs => by simp only [cmp, ncmp_self]; exact cmpL_self xs
  | .tuple xs => by simp only [cmp]; exact cmpL_self xs
  | .set xs => by simp only [cmp, ncmp_self]; exact cmpL_self xs
  | .seq xs => by simp only [cmp, ncmp_self]; exact cmpL_self xs
  | .map es => by simp only [cmp, ncmp_self]; exact cmpP_self es
theorem cmpL_self : (xs : List Val) → cmpL xs xs = .eq
  | [] => rfl
  | x :: xs => by simp only [cmpL, cmp_self x]; exact cmpL_self xs
theorem cmpP_self : (es : List (Val × Val)) → cmpP es es = .eq
  | [] => rfl
  | (a, x) :: es => by simp only [cmpP, cmp_self a, cmp_self x]; exact cmpP_self es
end

/-- The value a key was just put at. -/
theorem lookup_put_self (k v : Val) : ∀ es, lookup k (put k v es) = some v
  | [] => by simp [put, lookup, cmp_self]
  | (k', v') :: rest => by
    unfold put
    split
    · simp [lookup, cmp_self]
    · simp [lookup, cmp_self]
    · next h =>
      simp only [lookup, h]
      exact lookup_put_self k v rest

/-- Two puts at one key are the last. -/
theorem put_put (k v w : Val) : ∀ es, put k w (put k v es) = put k w es
  | [] => by simp [put, cmp_self]
  | (k', v') :: rest => by
    cases h : cmp k k' with
    | lt => simp only [put, h, cmp_self]
    | eq => simp only [put, h, cmp_self]
    | gt => simp only [put, h]; rw [put_put k v w rest]

end SpockIR.Val

namespace Discipline

open SpockIR
open Composed
open Composed.Source (SEval upd Var)

/-- Put the handle back into a state's carrier field. -/
def plug (cf : Nat) : Val → Val → Val
  | .struct T fs, t => .struct T (fs.set cf t)
  | v, _ => v

/-- A state's carrier field. -/
def carrier (cf : Nat) : Val → Option Val
  | .struct _ fs => fs[cf]?
  | _ => none

/-- Component `c` of a handle: with one carrier field the handle itself; with several, the
handle is the tuple of the carrier fields and this is its component `c`. -/
def part : List Nat → Nat → Val → Val
  | [_], _, m => m
  | _, c, .tuple xs => xs.getD c P
  | _, _, m => m

/-- The fields `is`, numbered from `c`, set to the handle's components. -/
def plugN (cf : List Nat) (t : Val) : List Nat → Nat → List Val → List Val
  | [], _, fs => fs
  | i :: is, c, fs => plugN cf t is (c + 1) (fs.set i (part cf c t))

/-- A state's fields with the handle put back into the carrier fields. -/
def plugF : List Nat → List Val → Val → List Val
  | [i], fs, t => fs.set i t
  | cf, fs, t => plugN cf t cf 0 fs

/-- The carrier fields are fields of a struct with `n` fields. -/
def fitsF : List Nat → Nat → Prop
  | [i], n => i < n
  | cf, n => ∀ i ∈ cf, i < n

/-- With several carrier fields, the handle is the tuple of them. -/
def TupOK : List Nat → Val → Prop
  | [_], _ => True
  | cf, t => ∃ xs, t = .tuple xs ∧ xs.length = cf.length

theorem TupOK.multi {cf : List Nat} {t : Val} (hm : 1 < cf.length) (h : TupOK cf t) :
    ∃ xs, t = .tuple xs ∧ xs.length = cf.length := by
  match cf, hm, h with
  | _ :: _ :: _, _, h => exact h

theorem TupOK.of_multi {cf : List Nat} {xs : List Val} (hl : xs.length = cf.length) :
    TupOK cf (.tuple xs) := by
  match cf with
  | [_] => trivial
  | [] => exact ⟨xs, rfl, hl⟩
  | _ :: _ :: _ => exact ⟨xs, rfl, hl⟩

theorem Layout.multi_iff {L : Layout} : L.multi = true ↔ 1 < L.cf.length := by
  simp [Layout.multi]

/-- A layout with one carrier field. -/
theorem Layout.single {L : Layout} (hm : L.multi = false) (hne : L.cf ≠ []) : L.cf = [L.cf0] := by
  have h1 : L.cf.length ≤ 1 := by simpa [Layout.multi] using hm
  unfold Layout.cf0
  match hc : L.cf, h1, hne with
  | [], _, hne => exact absurd rfl hne
  | [_], _, _ => rfl
  | _ :: _ :: _, h1, _ => simp at h1

/-- Put the handle back into a state's carrier fields. -/
def plugL (cf : List Nat) : Val → Val → Val
  | .struct T fs, t => .struct T (plugF cf fs t)
  | v, _ => v

/-- A state's carrier fields, as the handle: the field itself, or the tuple of the fields. -/
def carrierL : List Nat → Val → Option Val
  | [i], .struct _ fs => fs[i]?
  | cf, .struct _ fs => (cf.mapM (fs[·]?)).map .tuple
  | _, _ => none

/-- The calculus value `x` is a handle whose component `c` is `m`. -/
def hndAt : List Nat → Nat → Source.Val Val Val → Val → Prop
  | [_], _, x, m => x = .hnd m
  | cf, c, x, m => ∃ mh, x = .hnd mh ∧ part cf c mh = m

/-- The model's `Den`. -/
def Layout.den (L : Layout) (c : Ctx) (fuel : Nat) : Den :=
  { c, fuel, impl := L.impl, res := fun o => ((L.mark o).map (·.res)).getD false,
    rd := L.rimpl }

/-- An operation with a result yields a `(handler, result)` pair: the typing of `-> (H, T)`. -/
def OpsPair (K : Den) : Prop :=
  ∀ o t args y s₀, K.res o = true → (actionProg K.c K.fuel o (t :: args)).Run s₀ (.ok () y) →
    ∃ t' r, y = .tuple [t', r]

/-! ## The invariant -/

/-- The calculus environment of the instance. -/
abbrev CEnv := Source.Env Val Val

/-- A local's real and placeholder values, by its shape: data are equal; a state is the
placeholder state with the handle of its variable in the carrier field; a handler is the handle
of its variable; an operation's result is the handle of its variable and the placeholder's
result. -/
def RelV (cf : List Nat) (env : CEnv) : Shape → Val → Val → Prop
  | .data, v, w => v = w
  | .st h, v, w => ∃ t T fs, env h = .hnd t ∧ w = .struct T fs ∧ fitsF cf fs.length ∧
      v = .struct T (plugF cf fs t)
  | .hnd h, v, _ => env h = .hnd v
  | .pair h, v, w => ∃ t r a, env h = .hnd t ∧ v = .tuple [t, r] ∧ w = .tuple [a, r]
  | .key av, v, w => v = w ∧ ∃ rest, env av = .data (.seq (v :: rest))
  | .inst h _ c none, v, _ => hndAt cf c (env h) v
  | .inst h h₀ c (some av), v, _ => ∃ m k rest m', env h₀ = .hnd m ∧
      env av = .data (.seq (k :: rest)) ∧ updatePath [.index k] (part cf c m) v = .ok m' ∧
      hndAt cf c (env h) m'
  | .pairAt h _ c none, v, w => ∃ t r a, v = .tuple [t, r] ∧ w = .tuple [a, r] ∧
      hndAt cf c (env h) t
  | .pairAt h h₀ c (some av), v, w => ∃ t r a m k rest m', v = .tuple [t, r] ∧
      w = .tuple [a, r] ∧ env h₀ = .hnd m ∧ env av = .data (.seq (k :: rest)) ∧
      updatePath [.index k] (part cf c m) t = .ok m' ∧ hndAt cf c (env h) m'

/-- With one carrier field the relations are the handle's own. -/
@[simp] theorem plugF_one (i : Nat) (fs : List Val) (t : Val) : plugF [i] fs t = fs.set i t := rfl
@[simp] theorem fitsF_one (i n : Nat) : fitsF [i] n = (i < n) := rfl
@[simp] theorem part_one (i c : Nat) (m : Val) : part [i] c m = m := rfl
@[simp] theorem hndAt_one (i c : Nat) (x : Source.Val Val Val) (m : Val) :
    hndAt [i] c x m = (x = .hnd m) := rfl
@[simp] theorem plugL_one (i : Nat) (s t : Val) : plugL [i] s t = plug i s t := by
  cases s <;> rfl
@[simp] theorem carrierL_one (i : Nat) (s : Val) : carrierL [i] s = carrier i s := by
  cases s <;> rfl

theorem RelV.st_one {cf : Nat} {env : CEnv} {h : Var} {v w : Val} :
    RelV [cf] env (.st h) v w ↔ ∃ t T fs, env h = .hnd t ∧ w = .struct T fs ∧ cf < fs.length ∧
      v = .struct T (fs.set cf t) := Iff.rfl

/-- The real and the placeholder environment: the same size, each local related by its shape. -/
def Loc (cf : List Nat) (env : CEnv) (sh : Shapes) (real ph : SpockIR.Env) : Prop :=
  real.size = ph.size ∧
    ∀ l (h₁ : l < real.size) (h₂ : l < ph.size), RelV cf env (sh.get l) real[l] ph[l]

/-- The calculus variables a shape names. -/
def hvar : Shape → List Var
  | .data => []
  | .st h | .hnd h | .pair h => [h]
  | .key av => [av]
  | .inst h h₀ _ av | .pairAt h h₀ _ av => h :: h₀ :: av.toList

/-- The variables of a frame are below `k`, and the variables its shapes name are not its frame
variable. -/
def FrOK (fr : Var) (sh : Shapes) (k : Nat) : Prop :=
  fr < k ∧ ∀ l h, h ∈ hvar (sh.get l) → h < k ∧ h ≠ fr

variable {cf : List Nat} {env : CEnv} {sh : Shapes} {real ph : SpockIR.Env}

/-- Related values agree outside the carrier field, as their shape's view says. -/
theorem plugN_length (cf : List Nat) (t : Val) :
    ∀ (is : List Nat) (c : Nat) (fs : List Val), (plugN cf t is c fs).length = fs.length
  | [], _, _ => rfl
  | _ :: is, _, _ => by simp only [plugN]; rw [plugN_length cf t is]; simp

theorem plugN_off (cf : List Nat) (t : Val) {i : Nat} :
    ∀ (is : List Nat) (c : Nat) (fs : List Val), i ∉ is → (plugN cf t is c fs)[i]? = fs[i]?
  | [], _, _, _ => rfl
  | j :: is, c, fs, hi => by
    simp only [List.mem_cons, not_or] at hi
    simp only [plugN]
    rw [plugN_off cf t is _ _ hi.2, List.getElem?_set_ne (Ne.symm hi.1)]

theorem plugF_length (cf : List Nat) (fs : List Val) (t : Val) :
    (plugF cf fs t).length = fs.length := by
  match cf with
  | [_] => simp [plugF]
  | [] => rfl
  | _ :: _ :: _ => exact plugN_length _ _ _ _ _

theorem plugF_off {cf : List Nat} {i : Nat} (fs : List Val) (t : Val) (hi : i ∉ cf) :
    (plugF cf fs t)[i]? = fs[i]? := by
  match cf, hi with
  | [_], hi => simp only [List.mem_singleton] at hi; simp [plugF, List.getElem?_set_ne (Ne.symm hi)]
  | [], _ => rfl
  | _ :: _ :: _, hi => exact plugN_off _ _ _ _ _ hi

theorem RelV.agV {shp : Shape} {v w : Val} (h : RelV cf env shp v w) : AgV cf shp.view v w := by
  cases shp with
  | data => exact h
  | st _ =>
    obtain ⟨t, T, fs, _, rfl, hlt, rfl⟩ := h
    exact ⟨T, _, fs, rfl, rfl, plugF_length _ _ _, fun i hi => plugF_off _ _ hi⟩
  | hnd _ => trivial
  | pair _ =>
    obtain ⟨t, r, a, _, rfl, rfl⟩ := h
    exact ⟨t, a, r, rfl, rfl⟩
  | key _ => exact h.1
  | inst _ _ _ _ => trivial
  | pairAt _ _ _ av =>
    cases av with
    | none =>
      obtain ⟨t, r, a, rfl, rfl, _⟩ := h
      exact ⟨t, a, r, rfl, rfl⟩
    | some _ =>
      obtain ⟨t, r, a, _, _, _, _, rfl, rfl, _⟩ := h
      exact ⟨t, a, r, rfl, rfl⟩

/-- A local's shape in the view is the view of its shape. -/
theorem Shapes.get_view (sh : Shapes) (l : LocalId) : sh.view.get l = (sh.get l).view := by
  unfold Shapes.view Shapes.get
  induction sh with
  | nil => rfl
  | cons a sh ih =>
    obtain ⟨a1, a2⟩ := a
    simp only [List.map, List.lookup]
    split <;> simp_all

/-- Related environments agree outside the carrier field, as the view of their shapes says. -/
theorem Loc.agE (h : Loc cf env sh real ph) : AgE cf sh.view real ph :=
  ⟨h.1, fun l h₁ h₂ => by rw [Shapes.get_view]; exact (h.2 l h₁ h₂).agV⟩

/-- A lookup after a filter on another key. -/
theorem lookup_filter_ne (sh : Shapes) {l l' : LocalId} (h : l' ≠ l) :
    (sh.filter (·.1 != l)).lookup l' = sh.lookup l' := by
  induction sh with
  | nil => rfl
  | cons a sh ih =>
    obtain ⟨a1, a2⟩ := a
    by_cases ha : a1 = l
    · subst ha
      have : (l' == a1) = false := by simpa using h
      simp [List.filter, List.lookup, this, ih]
    · have h1 : (a1 != l) = true := by simpa using ha
      simp only [List.filter, h1, List.lookup]
      split <;> simp [ih]

/-- The shape of a local after one is set. -/
theorem Shapes.get_set (sh : Shapes) (l l' : LocalId) (s : Shape) :
    (sh.set l s).get l' = if l' = l then s else sh.get l' := by
  unfold Shapes.set Shapes.get
  by_cases h : l' = l
  · subst h; simp [List.lookup]
  · have : (l' == l) = false := by simpa using h
    simp [List.lookup, this, h, lookup_filter_ne sh h]

/-- Binding a local to related values keeps the relation, with the local's new shape. -/
theorem Loc.put (h : Loc cf env sh real ph) {l : LocalId} {shp : Shape} {v w : Val}
    (hv : RelV cf env shp v w) : Loc cf env (sh.set l shp) (real.put l v) (ph.put l w) := by
  refine ⟨by simp [Env.put, h.1], fun i h₁ h₂ => ?_⟩
  have hr : i < real.size := by simpa [Env.put] using h₁
  have hp : i < ph.size := by simpa [Env.put] using h₂
  have e₁ : (real.put l v)[i] = if l = i then v else real[i] :=
    Array.getElem_setIfInBounds hr
  have e₂ : (ph.put l w)[i] = if l = i then w else ph[i] :=
    Array.getElem_setIfInBounds hp
  rw [e₁, e₂, Shapes.get_set]
  by_cases hi : l = i
  · subst hi; simpa using hv
  · simp only [hi, ite_false, Ne.symm hi]
    exact h.2 i hr hp

/-- Binding a data local to one value keeps the relation and the shapes. -/
theorem Loc.put_data (h : Loc cf env sh real ph) {l : LocalId} (hl : sh.get l = .data) (v : Val) :
    Loc cf env sh (real.put l v) (ph.put l v) := by
  refine ⟨(h.put (l := l) (shp := .data) (v := v) (w := v) rfl).1, fun i h₁ h₂ => ?_⟩
  have := (h.put (l := l) (shp := .data) (v := v) (w := v) rfl).2 i h₁ h₂
  rw [Shapes.get_set] at this
  by_cases hi : i = l
  · subst hi; rw [hl]; simpa using this
  · simpa [hi] using this

/-- A relation reads the environment only at the variables its shape names. -/
theorem RelV.congr_env {shp : Shape} {v w : Val} {env' : CEnv}
    (u : ∀ y, y ∈ hvar shp → env' y = env y) : RelV cf env' shp v w ↔ RelV cf env shp v w := by
  cases shp with
  | data => exact Iff.rfl
  | st hh => simp only [RelV, u hh (by simp [hvar])]
  | hnd hh => simp only [RelV, u hh (by simp [hvar])]
  | pair hh => simp only [RelV, u hh (by simp [hvar])]
  | key av => simp only [RelV, u av (by simp [hvar])]
  | inst hh h₀ c av =>
    cases av with
    | none => simp only [RelV, u hh (by simp [hvar])]
    | some a => simp only [RelV, u hh (by simp [hvar]), u h₀ (by simp [hvar]), u a (by simp [hvar])]
  | pairAt hh h₀ c av =>
    cases av with
    | none => simp only [RelV, u hh (by simp [hvar])]
    | some a => simp only [RelV, u hh (by simp [hvar]), u h₀ (by simp [hvar]), u a (by simp [hvar])]

/-- Rebinding a variable other than those a shape names keeps values related. -/
theorem RelV.upd_env {shp : Shape} {v w : Val} (h : RelV cf env shp v w) {x : Var}
    (val : Source.Val Val Val) (hx : ∀ h, h ∈ hvar shp → h ≠ x) :
    RelV cf (upd env x val) shp v w :=
  (RelV.congr_env fun y hy => Source.upd_other _ _ (hx y hy)).2 h

theorem Loc.upd_env (h : Loc cf env sh real ph) {x : Var} (val : Source.Val Val Val)
    (hx : ∀ l h, h ∈ hvar (sh.get l) → h ≠ x) : Loc cf (upd env x val) sh real ph :=
  ⟨h.1, fun l h₁ h₂ => (h.2 l h₁ h₂).upd_env val (hx l)⟩

/-- A frame whose variables are below `k` has them below any later bound. -/
theorem FrOK.mono {fr : Var} {k k' : Nat} (h : FrOK fr sh k) (hk : k ≤ k') : FrOK fr sh k' :=
  ⟨Nat.lt_of_lt_of_le h.1 hk, fun l hh hl => ⟨Nat.lt_of_lt_of_le (h.2 l hh hl).1 hk,
    (h.2 l hh hl).2⟩⟩

/-- Giving a local a shape whose handle variable is below `k` and not the frame variable keeps
the frame in order. -/
theorem FrOK.set {fr : Var} {k : Nat} (h : FrOK fr sh k) (l : LocalId) {shp : Shape}
    (hs : ∀ hh, hh ∈ hvar shp → hh < k ∧ hh ≠ fr) : FrOK fr (sh.set l shp) k :=
  ⟨h.1, fun l' hh hl => by
    rw [Shapes.get_set] at hl
    split at hl
    · exact hs hh hl
    · exact h.2 l' hh hl⟩

/-- A fresh variable is no handle variable of the frame. -/
theorem FrOK.fresh {fr : Var} {k : Nat} (h : FrOK fr sh k) {x : Var} (hx : k ≤ x) :
    ∀ l hh, hh ∈ hvar (sh.get l) → hh ≠ x :=
  fun l hh hl he => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (he ▸ (h.2 l hh hl).1) hx)

/-- The frame variable is no handle variable of the frame. -/
theorem FrOK.frame {fr : Var} {k : Nat} (h : FrOK fr sh k) :
    ∀ l hh, hh ∈ hvar (sh.get l) → hh ≠ fr :=
  fun l hh hl => (h.2 l hh hl).2

/-- A local is absent from both environments, or present in both and related. -/
theorem Loc.get (h : Loc cf env sh real ph) (l : LocalId) :
    (real[l]? = none ∧ ph[l]? = none) ∨
      ∃ v w, real[l]? = some v ∧ ph[l]? = some w ∧ RelV cf env (sh.get l) v w := by
  by_cases hlt : l < real.size
  · have hlt' : l < ph.size := h.1 ▸ hlt
    exact Or.inr ⟨_, _, Array.getElem?_eq_getElem hlt, Array.getElem?_eq_getElem hlt',
      h.2 l hlt hlt'⟩
  · have hlt' : ¬ l < ph.size := h.1 ▸ hlt
    exact Or.inl ⟨Array.getElem?_eq_none (Nat.le_of_not_lt hlt),
      Array.getElem?_eq_none (Nat.le_of_not_lt hlt')⟩

/-! ## Expressions that pass a handler on -/

variable {c : Ctx} {S : List FnReq}

/-- An expression is its kind with some type. -/
theorem exprKind_eq {e : Expr} {k : ExprKind} (h : exprKind e = k) : ∃ ty, e = .mk k ty := by
  obtain ⟨k', ty⟩ := e
  exact ⟨ty, by cases h; rfl⟩

/-- Equal results are related as data. -/
theorem RelM.of_eq {x y : M Val} (h : x = y) : RelM (RelV cf env .data) x y := by
  subst h
  cases x with
  | ok a => exact (rfl : a = a)
  | error e => exact (rfl : e = e)

/-- Related results, bound to continuations that keep the relation. -/
theorem RelM.bind {α β : Type} {R : α → α → Prop} {R' : β → β → Prop} {m m' : M α}
    {k k' : α → M β} (h : RelM R m m') (hk : ∀ a b, R a b → RelM R' (k a) (k' b)) :
    RelM R' (m >>= k) (m' >>= k') := by
  cases m <;> cases m' <;> first
    | exact h.elim
    | exact h
    | exact hk _ _ h

/-- A local's two values are related by its shape. -/
theorem local_rel (h : Loc cf env sh real ph) (n fuel : Nat) (l : LocalId) (ty : TyId) :
    RelM (RelV cf env (sh.get l)) (evalF (n + 1) c fuel real (.mk (.local_ l) ty))
      (evalF (n + 1) c fuel ph (.mk (.local_ l) ty)) := by
  simp only [evalF]
  rcases h.get l with ⟨h1, h2⟩ | ⟨v, w, h1, h2, hr⟩
  · rw [h1, h2]; exact rfl
  · rw [h1, h2]; exact hr

/-- The value a `let` binds, in both environments, by the shape the local gets. -/
theorem let_rel (hS : FnsOK c.prog cf S) {v : Expr} {shp : Shape} (hl : LetOK cf S sh v shp)
    (h : Loc cf env sh real ph) (n fuel : Nat) :
    RelM (RelV cf env shp) (evalF (n + 2) c fuel real v) (evalF (n + 2) c fuel ph v) := by
  rcases hl with ⟨hc, rfl⟩ | ⟨b, hb, rfl⟩ | ⟨b, ty, hh, hb, hp, rfl⟩ |
    ⟨b, ty, hh, hb', c', av, hb, hp, rfl⟩
  · exact RelM.of_eq (evalF_clean c cf S hS _ fuel hc h.agE)
  · obtain ⟨ty, rfl⟩ := exprKind_eq hb
    exact local_rel h _ fuel b ty
  · obtain ⟨ty', rfl⟩ := exprKind_eq hb
    simp only [evalF]
    rcases h.get b with ⟨h1, h2⟩ | ⟨v, w, h1, h2, hr⟩
    · rw [h1, h2]; exact rfl
    · rw [h1, h2]
      rw [hp] at hr
      obtain ⟨t, r, a, he, rfl, rfl⟩ := hr
      exact he
  · obtain ⟨ty', rfl⟩ := exprKind_eq hb
    simp only [evalF]
    rcases h.get b with ⟨h1, h2⟩ | ⟨v, w, h1, h2, hr⟩
    · rw [h1, h2]; exact rfl
    · rw [h1, h2]
      rw [hp] at hr
      cases av with
      | none =>
        obtain ⟨t, r, a, rfl, rfl, h4⟩ := hr
        exact h4
      | some av =>
        obtain ⟨t, r, a, m, kv, rest, m', rfl, rfl, h1, h2, h3, h4⟩ := hr
        exact ⟨m, kv, rest, m', h1, h2, h3, h4⟩

/-- The receiver of an operation, when the IR evaluates it, is the handle of its variable. -/
theorem recv_rel {cf : Nat} {e : Expr} {hv : Var} (hr : Recv cf sh e hv) (h : Loc [cf] env sh real ph)
    (n fuel : Nat) {t : Val} (he : evalF (n + 2) c fuel real e = .ok t) : env hv = .hnd t := by
  rcases hr with ⟨s, ty, hk, hs⟩ | ⟨l, hk, hs⟩
  · obtain ⟨ty', rfl⟩ := exprKind_eq hk
    simp only [evalF] at he
    rcases h.get s with ⟨h1, h2⟩ | ⟨v, w, h1, h2, hr⟩
    · rw [h1] at he; cases he
    · rw [h1] at he
      rw [hs] at hr
      obtain ⟨t0, T, fs, hh, rfl, hlt, rfl⟩ := RelV.st_one.1 hr
      have : (fs.set cf t0)[cf]? = some t0 := by simp [hlt]
      simp only [bind, Except.bind, pure, Except.pure, this] at he
      cases he
      exact hh
  · obtain ⟨ty, rfl⟩ := exprKind_eq hk
    simp only [evalF] at he
    rcases h.get l with ⟨h1, h2⟩ | ⟨v, w, h1, h2, hr⟩
    · rw [h1] at he; cases he
    · rw [h1] at he
      rw [hs] at hr
      cases he
      exact hr

/-- A list of expressions is evaluated head first. -/
theorem evalsF_cons (n fuel : Nat) (env' : SpockIR.Env) (e : Expr) (es : List Expr) :
    evalsF (n + 1) c fuel env' (e :: es) =
      (do let v ← evalF n c fuel env' e
          let vs ← evalsF (n + 1) c fuel env' es
          pure (v :: vs)) := by
  simp only [evalsF, List.mapM_cons]

/-- Lists evaluated element by element, each pair related by its position. -/
theorem mapM_relIdx {R : Nat → Val → Val → Prop} {f g : Expr → M Val} :
    ∀ (l : List Expr) (j : Nat), (∀ i e, l[i]? = some e → RelM (R (j + i)) (f e) (g e)) →
      RelM (fun vs ws => vs.length = l.length ∧ ws.length = l.length ∧
        ∀ i v w, vs[i]? = some v → ws[i]? = some w → R (j + i) v w) (l.mapM f) (l.mapM g)
  | [], j, _ => by
    simp only [List.mapM_nil]
    exact ⟨rfl, rfl, fun i v w hv => by simp at hv⟩
  | e :: l, j, h => by
    have h0 := h 0 e rfl
    have ih := mapM_relIdx l (j + 1) (fun i e' he' => by
      have := h (i + 1) e' (by simpa using he')
      rwa [show j + (i + 1) = j + 1 + i by omega] at this)
    simp only [List.mapM_cons]
    refine RelM.bind h0 fun a b hab => RelM.bind ih fun as bs habs => ?_
    refine ⟨by simp [habs.1], by simp [habs.2.1], fun i v w hv hw => ?_⟩
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hv hw
      subst hv hw
      exact hab
    | succ i =>
      simp only [List.getElem?_cons_succ] at hv hw
      have := habs.2.2 i v w hv hw
      rwa [show j + 1 + i = j + (i + 1) by omega] at this

/-! ### Yields -/

/-- A path with its indices evaluated, as `evalF` does for an update. -/
def pathV (n : Nat) (c : Ctx) (fuel : Nat) (env' : SpockIR.Env) (path : List PathStep) :
    M (List PathV) :=
  path.mapM fun
    | .field i => pure (PathV.field i)
    | .component i => pure (PathV.component i)
    | .index k => do return PathV.index (← evalF n c fuel env' k)

/-- One update of an update expression. -/
def upStep (n : Nat) (c : Ctx) (fuel : Nat) (env' : SpockIR.Env) (u : List PathStep × Expr)
    (cur : Val) : M Val := do
  let pv ← pathV n c fuel env' u.1
  let v ← evalF n c fuel env' u.2
  updatePath pv cur v

/-- The updates of an update expression, in order. -/
def upLoop (n : Nat) (c : Ctx) (fuel : Nat) (env' : SpockIR.Env) :
    List (List PathStep × Expr) → Val → M Val
  | [], cur => pure cur
  | u :: us, cur => do upLoop n c fuel env' us (← upStep n c fuel env' u cur)

/-- An update expression evaluates its base, then its updates in order. -/
theorem evalF_update (n fuel : Nat) (env' : SpockIR.Env) (b : Expr)
    (ups : List (List PathStep × Expr)) (ty : TyId) :
    evalF (n + 1) c fuel env' (.mk (.update b ups) ty) =
      (do upLoop n c fuel env' ups (← evalF n c fuel env' b)) := by
  simp only [evalF]
  refine bind_congr_right _ fun cur => ?_
  induction ups generalizing cur with
  | nil => rfl
  | cons u us ih =>
    simp only [List.forIn_cons, upLoop, upStep, pathV, bind_assoc, pure_bind]
    refine bind_congr_right _ fun pv => bind_congr_right _ fun v => bind_congr_right _ fun x => ?_
    exact ih x

/-- Setting the carrier field of a struct. -/
theorem updatePath_cf {T : TypeId} {gs : List Val} {i : Nat} (new : Val) (hlt : i < gs.length) :
    updatePath [.field i] (.struct T gs) new = .ok (.struct T (gs.set i new)) := by
  simp only [updatePath, setAt, List.getElem?_eq_getElem hlt]
  rfl

/-- An update off the carrier field commutes with the handle in it. -/
theorem updatePath_off {cf : Nat} {h : Var} {T : TypeId} {fs : List Val} {t : Val} {i : Nat}
    (pv : List PathV) (new : Val) (hi : i ≠ cf) (hlt : cf < fs.length) (he : env h = .hnd t) :
    RelM (RelV [cf] env (.st h)) (updatePath (.field i :: pv) (.struct T (fs.set cf t)) new)
      (updatePath (.field i :: pv) (.struct T fs) new) := by
  simp only [updatePath, setAt]
  have : (fs.set cf t)[i]? = fs[i]? := by simp [Ne.symm hi]
  rw [this]
  cases hf : fs[i]? with
  | none => exact rfl
  | some x =>
    simp only []
    cases hu : updatePath pv x new with
    | error e => exact rfl
    | ok y =>
      exact ⟨t, T, fs.set i y, he, rfl, by simpa using hlt, by
        show Val.struct T ((fs.set cf t).set i y) = _
        rw [List.set_comm _ _ (Ne.symm hi)]; rfl⟩

/-- One update of a yielded state keeps the state related, with the handle the update gives. -/
theorem upStep_rel {cf : Nat} (hS : FnsOK c.prog [cf] S) {u : List PathStep × Expr} {h h1 : Var}
    (hu : UpStep cf [cf] S sh u h h1) (hloc : Loc [cf] env sh real ph) (n fuel : Nat) {cr cp : Val}
    (hcur : RelV [cf] env (.st h) cr cp) :
    RelM (RelV [cf] env (.st h1)) (upStep (n + 1) c fuel real u cr)
      (upStep (n + 1) c fuel ph u cp) := by
  obtain ⟨path, v⟩ := u
  obtain ⟨t, T, fs, he, rfl, hlt, rfl⟩ := hcur
  rcases hu with ⟨hp, hl, hk, hs⟩ | ⟨i, rest, hp, hi, rfl, hv, hix⟩
  · obtain ⟨ty, hv⟩ := exprKind_eq hk
    dsimp only at hp hv
    subst hp hv
    have hpv : ∀ env' : SpockIR.Env,
        pathV (n + 1) c fuel env' [PathStep.field cf] = .ok [PathV.field cf] := fun _ => rfl
    simp only [upStep, hpv]
    have hlr := local_rel (c := c) hloc n fuel hl ty
    rw [hs] at hlr
    show RelM _ (evalF (n + 1) c fuel real _ >>= fun v => updatePath [PathV.field cf] _ v)
      (evalF (n + 1) c fuel ph _ >>= fun v => updatePath [PathV.field cf] _ v)
    refine RelM.bind hlr fun a b hab => ?_
    rw [updatePath_cf _ (by simpa using hlt), updatePath_cf _ hlt]
    exact ⟨a, T, fs.set cf b, hab, rfl, by simpa using hlt, by simp⟩
  · dsimp only at hp
    subst hp
    have hveq : evalF (n + 1) c fuel real v = evalF (n + 1) c fuel ph v :=
      evalF_clean c [cf] S hS _ fuel hv hloc.agE
    have hpeq : pathV (n + 1) c fuel real (PathStep.field i :: rest) =
        pathV (n + 1) c fuel ph (PathStep.field i :: rest) := by
      refine mapM_congr_mem _ fun st hst => ?_
      cases st with
      | field i => rfl
      | component i => rfl
      | index k =>
        have hk : evalF (n + 1) c fuel real k = evalF (n + 1) c fuel ph k :=
          evalF_clean c [cf] S hS _ fuel
            (hix k (by simpa using hst)) hloc.agE
        simp only [hk]
    simp only [upStep, hveq, hpeq]
    cases hpv : pathV (n + 1) c fuel ph (PathStep.field i :: rest) with
    | error e => exact rfl
    | ok pv =>
      cases hvv : evalF (n + 1) c fuel ph v with
      | error e => exact rfl
      | ok new =>
        have hshape : ∃ pv', pv = PathV.field i :: pv' := by
          simp only [pathV, List.mapM_cons, bind, Except.bind, pure, Except.pure] at hpv
          split at hpv
          · cases hpv
          · cases hpv; exact ⟨_, rfl⟩
        obtain ⟨pv', rfl⟩ := hshape
        exact updatePath_off pv' new hi hlt he

/-- The updates of a yielded state keep it related, with the handle they give. -/
theorem upLoop_rel {cf : Nat} (hS : FnsOK c.prog [cf] S) (hloc : Loc [cf] env sh real ph) (n fuel : Nat) :
    ∀ (ups : List (List PathStep × Expr)) {b b' : Var × Bool} {cr cp : Val},
      Fold (fun u (b b' : Var × Bool) => UpStep cf [cf] S sh u b.1 b'.1) ups b b' →
      RelV [cf] env (.st b.1) cr cp →
      RelM (RelV [cf] env (.st b'.1)) (upLoop (n + 1) c fuel real ups cr)
        (upLoop (n + 1) c fuel ph ups cp)
  | [], b, b', cr, cp, hf, hcur => by
    cases hf
    exact hcur
  | u :: us, b, b', cr, cp, hf, hcur => by
    obtain ⟨b1, h1, h2⟩ := hf
    simp only [upLoop]
    exact RelM.bind (upStep_rel hS h1 hloc n fuel hcur) fun a b hab =>
      upLoop_rel hS hloc n fuel us h2 hab

/-- **A yielded value**: the IR's value is the placeholder's with the handle the form carries
in the carrier field. -/
theorem yield_rel {cf : Nat} (hS : FnsOK c.prog [cf] S) {e : Expr} {h : Var} (hy : YForm cf [cf] S sh e h)
    (hloc : Loc [cf] env sh real ph) (n fuel : Nat) :
    RelM (RelV [cf] env (.st h)) (evalF (n + 3) c fuel real e) (evalF (n + 3) c fuel ph e) := by
  cases hy with
  | @loc s _ hk hs =>
    obtain ⟨ty, rfl⟩ := exprKind_eq hk
    have := local_rel (c := c) hloc (n + 2) fuel s ty
    rwa [hs] at this
  | @upd s ty ups h0 b hk hs hf =>
    obtain ⟨ty', rfl⟩ := exprKind_eq hk
    rw [evalF_update, evalF_update]
    have hl := local_rel (c := c) hloc (n + 1) fuel s ty
    rw [hs] at hl
    exact RelM.bind hl fun a b hab => upLoop_rel hS hloc (n + 1) fuel ups hf hab
  | @struct t fs cx hl _ hk hc hcl hh hclean =>
    obtain ⟨ty', rfl⟩ := exprKind_eq hk
    obtain ⟨tyc, rfl⟩ := exprKind_eq hcl
    simp only [evalF, evalsF]
    have hlt : cf < fs.length := by
      rcases Nat.lt_or_ge cf fs.length with h1 | h1
      · exact h1
      · rw [List.getElem?_eq_none h1] at hc; cases hc
    have hm := mapM_relIdx (R := fun i v w => if i = cf then env h = .hnd v else v = w)
      (f := evalF (n + 1) c fuel real) (g := evalF (n + 1) c fuel ph) fs 0 (fun i e hie => by
        rw [Nat.zero_add]
        by_cases hi : i = cf
        · subst hi
          rw [hc] at hie
          cases hie
          simp only [ite_true]
          have := local_rel (c := c) hloc n fuel hl tyc
          rwa [hh] at this
        · have heq : evalF (n + 1) c fuel real e = evalF (n + 1) c fuel ph e :=
            evalF_clean c [cf] S hS _ fuel
              (hclean e i (List.mem_zipIdx_iff_getElem?.2 hie) hi) hloc.agE
          rw [heq]
          cases evalF (n + 1) c fuel ph e with
          | ok a => simp [RelM, hi]
          | error _ => exact rfl)
    refine RelM.bind hm fun vs ws hvw => ?_
    obtain ⟨hlv, hlw, hpt⟩ := hvw
    have hcv : cf < vs.length := hlv ▸ hlt
    have hcw : cf < ws.length := hlw ▸ hlt
    have h0 := hpt cf vs[cf] ws[cf] (List.getElem?_eq_getElem hcv) (List.getElem?_eq_getElem hcw)
    simp only [Nat.zero_add, ite_true] at h0
    refine ⟨vs[cf], t, ws, h0, rfl, hcw, ?_⟩
    show Val.struct t vs = Val.struct t (ws.set cf vs[cf])
    congr 1
    refine List.ext_getElem? fun i => ?_
    by_cases hi : i = cf
    · subst hi
      simp [List.getElem?_eq_getElem hcv, hcw]
    · rw [List.getElem?_set_ne (Ne.symm hi)]
      by_cases hil : i < fs.length
      · have hiv : i < vs.length := hlv ▸ hil
        have hiw : i < ws.length := hlw ▸ hil
        have := hpt i vs[i] ws[i] (List.getElem?_eq_getElem hiv) (List.getElem?_eq_getElem hiw)
        simp only [Nat.zero_add, hi, ite_false] at this
        rw [List.getElem?_eq_getElem hiv, List.getElem?_eq_getElem hiw, this]
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

/-- Putting a key into a map whose values are all `t` is putting it into any map with the same
keys, then setting every value to `t`. -/
theorem put_fill (k t w : Val) : ∀ es : List (Val × Val),
    Val.put k t (es.map fun kv => (kv.1, t)) = (Val.put k w es).map fun kv => (kv.1, t)
  | [] => rfl
  | (k', v') :: rest => by
    simp only [List.map, Val.put]
    cases Val.cmp k k' <;> simp [put_fill k t w rest]

/-- The loop of a map comprehension whose body gives `t` in one environment and some value in
the other (or one error in both) builds the other's map with every value set to `t`. -/
theorem forIn_fill (xs : List Val) (fr fp : Val → M Val) (t : Val)
    (hf : ∀ x, (fr x = .ok t ∧ ∃ w, fp x = .ok w) ∨ ∃ e, fr x = .error e ∧ fp x = .error e) :
    ∀ ip : List (Val × Val),
    (forIn xs (ip.map fun kv => (kv.1, t)) fun x s => do
        let v ← fr x; pure (ForInStep.yield (Val.put x v s))) =
      (fun es : List (Val × Val) => es.map fun kv => (kv.1, t)) <$>
        (forIn xs ip fun x s => do let v ← fp x; pure (ForInStep.yield (Val.put x v s))) := by
  induction xs with
  | nil => intro ip; rfl
  | cons x xs ih =>
    intro ip
    simp only [List.forIn_cons]
    rcases hf x with ⟨hr, w, hp⟩ | ⟨e, hr, hp⟩
    · rw [hr, hp]
      simp only [bind, Except.bind, pure, Except.pure]
      rw [put_fill x t w ip]
      exact ih _
    · rw [hr, hp]; rfl

/-- The results of a map comprehension's loop, one the other's with every value `t`. -/
theorem fill_out (xs : List Val) (t : Val)
    (FR FP : Val → List (Val × Val) → M (ForInStep (List (Val × Val))))
    (hfl : forIn xs [] FR = (fun es : List (Val × Val) => es.map fun kv => (kv.1, t)) <$> forIn xs [] FP) :
    (∃ er, (forIn xs [] FR >>= fun s => pure (Val.map s)) = .error er ∧
        (forIn xs [] FP >>= fun s => pure (Val.map s)) = .error er) ∨
      ∃ es, (forIn xs [] FP >>= fun s => pure (Val.map s)) = .ok (.map es) ∧
        (forIn xs [] FR >>= fun s => pure (Val.map s)) = .ok (fillMap es t) := by
  rw [hfl]
  cases forIn xs [] FP with
  | error er => exact Or.inl ⟨er, rfl, rfl⟩
  | ok es => exact Or.inr ⟨es, rfl, rfl⟩

/-- **A map comprehension over a handle**: `{x -> h for x: D}` gives, in the IR, the
placeholder's map with every value set to the handle's state `t`, or one error in both. -/
theorem mapOf_fill {cf : Nat} (hS : FnsOK c.prog [cf] S) (hloc : Loc [cf] env sh real ph) {cx body : Expr}
    {ml hl : LocalId} {d : Domain} {h : Composed.Source.Var} {t : Val} (hc : exprKind cx = .mapOf ml d body)
    (hb : exprKind body = .local_ hl) (hne : ml ≠ hl) (hsh : sh.get hl = .hnd h)
    (hd : CleanD [cf] S sh.view d) (hh : env h = .hnd t) (n fuel : Nat) :
    (∃ er, evalF (n + 2) c fuel real cx = .error er ∧ evalF (n + 2) c fuel ph cx = .error er) ∨
      ∃ es, evalF (n + 2) c fuel ph cx = .ok (.map es) ∧
        evalF (n + 2) c fuel real cx = .ok (fillMap es t) := by
  obtain ⟨ty, rfl⟩ := exprKind_eq hc
  obtain ⟨tb, rfl⟩ := exprKind_eq hb
  have hdom : domainF (n + 1) c fuel real d = domainF (n + 1) c fuel ph d :=
    domainF_clean c [cf] S hS _ fuel hd hloc.agE
  have hput : ∀ (env' : SpockIR.Env) x, (env'.put ml x)[hl]? = env'[hl]? := by
    intro env' x
    simp [Env.put, hne]
  have hf : ∀ x, (evalF (n + 1) c fuel (real.put ml x) (.mk (.local_ hl) tb) = .ok t ∧
      ∃ w, evalF (n + 1) c fuel (ph.put ml x) (.mk (.local_ hl) tb) = .ok w) ∨
      ∃ e, evalF (n + 1) c fuel (real.put ml x) (.mk (.local_ hl) tb) = .error e ∧
        evalF (n + 1) c fuel (ph.put ml x) (.mk (.local_ hl) tb) = .error e := by
    intro x
    simp only [evalF, hput]
    rcases hloc.get hl with ⟨h1, h2⟩ | ⟨v, w, h1, h2, hr⟩
    · rw [h1, h2]; exact Or.inr ⟨_, rfl, rfl⟩
    · rw [hsh] at hr
      have : t = v := by
        have hr' : env h = .hnd v := hr
        rw [hh] at hr'; cases hr'; rfl
      subst this
      rw [h1, h2]; exact Or.inl ⟨rfl, w, rfl⟩
  have hu : ∀ env' : SpockIR.Env, evalF (n + 2) c fuel env' (.mk (.mapOf ml d (.mk (.local_ hl) tb)) ty) =
      (do
        let xs ← domainF (n + 1) c fuel env' d
        let s ← forIn xs [] fun x s => do
          let v ← evalF (n + 1) c fuel (env'.put ml x) (.mk (.local_ hl) tb)
          pure (ForInStep.yield (Val.put x v s))
        pure (Val.map s)) := fun _ => by simp only [evalF]
  rw [hu, hu, hdom]
  cases hD : domainF (n + 1) c fuel ph d with
  | error er => exact Or.inl ⟨er, rfl, rfl⟩
  | ok xs =>
    have hfl := forIn_fill xs _ _ t hf []
    simp only [List.map_nil] at hfl
    exact fill_out xs t _ _ hfl

/-- **A yield that fills the carrier field**: a struct whose carrier field is a map
comprehension over a handle gives, in the IR, the placeholder's struct with that field's map
filled with the handle's state. -/
theorem struct_fill {cf : Nat} (hS : FnsOK c.prog [cf] S) (hloc : Loc [cf] env sh real ph) {e cx : Expr}
    {T : TypeId} {fs : List Expr} {t : Val} (he : exprKind e = .struct T fs)
    (hc : fs[cf]? = some cx) (n fuel : Nat)
    (hcx : (∃ er, evalF (n + 1) c fuel real cx = .error er ∧
        evalF (n + 1) c fuel ph cx = .error er) ∨
      ∃ es, evalF (n + 1) c fuel ph cx = .ok (.map es) ∧
        evalF (n + 1) c fuel real cx = .ok (fillMap es t))
    (hclean : ∀ f i, (f, i) ∈ fs.zipIdx → i ≠ cf → Clean [cf] S sh.view f) :
    RelM (fun v w => ∃ ws es, w = .struct T ws ∧ cf < ws.length ∧ ws[cf]? = some (.map es) ∧
        evalF (n + 1) c fuel ph cx = .ok (.map es) ∧ v = .struct T (ws.set cf (fillMap es t)))
      (evalF (n + 3) c fuel real e) (evalF (n + 3) c fuel ph e) := by
  obtain ⟨ty', rfl⟩ := exprKind_eq he
  simp only [evalF, evalsF]
  have hlt : cf < fs.length := by
    rcases Nat.lt_or_ge cf fs.length with h1 | h1
    · exact h1
    · rw [List.getElem?_eq_none h1] at hc; cases hc
  have hm := mapM_relIdx (R := fun i v w => if i = cf then
      (evalF (n + 1) c fuel ph cx = .ok w ∧ ∃ es, w = .map es ∧ v = fillMap es t) else v = w)
    (f := evalF (n + 1) c fuel real) (g := evalF (n + 1) c fuel ph) fs 0 (fun i e hie => by
      rw [Nat.zero_add]
      by_cases hi : i = cf
      · subst hi
        rw [hc] at hie
        cases hie
        simp only [ite_true]
        rcases hcx with ⟨er, h1, h2⟩ | ⟨es, h1, h2⟩
        · rw [h1, h2]; exact rfl
        · rw [h2, h1]; exact ⟨rfl, es, rfl, rfl⟩
      · have heq : evalF (n + 1) c fuel real e = evalF (n + 1) c fuel ph e :=
          evalF_clean c [cf] S hS _ fuel
            (hclean e i (List.mem_zipIdx_iff_getElem?.2 hie) hi) hloc.agE
        rw [heq]
        cases evalF (n + 1) c fuel ph e with
        | ok a => simp [RelM, hi]
        | error _ => exact rfl)
  refine RelM.bind hm fun vs ws hvw => ?_
  obtain ⟨hlv, hlw, hpt⟩ := hvw
  have hcv : cf < vs.length := hlv ▸ hlt
  have hcw : cf < ws.length := hlw ▸ hlt
  have h0 := hpt cf vs[cf] ws[cf] (List.getElem?_eq_getElem hcv) (List.getElem?_eq_getElem hcw)
  simp only [Nat.zero_add, ite_true] at h0
  obtain ⟨hpc, es, hes, hv⟩ := h0
  refine ⟨ws, es, rfl, hcw, by rw [List.getElem?_eq_getElem hcw, hes], hes ▸ hpc, ?_⟩
  show Val.struct T vs = Val.struct T (ws.set cf (fillMap es t))
  congr 1
  refine List.ext_getElem? fun i => ?_
  by_cases hi : i = cf
  · subst hi
    simp [List.getElem?_eq_getElem hcv, hcw, hv]
  · rw [List.getElem?_set_ne (Ne.symm hi)]
    by_cases hil : i < fs.length
    · have hiv : i < vs.length := hlv ▸ hil
      have hiw : i < ws.length := hlw ▸ hil
      have := hpt i vs[i] ws[i] (List.getElem?_eq_getElem hiv) (List.getElem?_eq_getElem hiw)
      simp only [Nat.zero_add, hi, ite_false] at this
      rw [List.getElem?_eq_getElem hiv, List.getElem?_eq_getElem hiw, this]
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

/-- The updates of an update expression with one more update at the end. -/
theorem upLoop_append (n fuel : Nat) (env' : SpockIR.Env) (u : List PathStep × Expr) :
    ∀ (us : List (List PathStep × Expr)) (cur : Val),
      upLoop n c fuel env' (us ++ [u]) cur = upLoop n c fuel env' us cur >>= upStep n c fuel env' u
  | [], cur => by
    simp only [List.nil_append, upLoop]
    show _ = upStep n c fuel env' u cur
    cases upStep n c fuel env' u cur <;> rfl
  | u' :: us, cur => by
    simp only [List.cons_append, upLoop]
    cases upStep n c fuel env' u' cur with
    | error e => rfl
    | ok v => exact upLoop_append n fuel env' u us v

/-- **The last update of a keyed yield**: `cf[k]: h` on a state that carries `h₀` puts the
instance `h`, which an operation at `k` returned from `h₀`, at the key, and carries the map
that results. -/
theorem upStepK_ok {cf c' : Nat} {ke v : Expr} {kl hl : LocalId} {h1 h0 av : Composed.Source.Var}
    (hk : exprKind ke = .local_ kl) (hv : exprKind v = .local_ hl)
    (hsl : sh.get hl = .inst h1 h0 c' (some av)) (hsk : sh.get kl = .key av)
    (hloc : Loc [cf] env sh real ph) (n fuel : Nat) {cr cp s' : Val}
    (hcur : RelV [cf] env (.st h0) cr cp)
    (h : upStep (n + 1) c fuel real ([.field cf, .index ke], v) cr = .ok s') :
    RelV [cf] env (.st h1) s' cp := by
  obtain ⟨tk, rfl⟩ := exprKind_eq hk
  obtain ⟨tv, rfl⟩ := exprKind_eq hv
  obtain ⟨t, T, fs, he, rfl, hlt, rfl⟩ := RelV.st_one.1 hcur
  rcases hloc.get kl with ⟨h1', _⟩ | ⟨kv, kw, h1', _, hrk⟩
  · simp [upStep, pathV, evalF, h1', bind, Except.bind, unsup, throw, throwThe,
      MonadExceptOf.throw, pure, Except.pure] at h
  rcases hloc.get hl with ⟨h2', _⟩ | ⟨vv, vw, h2', _, hrv⟩
  · simp [upStep, pathV, evalF, h1', h2', bind, Except.bind, unsup, throw, throwThe,
      MonadExceptOf.throw, pure, Except.pure] at h
  rw [hsk] at hrk
  rw [hsl] at hrv
  obtain ⟨-, rest, hav⟩ := hrk
  obtain ⟨m, k, rest', m', hm, hav', hu, hh1⟩ := hrv
  simp only [part_one, hndAt_one] at hu hh1
  rw [hav] at hav'
  cases hav'
  rw [he] at hm
  cases hm
  have hcf : (fs.set cf t)[cf]? = some t := by simp [hlt]
  simp only [upStep, pathV, evalF, h1', h2', List.mapM_cons, List.mapM_nil, bind, Except.bind,
    pure, Except.pure, updatePath, setAt, hcf] at h
  rw [hu] at h
  cases h
  exact ⟨m', T, fs, hh1, rfl, hlt, by simp⟩

/-- A keyed yield's update expression is its updates before the last, then the last. -/
theorem evalF_updK (n fuel : Nat) (env' : SpockIR.Env) (b : Expr)
    (ups : List (List PathStep × Expr)) (u : List PathStep × Expr) (ty : TyId) :
    evalF (n + 2) c fuel env' (.mk (.update b (ups ++ [u])) ty) =
      evalF (n + 2) c fuel env' (.mk (.update b ups) ty) >>= upStep (n + 1) c fuel env' u := by
  rw [evalF_update, evalF_update]
  cases evalF (n + 1) c fuel env' b with
  | error e => rfl
  | ok v => exact upLoop_append (n + 1) fuel env' u ups v

/-! ### Patterns -/

section pat

variable {Q : SpockIR.Env → SpockIR.Env → Prop} {B : LocalId → Prop}

/-- Two optional environments are both absent, or both present and related. -/
def QO (Q : SpockIR.Env → SpockIR.Env → Prop) : Option SpockIR.Env → Option SpockIR.Env → Prop
  | some a, some b => Q a b
  | none, none => True
  | _, _ => False

mutual
/-- A pattern matches in both of two related environments or in neither, and keeps a relation
that binding one of its locals to one value keeps. -/
theorem matchPat_q (hQ : ∀ l v real ph, B l → Q real ph → Q (Env.put real l v) (Env.put ph l v)) :
    ∀ (p : Pattern) (v : Val) {real ph : SpockIR.Env},
    (∀ l ∈ patBinds p, B l) → Q real ph → QO Q (matchPat p v real) (matchPat p v ph)
  | .wild, _, _, _, _, hag => by simp only [matchPat]; exact hag
  | .bind l, v, _, _, hf, hag => by
    simp only [matchPat]; exact hQ l v _ _ (hf l (by simp [patBinds])) hag
  | .bool b, v, _, _, _, hag => by
    cases v <;> simp only [matchPat] <;> first | trivial | (split <;> first | exact hag | trivial)
  | .int b, v, _, _, _, hag => by
    cases v <;> simp only [matchPat] <;> first | trivial | (split <;> first | exact hag | trivial)
  | .atom _ b, v, _, _, _, hag => by
    cases v <;> simp only [matchPat] <;> first | trivial | (split <;> first | exact hag | trivial)
  | .ctor _ i ps, v, _, _, hf, hag => by
    cases v <;> simp only [matchPat] <;> first
      | trivial
      | (split <;> first | exact matchAll_q hQ ps _ (by simpa [patBinds] using hf) hag | trivial)
  | .tuple ps, v, _, _, hf, hag => by
    cases v <;> simp only [matchPat] <;> first
      | trivial
      | (split <;> first | exact matchAll_q hQ ps _ (by simpa [patBinds] using hf) hag | trivial)
  | .or ps, v, _, _, hf, hag => by
    simpa only [matchPat] using matchAny_q hQ ps v (by simpa [patBinds] using hf) hag
  | .bitvec _, v, _, _, _, hag => by
    cases v <;> simp only [matchPat] <;> first | trivial | (split <;> first | exact hag | trivial)

/-- `matchPat_q` for a list of patterns against a list of values. -/
theorem matchAll_q (hQ : ∀ l v real ph, B l → Q real ph → Q (Env.put real l v) (Env.put ph l v)) :
    ∀ (ps : List Pattern) (vs : List Val) {real ph : SpockIR.Env},
    (∀ l ∈ patBinds.patsBinds ps, B l) → Q real ph → QO Q (matchAll ps vs real) (matchAll ps vs ph)
  | [], [], _, _, _, hag => by simp only [matchAll]; exact hag
  | [], _ :: _, _, _, _, _ => by simp only [matchAll]; trivial
  | _ :: _, [], _, _, _, _ => by simp only [matchAll]; trivial
  | p :: ps, v :: vs, real, ph, hf, hag => by
    have h1 := matchPat_q hQ p v (real := real) (ph := ph)
      (fun l hl => hf l (by simp [patBinds.patsBinds, hl])) hag
    simp only [matchAll]
    cases hr : matchPat p v real <;> cases hp : matchPat p v ph <;> rw [hr, hp] at h1 <;>
      first
      | trivial
      | exact h1.elim
      | exact matchAll_q hQ ps vs (fun l hl => hf l (by simp [patBinds.patsBinds, hl])) h1

/-- `matchPat_q` for the alternatives of an or-pattern. -/
theorem matchAny_q (hQ : ∀ l v real ph, B l → Q real ph → Q (Env.put real l v) (Env.put ph l v)) :
    ∀ (ps : List Pattern) (v : Val) {real ph : SpockIR.Env},
    (∀ l ∈ patBinds.patsBinds ps, B l) → Q real ph → QO Q (matchAny ps v real) (matchAny ps v ph)
  | [], _, _, _, _, _ => by simp only [matchAny]; trivial
  | p :: ps, v, real, ph, hf, hag => by
    have h1 := matchPat_q hQ p v (real := real) (ph := ph)
      (fun l hl => hf l (by simp [patBinds.patsBinds, hl])) hag
    simp only [matchAny]
    cases hr : matchPat p v real <;> cases hp : matchPat p v ph <;> rw [hr, hp] at h1 <;>
      first
      | exact h1.elim
      | exact h1
      | exact matchAny_q hQ ps v (fun l hl => hf l (by simp [patBinds.patsBinds, hl])) hag
end

/-- The first arm that matches is the same arm in both environments: the IR finds it with its
bindings (`findArm`), the term computes its index and bindings (`armIdx`). -/
theorem arms_rel (hQ : ∀ l v real ph, B l → Q real ph → Q (Env.put real l v) (Env.put ph l v))
    (v : Val) : ∀ (arms : List (Pattern × Step)) (j : Nat) {real ph : SpockIR.Env},
    (∀ p b, (p, b) ∈ arms → ∀ l ∈ patBinds p, B l) → Q real ph →
    (findArm v real arms = none ∧
        armIdx v ph j (arms.map (·.1)) = .error (.undefined "no arm of the match matches")) ∨
      ∃ i p b real' ph', arms[i]? = some (p, b) ∧ findArm v real arms = some (real', b) ∧
        armIdx v ph j (arms.map (·.1)) = .ok (.tuple [.int ((j + i : Nat) : Int), encEnv ph']) ∧
        Q real' ph'
  | [], _, _, _, _, _ => Or.inl ⟨rfl, rfl⟩
  | (p, b) :: arms, j, real, ph, hf, hag => by
    have h1 := matchPat_q hQ p v (real := real) (ph := ph) (hf p b (by simp)) hag
    simp only [findArm, List.map_cons, armIdx]
    cases hr : matchPat p v real <;> cases hp : matchPat p v ph <;> rw [hr, hp] at h1
    · rcases arms_rel hQ v arms (j + 1) (fun p' b' hm => hf p' b' (List.mem_cons_of_mem _ hm)) hag
        with h | ⟨i, p', b', r', p'', h2, h3, h4, h5⟩
      · exact Or.inl h
      · refine Or.inr ⟨i + 1, p', b', r', p'', by simpa using h2, h3, ?_, h5⟩
        rw [h4, show j + 1 + i = j + (i + 1) by omega]
    · exact h1.elim
    · exact h1.elim
    · exact Or.inr ⟨0, p, b, _, _, rfl, rfl, rfl, h1⟩

end pat

/-! ## Runs of the pieces of a term -/

section runs

variable {hdl : Handler OpE Val Err} {ob : Val → Val}

/-- The good runs of a lifted result. -/
theorem run_liftM_ok {m : M Val} {v : Val} :
    (liftM m).Run () (.ok v ()) ↔ m = .ok v := by
  cases m with
  | ok a =>
    simp only [liftM, Act.run_pure]
    exact ⟨fun h => by cases h; rfl, fun h => by cases h; rfl⟩
  | error e =>
    simp only [liftM, Act.run_fail]
    exact ⟨(fun h => nomatch h), (fun h => nomatch h)⟩

/-- The failing runs of a lifted result. -/
theorem run_liftM_err {m : M Val} {e : Err} :
    (liftM m).Run () (.err e ()) ↔ m = .error e := by
  cases m with
  | ok a =>
    simp only [liftM, Act.run_pure]
    exact ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
  | error e' =>
    simp only [liftM, Act.run_fail]
    exact ⟨fun h => by cases h; rfl, fun h => by cases h; rfl⟩

/-- A step of a term: it runs well and the term goes on, or it fails. -/
theorem seval_act_iff {x : Var} {a : List Val → A} {ys : List Var}
    {k : Source.Tm OpE Unit Err Val} {env : CEnv} {tr : List (Event OpE)}
    {o : Out Unit Err (Val × Val)} :
    SEval hdl ob (.act x a ys k) env () tr o ↔
      (∃ d, (a (Source.obsArgs ob env ys)).Run () (.ok d ()) ∧
        SEval hdl ob k (upd env x (.data d)) () tr o) ∨
      (∃ e, (a (Source.obsArgs ob env ys)).Run () (.err e ()) ∧ tr = [] ∧ o = .err e ()) := by
  constructor
  · intro h
    cases h with
    | actOk ha hk => exact Or.inl ⟨_, ha, hk⟩
    | actErr ha => exact Or.inr ⟨_, ha, rfl, rfl⟩
  · rintro (⟨d, ha, hk⟩ | ⟨e, ha, rfl, rfl⟩)
    · exact .actOk ha hk
    · exact .actErr ha

/-- A return: the variable holds a handle. -/
theorem seval_ret_inv {x h : Var} {env : CEnv} {tr : List (Event OpE)}
    {o : Out Unit Err (Val × Val)} (hs : SEval hdl ob (.ret x h) env () tr o) :
    ∃ t, env h = .hnd t ∧ o = .ok ((env x).obs ob, t) () := by
  cases hs with
  | ret hh => exact ⟨_, hh, rfl⟩

/-- A branch runs the side its test picks. -/
theorem seval_ite_inv {p : Val → Bool} {x : Var} {e₁ e₂ : Source.Tm OpE Unit Err Val}
    {env : CEnv} {tr : List (Event OpE)} {o : Out Unit Err (Val × Val)}
    (hs : SEval hdl ob (.ite p x e₁ e₂) env () tr o) :
    (p ((env x).obs ob) = true ∧ SEval hdl ob e₁ env () tr o) ∨
      (p ((env x).obs ob) = false ∧ SEval hdl ob e₂ env () tr o) := by
  cases hs with
  | iteT hp he => exact Or.inl ⟨hp, he⟩
  | iteF hp he => exact Or.inr ⟨hp, he⟩

/-- A block: it ends well and the term goes on, or it fails. -/
theorem seval_bnd_inv {h' x : Var} {e₁ e₂ : Source.Tm OpE Unit Err Val} {env : CEnv}
    {tr : List (Event OpE)} {o : Out Unit Err (Val × Val)}
    (hs : SEval hdl ob (.bnd h' x e₁ e₂) env () tr o) :
    (∃ d t' tr₁ tr₂, SEval hdl ob e₁ env () tr₁ (.ok (d, t') ()) ∧
        SEval hdl ob e₂ (upd (upd env h' (.hnd t')) x (.data d)) () tr₂ o) ∨
      ∃ e, SEval hdl ob e₁ env () tr (.err e ()) ∧ o = .err e () := by
  cases hs with
  | bndOk h₁ h₂ => exact Or.inl ⟨_, _, _, _, h₁, h₂⟩
  | bndErr h₁ => exact Or.inr ⟨_, h₁, rfl⟩

/-- An operation: the variable holds a handle, on which the handler runs well and the term goes
on, or fails. -/
theorem seval_op_inv {β : Type} {h' x : Var} {cmd : List Val → OpE β} {enc : β → Val} {h : Var}
    {ys : List Var} {k : Source.Tm OpE Unit Err Val} {env : CEnv} {tr : List (Event OpE)}
    {o : Out Unit Err (Val × Val)} (hs : SEval hdl ob (.op h' x cmd enc h ys k) env () tr o) :
    ∃ t, env h = .hnd t ∧
      ((∃ r t' tr', (hdl β (cmd (Source.obsArgs ob env ys))).Run t (.ok r t') ∧
          SEval hdl ob k (upd (upd env h' (.hnd t')) x (.data (enc r))) () tr' o) ∨
        ∃ e t', (hdl β (cmd (Source.obsArgs ob env ys))).Run t (.err e t') ∧ o = .err e ()) := by
  cases hs with
  | opOk hh hc hk => exact ⟨_, hh, Or.inl ⟨_, _, _, hc, hk⟩⟩
  | opErr hh hc => exact ⟨_, hh, Or.inr ⟨_, _, hc, rfl⟩⟩

/-- What a fill yield's struct says of its carrier field: the comprehension's body is a
handle-shaped local, and the other fields are clean. -/
theorem fill_form {cf : Nat} {T : TypeId} {fs : List Expr} {cx body : Expr} {hl : LocalId} {h : Var}
    {ty : TyId} (hc : fs[cf]? = some cx) (hb : exprKind body = .local_ hl)
    (hy : YForm cf [cf] S sh (.mk (.struct T (fs.set cf body)) ty) h) :
    sh.get hl = .hnd h ∧ ∀ f i, (f, i) ∈ fs.zipIdx → i ≠ cf → Clean [cf] S sh.view f := by
  have hlt : cf < fs.length := by
    rcases Nat.lt_or_ge cf fs.length with h1 | h1
    · exact h1
    · rw [List.getElem?_eq_none h1] at hc; cases hc
  cases hy with
  | loc hk _ => cases hk
  | upd hk _ _ => cases hk
  | struct hk hc' hcl hh hclean =>
    cases hk
    rw [List.getElem?_set_self hlt] at hc'
    cases hc'
    rw [hb] at hcl
    cases hcl
    refine ⟨hh, fun f i hf hi => hclean f i ?_ hi⟩
    rw [List.mem_zipIdx_iff_getElem?] at hf ⊢
    rw [List.getElem?_set_ne (Ne.symm hi)]
    exact hf

/-- The fill operation sets the handle to the map with every value its state. -/
theorem fill_run (K : Den) (es : List (Val × Val)) (t : Val) :
    ((hd K) Val (OpE.fill [] (arg0 [Val.map es]))).Run t (.ok P (fillMap es t)) := by
  show (Act.bind Act.get fun t => Act.bind (Act.set (fillMap es t)) fun _ => Act.pure P).Run t _
  rw [Act.run_get_bind]
  simp only [Act.run_bind, Act.run_set]
  exact Or.inl ⟨(), _, rfl, Act.run_pure.2 rfl⟩

/-- The fill operation has only that run. -/
theorem fill_run_inv (K : Den) (es : List (Val × Val)) (t : Val) {o : Out Val Err Val}
    (h : ((hd K) Val (OpE.fill [] (arg0 [Val.map es]))).Run t o) : o = .ok P (fillMap es t) := by
  change (Act.bind Act.get fun t => Act.bind (Act.set (fillMap es t)) fun _ => Act.pure P).Run t o
    at h
  rw [Act.run_get_bind] at h
  simp only [Act.run_bind, Act.run_set] at h
  rcases h with ⟨a, s', he, hp⟩ | ⟨e, s', he, -⟩
  · cases he
    exact Act.run_pure.1 hp
  · cases he

/-- What a step reads of one data variable. -/
theorem obs1 {env : CEnv} {x : Var} {d : Val} (h : env x = .data d) :
    Source.obsArgs ob env [x] = [d] := by
  simp [Source.obsArgs, h, Source.Val.obs]

/-- What a step reads of two data variables. -/
theorem obs2 {env : CEnv} {x y : Var} {d d' : Val} (h : env x = .data d) (h' : env y = .data d') :
    Source.obsArgs ob env [x, y] = [d, d'] := by
  simp [Source.obsArgs, h, h', Source.Val.obs]

end runs

/-- The top-level meaning of an expression, at a budget written as a successor. -/
theorem sem_eval (c : Ctx) (fuel : Nat) (env' : SpockIR.Env) (e : Expr) :
    (sem c fuel).eval env' e = evalF (budget - 4 + 3) c fuel env' e := rfl

/-- The top-level meaning of a list of expressions, at a budget written as a successor. -/
theorem sem_evals (c : Ctx) (fuel : Nat) (env' : SpockIR.Env) (es : List Expr) :
    (sem c fuel).evals env' es = evalsF (budget - 4 + 3) c fuel env' es := rfl

/-- The top-level meaning of a domain. -/
theorem sem_domain (c : Ctx) (fuel : Nat) (env' : SpockIR.Env) (d : Domain) :
    (sem c fuel).domain env' d = domainF (budget - 1) c fuel env' d := rfl

section desc

variable (K : Den) (ph : SpockIR.Env)

/-- The step that evaluates an expression in the frame. -/
theorem run_val (e : Expr) : ADesc.run K (.val e) [encEnv ph] = liftM (K.sem.eval ph e) := by
  simp [ADesc.run, arg0]

/-- The step that binds a local to an expression, in the frame. -/
theorem run_letE (l : LocalId) (e : Expr) :
    ADesc.run K (.letE l e) [encEnv ph] =
      liftM (K.sem.eval ph e >>= fun y => pure (encEnv (ph.put l y))) := by
  simp [ADesc.run, arg0]

/-- The step that evaluates the arguments of an operation or a call. -/
theorem run_args (es : List Expr) :
    ADesc.run K (.args es) [encEnv ph] =
      liftM (K.sem.evals ph es >>= fun vs => pure (.seq vs)) := by
  simp [ADesc.run, arg0]

/-- The step that reads the key of an earlier operation's arguments, then evaluates the
arguments of an operation on the instance it returned. -/
theorem run_argsK (es : List Expr) (kv : Val) (krest : List Val) :
    ADesc.run K (.argsK es) [encEnv ph, .seq (kv :: krest)] =
      liftM (K.sem.evals ph es >>= fun vs => pure (.seq (kv :: vs))) := by
  simp [ADesc.run, arg0, arg1, opArgs]

/-- The step that builds the frame of a callee from its arguments. -/
theorem run_frame (a : ActionId) (vals : List Val) :
    ADesc.run K (.frame a) [.seq vals] = liftM (frameOf K.c a vals) := by
  simp [ADesc.run, arg0]

/-- The step that binds a local to a datum, wrapped, in the frame. -/
theorem run_put (l : LocalId) (w : Wrap) (v : Val) :
    ADesc.run K (.put l w) [encEnv ph, v] = Act.pure (encEnv (ph.put l (w.apply v))) := by
  simp [ADesc.run, arg0, arg1]

/-- The step that evaluates a condition to a boolean. -/
theorem run_cond (e : Expr) :
    ADesc.run K (.cond e) [encEnv ph] =
      liftM (K.sem.eval ph e >>= fun v => v.asBool >>= fun b => pure (.bool b)) := by
  simp [ADesc.run, arg0]

/-- The step that picks the arm of a match and binds its pattern in the frame. -/
theorem run_arms (e : Expr) (pats : List Pattern) :
    ADesc.run K (.arms e pats) [encEnv ph] =
      liftM (K.sem.eval ph e >>= fun v => armIdx v ph 0 pats) := by
  simp [ADesc.run, arg0]

end desc

/-- The step that evaluates a condition, with the binds associated to the left. -/
theorem run_cond' (K : Den) (ph : SpockIR.Env) (e : Expr) :
    ADesc.run K (.cond e) [encEnv ph] =
      liftM ((K.sem.eval ph e >>= Val.asBool) >>= fun b => pure (.bool b)) := by
  rw [run_cond, bind_assoc]

/-- A choice over a domain: one element, bound in the frame. -/
theorem run_oneOf_ok (K : Den) (ph : SpockIR.Env) (l : LocalId) (d : Domain) {xs : List Val}
    (h : K.sem.domain ph d = .ok xs) {o : Out Unit Err Val} :
    (ADesc.run K (.oneOf l d) [encEnv ph]).Run () o ↔
      ∃ x ∈ xs, o = .ok (encEnv (ph.put l x)) () := by
  simp only [ADesc.run, arg0, List.headD_cons, decEnv_encEnv, h, Act.run_pick]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, List.mem_map.2 ⟨x, hx, rfl⟩, rfl⟩

/-- A choice over a domain that fails. -/
theorem run_oneOf_err (K : Den) (ph : SpockIR.Env) (l : LocalId) (d : Domain) {e : Err}
    (h : K.sem.domain ph d = .error e) {o : Out Unit Err Val} :
    (ADesc.run K (.oneOf l d) [encEnv ph]).Run () o ↔ o = .err e () := by
  simp only [ADesc.run, arg0, List.headD_cons, decEnv_encEnv, h, Act.run_fail]

/-- A choice of a branch: an index below the number of branches. -/
theorem run_choice (K : Den) (n : Nat) (ds : List Val) {o : Out Unit Err Val} :
    (ADesc.run K (.choice n) ds).Run () o ↔ ∃ i, i < n ∧ o = .ok (.int (Int.ofNat i)) () := by
  simp only [ADesc.run, Act.run_pick]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy
    exact ⟨i, List.mem_range.1 hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨_, List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩, rfl⟩

/-- A successful bind of results. -/
theorem M.bind_ok {α β : Type} {m : M α} {k : α → M β} {b : β} (h : m >>= k = .ok b) :
    ∃ a, m = .ok a ∧ k a = .ok b := by
  cases m with
  | ok a => exact ⟨a, rfl, h⟩
  | error e => cases h

/-- A failing bind of a result to a pure continuation: the result fails. -/
theorem M.bind_pure_err {α β : Type} {m : M α} {f : α → β} {e : Err}
    (h : (m >>= fun y => pure (f y)) = .error e) : m = .error e := by
  cases m with
  | ok a => cases h
  | error e' => cases h; rfl

/-! ## Callees -/

variable {fuel : Nat}

/-- A callee whose successors a `bind` step lists has no failing run. -/
theorem call_sem_noerr {a : ActionId} {vals succs : List Val}
    (h : (sem c fuel).call a vals = .ok succs) :
    ∀ e s, ¬ (actionProg c fuel a vals).Run default (.err e s) := by
  have h1 : collect (outsF (budget - 1) c fuel a vals) = .ok succs := h
  have h2 := collect_outsF_mono (Nat.le_succ (budget - 1)) c fuel h1 not_budget_ok
  rw [outsF_succ] at h2
  exact (collect_outs_ok (img_actionD _ _ _ _) h2).2.1

/-- The arity check of a call. -/
def Arity (act : Action) (vals : List Val) : Prop :=
  vals.length = act.params ∧ act.params ≤ act.locals.length

/-- The good runs of an action's program: its body's, in the frame of its arguments. -/
theorem actionProg_ok {a : ActionId} {vals : List Val} {act : Action}
    (hact : c.prog.actions[a]? = some act) {s0 y : Val} :
    (actionProg c fuel a vals).Run s0 (.ok () y) ↔
      Arity act vals ∧ Steps (sem c fuel) (Env.ofArgs vals act.locals.length) act.body (.ok y) := by
  unfold actionProg actionD Arity
  simp only [hact]
  split
  · next hbad =>
    simp only [Act.run_fail]
    constructor
    · intro h; cases h
    · rintro ⟨⟨h1, h2⟩, -⟩
      simp only [bne_iff_ne, ne_eq, gt_iff_lt, Bool.or_eq_true, decide_eq_true_eq] at hbad
      rcases hbad with hb | hb
      · exact absurd h1 hb
      · exact absurd h2 (Nat.not_le_of_gt hb)
  · next hgood =>
    simp only [bne_iff_ne, ne_eq, gt_iff_lt, Bool.or_eq_true, decide_eq_true_eq, not_or,
      Decidable.not_not, Nat.not_lt] at hgood
    rw [(run_stepD_iff (sem c fuel) s0 _ act.body).1 y]
    exact ⟨fun h => ⟨hgood, h⟩, fun h => h.2⟩

/-- The failing runs of an action's program: a bad arity, or a failing run of its body. -/
theorem actionProg_err {a : ActionId} {vals : List Val} {act : Action}
    (hact : c.prog.actions[a]? = some act) {s0 : Val} :
    (∃ e s, (actionProg c fuel a vals).Run s0 (.err e s)) ↔
      ¬ Arity act vals ∨
        ∃ e, Steps (sem c fuel) (Env.ofArgs vals act.locals.length) act.body (.error e) := by
  unfold actionProg actionD Arity
  simp only [hact]
  split
  · next hbad =>
    simp only [Act.run_fail]
    refine ⟨fun _ => Or.inl ?_, fun _ => ⟨_, _, rfl⟩⟩
    rintro ⟨h1, h2⟩
    simp only [bne_iff_ne, ne_eq, gt_iff_lt, Bool.or_eq_true, decide_eq_true_eq] at hbad
    rcases hbad with hb | hb
    · exact absurd h1 hb
    · exact absurd h2 (Nat.not_le_of_gt hb)
  · next hgood =>
    simp only [bne_iff_ne, ne_eq, gt_iff_lt, Bool.or_eq_true, decide_eq_true_eq, not_or,
      Decidable.not_not, Nat.not_lt] at hgood
    constructor
    · rintro ⟨e, s, h⟩
      exact Or.inr ⟨e, ((run_stepD_iff (sem c fuel) s0 _ act.body).2 e).1 ⟨s, h⟩⟩
    · rintro (h | ⟨e, h⟩)
      · exact absurd hgood h
      · obtain ⟨s, hs⟩ := ((run_stepD_iff (sem c fuel) s0 _ act.body).2 e).2 h
        exact ⟨e, s, hs⟩

/-- The frame a term makes for a callee whose arity is right. -/
theorem frameOf_ok {a : ActionId} {vals : List Val} {act : Action}
    (hact : c.prog.actions[a]? = some act) (har : Arity act vals) :
    frameOf c a vals = .ok (encEnv (Env.ofArgs vals act.locals.length)) := by
  unfold frameOf
  simp only [hact]
  have : (vals.length != act.params || decide (act.params > act.locals.length)) = false := by
    simp [har.1, Nat.not_lt.2 har.2]
  rw [ite_eq_right (by simp [this])]
  rfl

/-- The good runs of an action's program do not depend on the state they start from. -/
theorem actionProg_indep {a : ActionId} {vals : List Val} {s0 s1 y : Val}
    (h : (actionProg c fuel a vals).Run s0 (.ok () y)) :
    (actionProg c fuel a vals).Run s1 (.ok () y) := by
  unfold actionProg actionD at h ⊢
  split at h
  · rw [Act.run_fail] at h; cases h
  · split at h
    · rw [Act.run_fail] at h; cases h
    · next hc =>
      rw [ite_eq_right hc]
      exact ((run_stepD_iff _ s1 _ _).1 y).2 (((run_stepD_iff _ s0 _ _).1 y).1 h)

/-- Whether an action's program can fail does not depend on the state it starts from. -/
theorem actionProg_indep_err {a : ActionId} {vals : List Val} {s0 s1 : Val} {e : Err} {s : Val}
    (h : (actionProg c fuel a vals).Run s0 (.err e s)) :
    ∃ s', (actionProg c fuel a vals).Run s1 (.err e s') := by
  unfold actionProg actionD at h ⊢
  split at h
  · rw [Act.run_fail] at h; cases h; exact ⟨_, Act.run_fail.2 rfl⟩
  · split at h
    · next hc => rw [Act.run_fail] at h; cases h; rw [ite_eq_left hc]; exact ⟨_, Act.run_fail.2 rfl⟩
    · next hc =>
      rw [ite_eq_right hc]
      exact ((run_stepD_iff _ s1 _ _).2 e).2 (((run_stepD_iff _ s0 _ _).2 e).1 ⟨s, h⟩)

/-- The good runs of splitting an operation's yield. -/
theorem splitOut_ok {b : Bool} {y r t' : Val} :
    (splitOut b y).Run y (.ok r t') ↔
      (b = true ∧ y = .tuple [t', r]) ∨ (b = false ∧ t' = y ∧ r = P) := by
  unfold splitOut
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ite_false, false_and, false_or, true_and, Act.run_bind,
      Act.run_set, Act.run_pure]
    constructor
    · rintro (⟨_, s', h1, h2⟩ | ⟨_, _, h1, _⟩)
      · cases h1; cases h2; exact ⟨rfl, rfl⟩
      · cases h1
    · rintro ⟨rfl, rfl⟩
      exact Or.inl ⟨(), _, rfl, rfl⟩
  | true =>
    simp only [ite_true, true_and, Bool.true_eq_false, false_and, or_false]
    split
    · next t0 r0 =>
      simp only [Act.run_bind, Act.run_set, Act.run_pure]
      constructor
      · rintro (⟨_, s', h1, h2⟩ | ⟨_, _, h1, _⟩)
        · cases h1; cases h2; rfl
        · cases h1
      · intro h
        cases h
        exact Or.inl ⟨(), _, rfl, rfl⟩
    · next hne =>
      simp only [Act.run_fail]
      constructor
      · intro h; cases h
      · intro h; exact absurd h (hne _ _)

/-- Splitting an operation's yield fails only on a yield that should be a pair and is not. -/
theorem splitOut_err {b : Bool} {y s : Val} {e : Err} (h : (splitOut b y).Run y (.err e s)) :
    b = true ∧ ¬ ∃ t' r, y = .tuple [t', r] := by
  unfold splitOut at h
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ite_false, Act.run_bind, Act.run_set, Act.run_pure] at h
    rcases h with ⟨_, s', h1, h2⟩ | ⟨_, _, h1, _⟩
    · cases h1; cases h2
    · cases h1
  | true =>
    simp only [ite_true] at h
    split at h
    · simp only [Act.run_bind, Act.run_set, Act.run_pure] at h
      rcases h with ⟨_, s', h1, h2⟩ | ⟨_, _, h1, _⟩
      · cases h1; cases h2
      · cases h1
    · next hne => exact ⟨rfl, fun ⟨t', r, h⟩ => hne t' r h⟩

/-- The good runs of an operation's handler: a good run of the handler action, split. -/
theorem opProg_ok (K : Den) {o : ActionId} {args : List Val} {t r t' : Val} :
    (opProg K o args).Run t (.ok r t') ↔
      ∃ y, (actionProg K.c K.fuel o (t :: args)).Run t (.ok () y) ∧
        ((K.res o = true ∧ y = .tuple [t', r]) ∨ (K.res o = false ∧ t' = y ∧ r = P)) := by
  unfold opProg
  rw [Act.run_get_bind, Act.run_bind]
  constructor
  · rintro (⟨_, y, h1, h2⟩ | ⟨_, _, _, h2⟩)
    · rw [Act.run_get_bind] at h2
      exact ⟨y, h1, splitOut_ok.1 h2⟩
    · cases h2
  · rintro ⟨y, h1, h2⟩
    exact Or.inl ⟨(), y, h1, Act.run_get_bind.2 (splitOut_ok.2 h2)⟩

/-- A failing run of an operation's handler: the handler action fails, or yields no pair where
it should. -/
theorem opProg_err (K : Den) {o : ActionId} {args : List Val} {t s : Val} {e : Err}
    (h : (opProg K o args).Run t (.err e s)) :
    (∃ s', (actionProg K.c K.fuel o (t :: args)).Run t (.err e s')) ∨
      ∃ y, (actionProg K.c K.fuel o (t :: args)).Run t (.ok () y) ∧ K.res o = true ∧
        ¬ ∃ t' r, y = .tuple [t', r] := by
  unfold opProg at h
  rw [Act.run_get_bind, Act.run_bind] at h
  rcases h with ⟨_, y, h1, h2⟩ | ⟨e', s', h1, h2⟩
  · rw [Act.run_get_bind] at h2
    exact Or.inr ⟨y, h1, splitOut_err h2⟩
  · cases h2
    exact Or.inl ⟨_, h1⟩

/-- The good runs of an operation at a key: the entry, a good run of the operation on it, and
the entry put back. -/
theorem opAtP_ok (K : Den) {o : ActionId} {p : List PathV} {args : List Val} {m r m' : Val} :
    (opAt K o p args).Run m (.ok r m') ↔
      ∃ t t', readPath p m = .ok t ∧ (opProg K o args).Run t (.ok r t') ∧
        updatePath p m t' = .ok m' := by
  unfold opAt
  rw [Act.run_get_bind]
  cases hi : readPath p m with
  | error e => simp [Act.run_fail]
  | ok t =>
    simp only [Act.run_bind, Act.run_set, Act.run_get]
    constructor
    · intro h
      rcases h with ⟨_, s1, h1, h2⟩ | ⟨_, _, h1, _⟩
      · cases h1
        rcases h2 with ⟨r', t', h3, h4⟩ | ⟨_, _, _, h4⟩
        · rcases h4 with ⟨a, s2, h5, h6⟩ | ⟨_, _, h5, _⟩
          · cases h5
            split at h6
            · rw [Act.run_fail] at h6; cases h6
            · next m'' hu =>
              rw [Act.run_bind] at h6
              rcases h6 with ⟨_, _, h7, h8⟩ | ⟨_, _, h7, _⟩
              · rw [Act.run_set] at h7; cases h7
                rw [Act.run_pure] at h8; cases h8
                exact ⟨t, _, rfl, h3, hu⟩
              · rw [Act.run_set] at h7; cases h7
          · cases h5
        · cases h4
      · cases h1
    · rintro ⟨t0, t', h0, h3, hu⟩
      cases h0
      refine Or.inl ⟨(), _, rfl, Or.inl ⟨r, t', h3, Or.inl ⟨t', t', rfl, ?_⟩⟩⟩
      rw [hu, Act.run_bind]
      exact Or.inl ⟨(), m', Act.run_set.2 rfl, Act.run_pure.2 rfl⟩

/-- A failing run of an operation at a key: no entry at the key, the operation fails on it, or
the entry cannot be put back. -/
theorem opAtP_err (K : Den) {o : ActionId} {p : List PathV} {args : List Val} {m s : Val} {e : Err}
    (h : (opAt K o p args).Run m (.err e s)) :
    readPath p m = .error e ∨ (∃ t s', readPath p m = .ok t ∧ (opProg K o args).Run t (.err e s')) ∨
      ∃ t r t', readPath p m = .ok t ∧ (opProg K o args).Run t (.ok r t') ∧
        updatePath p m t' = .error e := by
  unfold opAt at h
  rw [Act.run_get_bind] at h
  cases hi : readPath p m with
  | error e' =>
    rw [hi, Act.run_fail] at h
    cases h
    exact Or.inl rfl
  | ok t =>
    rw [hi] at h
    simp only [Act.run_bind, Act.run_set, Act.run_get] at h
    rcases h with ⟨_, s1, h1, h2⟩ | ⟨_, _, h1, _⟩
    · cases h1
      rcases h2 with ⟨r, t', h3, h4⟩ | ⟨e', s', h3, h4⟩
      · rcases h4 with ⟨a, s2, h5, h6⟩ | ⟨_, _, h5, _⟩
        · cases h5
          split at h6
          · next e'' hu =>
            rw [Act.run_fail] at h6; cases h6
            exact Or.inr (Or.inr ⟨t, r, _, rfl, h3, hu⟩)
          · rw [Act.run_bind] at h6
            rcases h6 with ⟨_, _, h7, h8⟩ | ⟨_, _, h7, _⟩
            · rw [Act.run_pure] at h8; cases h8
            · rw [Act.run_set] at h7; cases h7
        · cases h5
      · cases h4
        exact Or.inr (Or.inl ⟨t, _, rfl, h3⟩)
    · cases h1

/-- Reading at one key is the entry at the key. -/
theorem readPath_index (k m : Val) : readPath [.index k] m = idxV m k := by
  simp only [readPath, bind, Except.bind, pure, Except.pure]
  cases idxV m k <;> rfl

theorem opAt_ok (K : Den) {o : ActionId} {k : Val} {args : List Val} {m r m' : Val} :
    (opAt K o [.index k] args).Run m (.ok r m') ↔
      ∃ t t', idxV m k = .ok t ∧ (opProg K o args).Run t (.ok r t') ∧
        updatePath [.index k] m t' = .ok m' := by
  rw [opAtP_ok, readPath_index]

theorem opAt_err (K : Den) {o : ActionId} {k : Val} {args : List Val} {m s : Val} {e : Err}
    (h : (opAt K o [.index k] args).Run m (.err e s)) :
    idxV m k = .error e ∨ (∃ t s', idxV m k = .ok t ∧ (opProg K o args).Run t (.err e s')) ∨
      ∃ t r t', idxV m k = .ok t ∧ (opProg K o args).Run t (.ok r t') ∧
        updatePath [.index k] m t' = .error e := by
  have := opAtP_err K h
  rw [readPath_index] at this
  exact this

/-- An entry that can be read at a key can be put back at it. -/
theorem idxV_put {m k t : Val} (h : idxV m k = .ok t) (t' : Val) :
    ∃ m', updatePath [.index k] m t' = .ok m' := by
  cases m with
  | map es => exact ⟨_, rfl⟩
  | seq xs =>
    simp only [idxV, bind, Except.bind] at h
    cases hp : seqPos xs k with
    | error e => rw [hp] at h; cases h
    | ok i =>
      have hi : i < xs.length := by
        unfold seqPos at hp
        simp only [bind, Except.bind] at hp
        cases hk : k.asInt with
        | error e => rw [hk] at hp; cases hp
        | ok n =>
          rw [hk] at hp
          simp only at hp
          split at hp
          · cases hp
          · next hn =>
            simp only [pure, Except.pure, Except.ok.injEq] at hp
            subst hp
            simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hn
            omega
      exact ⟨.seq (xs.set i t'), by
        simp only [updatePath, hp, setAt, List.getElem?_eq_getElem hi, bind, Except.bind]
        rfl⟩
  | _ => simp [idxV] at h

/-- A position `seqPos` finds is in range. -/
theorem seqPos_lt {xs : List Val} {k : Val} {i : Nat} (hp : seqPos xs k = .ok i) : i < xs.length := by
  unfold seqPos at hp
  simp only [bind, Except.bind] at hp
  cases hk : k.asInt with
  | error e => rw [hk] at hp; cases hp
  | ok n =>
    rw [hk] at hp
    simp only at hp
    split at hp
    · cases hp
    · next hn =>
      simp only [pure, Except.pure, Except.ok.injEq] at hp
      subst hp
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hn
      omega

/-- An update of the entry at a key: the form of the result. -/
theorem updK_form {m k v m1 : Val} (h : updatePath [.index k] m v = .ok m1) :
    (∃ es, m = .map es ∧ m1 = .map (Val.put k v es)) ∨
    ∃ xs i, m = .seq xs ∧ seqPos xs k = .ok i ∧ i < xs.length ∧ m1 = .seq (xs.set i v) := by
  cases m with
  | map es =>
    cases h
    exact Or.inl ⟨es, rfl, rfl⟩
  | seq xs =>
    simp only [updatePath, bind, Except.bind] at h
    cases hp : seqPos xs k with
    | error e => rw [hp] at h; cases h
    | ok i =>
      rw [hp] at h
      have hi := seqPos_lt hp
      simp only [setAt, List.getElem?_eq_getElem hi, bind, Except.bind] at h
      cases h
      exact Or.inr ⟨xs, i, rfl, hp, hi, rfl⟩
  | _ => simp [updatePath, unsup, throw, throwThe, MonadExceptOf.throw] at h <;> cases h

/-- The entry at a key just put there. -/
theorem idxV_updK {m k v m1 : Val} (h : updatePath [.index k] m v = .ok m1) :
    idxV m1 k = .ok v := by
  rcases updK_form h with ⟨es, rfl, rfl⟩ | ⟨xs, i, rfl, hp, hi, rfl⟩
  · simp [idxV, Val.lookup_put_self, pure, Except.pure]
  · have hp' : seqPos (xs.set i v) k = .ok i := by
      unfold seqPos at hp ⊢; simpa using hp
    simp [idxV, hp', bind, Except.bind, pure, Except.pure, hi]

/-- Two updates at one key are the last. -/
theorem updK_updK {m k v m1 t m2 : Val} (h1 : updatePath [.index k] m v = .ok m1)
    (h2 : updatePath [.index k] m1 t = .ok m2) : updatePath [.index k] m t = .ok m2 := by
  rcases updK_form h1 with ⟨es, rfl, rfl⟩ | ⟨xs, i, rfl, hp, hi, rfl⟩
  · rcases updK_form h2 with ⟨es', he, rfl⟩ | ⟨_, _, he, -⟩
    · cases he; simp only [updatePath]
      cases hl : Val.lookup k es <;> simp [Val.put_put, pure, Except.pure]
    · cases he
  · rcases updK_form h2 with ⟨_, he, -⟩ | ⟨xs', i', he, hp', hi', rfl⟩
    · cases he
    · cases he
      have hii : i' = i := by
        have : seqPos (xs.set i v) k = seqPos xs k := by unfold seqPos; simp
        rw [this, hp] at hp'; cases hp'; rfl
      subst hii
      simp only [updatePath, hp, setAt, List.getElem?_eq_getElem hi, bind, Except.bind,
        List.set_set]
      rfl

/-- An operation the layout names runs the handler action that implements it. -/
theorem hd_call {L : Layout} {c : Ctx} {fuel : Nat} {n : OpName} {a : ActionId}
    (h : L.impl n = some a) (vs : List Val) :
    (hd (L.den c fuel)) Val (OpE.call n [] vs) = opProg (L.den c fuel) a vs := by
  simp [hd, Layout.den, h]

/-- An operation at a key runs the handler action on the map's entry at the key. -/
theorem hd_callK {L : Layout} {c : Ctx} {fuel : Nat} {n : OpName} {a : ActionId}
    (h : L.impl n = some a) (kv : Val) (vs : List Val) :
    (hd (L.den c fuel)) Val (OpE.call n [.index kv] vs) = opAt (L.den c fuel) a [.index kv] vs := by
  simp [hd, Layout.den, h]

/-! ## Frames -/

variable {L : Layout} {F : Fr} {k : Nat}

/-- The variable of every handle-shaped local holds a handle, whether or not the local is in
range of the environments. -/
def HndOK (env : CEnv) (sh : Shapes) : Prop :=
  ∀ l h, sh.get l = .hnd h → ∃ t, env h = .hnd t

/-- Binding a variable no shape names keeps the handles. -/
theorem HndOK.upd {env : CEnv} {sh : Shapes} (h : HndOK env sh) {x : Var}
    (hx : ∀ l hh, hh ∈ hvar (sh.get l) → hh ≠ x) (v : Source.Val Val Val) :
    HndOK (upd env x v) sh := fun l hh hl => by
  rw [Source.upd_other _ _ (hx l hh (by rw [hl]; simp [hvar]))]
  exact h l hh hl

/-- Giving a local a shape keeps the handles, if a handle shape's variable holds one. -/
theorem HndOK.set {env : CEnv} {sh : Shapes} (h : HndOK env sh) (l : LocalId) {shp : Shape}
    (hs : ∀ hh, shp = .hnd hh → ∃ t, env hh = .hnd t) : HndOK env (sh.set l shp) :=
  fun l' hh hl => by
    rw [Shapes.get_set] at hl
    split at hl
    · exact hs hh hl
    · exact h l' hh hl

/-- A callee's frame has no handle-shaped local. -/
theorem hndOK_callee (env : CEnv) (h : Var) : HndOK env [(0, .st h)] := fun l hh hl => by
  cases l with
  | zero => simp [Shapes.get, List.lookup] at hl
  | succ l => simp [Shapes.get, List.lookup] at hl

/-- A number below a bound differs from one at or above it. -/
theorem ne_of_lt_le {a k b : Nat} (h1 : a < k) (h2 : k ≤ b) : a ≠ b :=
  Nat.ne_of_lt (Nat.lt_of_lt_of_le h1 h2)

/-- The live handle is current for every carrier field. -/
theorem Fr.current_live (F : Fr) (c : Nat) : F.current F.live c = true := by
  simp [Fr.current, Fr.since]

/-- On a model with several carrier fields: the live handle is the tuple of the carrier fields,
and a handle current for `c` (`Fr.current`) is a variable below `k`, not the frame variable,
whose part `c` is the live handle's. -/
def CurOK (L : Layout) (F : Fr) (k : Nat) (env : CEnv) : Prop :=
  L.multi = true →
    (∃ xs, env F.live = .hnd (.tuple xs) ∧ xs.length = L.cf.length) ∧
    ∀ h c, F.current h c = true → h < k ∧ h ≠ F.fr ∧
      ∃ m m', env h = .hnd m ∧ env F.live = .hnd m' ∧ part L.cf c m = part L.cf c m'

theorem CurOK.mono {env : CEnv} (h : CurOK L F k env) {k' : Nat} (hk : k ≤ k') :
    CurOK L F k' env := fun hm =>
  ⟨(h hm).1, fun h' c hc => by
    obtain ⟨h1, h2, h3⟩ := (h hm).2 h' c hc
    exact ⟨Nat.lt_of_lt_of_le h1 hk, h2, h3⟩⟩

/-- Rebinding a variable that is no current handle keeps the invariant. -/
theorem CurOK.rebind {env : CEnv} (h : CurOK L F k env) {x : Var}
    (hx : ∀ h' c, F.current h' c = true → h' ≠ x) (v : Source.Val Val Val) :
    CurOK L F k (Source.upd env x v) := fun hm => by
  have hl : F.live ≠ x := hx _ 0 (F.current_live 0)
  refine ⟨by rw [Source.upd_other _ _ hl]; exact (h hm).1, fun h' c hc => ?_⟩
  rw [Source.upd_other _ _ (hx h' c hc), Source.upd_other _ _ hl]
  exact (h hm).2 h' c hc

theorem CurOK.fresh {env : CEnv} (h : CurOK L F k env) {x : Var} (hx : k ≤ x)
    (v : Source.Val Val Val) : CurOK L F k (Source.upd env x v) := by
  by_cases hm : L.multi = true
  · exact h.rebind (fun h' c hc => ne_of_lt_le ((h hm).2 h' c hc).1 hx) v
  · exact fun hm' => absurd hm' hm

theorem CurOK.frame {env : CEnv} (h : CurOK L F k env) (v : Source.Val Val Val) :
    CurOK L F k (Source.upd env F.fr v) := by
  by_cases hm : L.multi = true
  · exact h.rebind (fun h' c hc => ((h hm).2 h' c hc).2.1) v
  · exact fun hm' => absurd hm' hm

/-- With one carrier field the invariant says nothing. -/
theorem CurOK.single {env : CEnv} (hm : L.multi = false) : CurOK L F k env :=
  fun hm' => by rw [hm] at hm'; cases hm'

/-- The invariant of a frame after the interface's constructor: its variables are below `k`,
its locals are related by their shapes, its handle-shaped locals name handles, its frame
variable holds the placeholder environment, and, with several carrier fields, the handles
current for a carrier field agree with the live handle on it (`CurOK`). -/
structure Inv (L : Layout) (F : Fr) (k : Nat) (real ph : SpockIR.Env) (env : CEnv) : Prop where
  ct : F.ctor = none
  ok : FrOK F.fr F.sh k
  loc : Loc L.cf env F.sh real ph
  hd : HndOK env F.sh
  fr : env F.fr = .data (encEnv ph)
  cur : CurOK L F k env

/-- The invariant holds for any later bound on the variables. -/
theorem Inv.mono (h : Inv L F k real ph env) {k' : Nat} (hk : k ≤ k') : Inv L F k' real ph env :=
  ⟨h.ct, h.ok.mono hk, h.loc, h.hd, h.fr, h.cur.mono hk⟩

/-- Binding a fresh variable keeps the invariant. -/
theorem Inv.fresh (h : Inv L F k real ph env) {x : Var} (hx : k ≤ x) (val : Source.Val Val Val) :
    Inv L F k real ph (upd env x val) :=
  ⟨h.ct, h.ok, h.loc.upd_env val (h.ok.fresh hx), h.hd.upd (h.ok.fresh hx) val, by
    rw [Source.upd_other _ _ (ne_of_lt_le h.ok.1 hx)]; exact h.fr, h.cur.fresh hx val⟩

/-- Rebinding the frame variable to related environments keeps the invariant. -/
theorem Inv.rebind (h : Inv L F k real ph env) {real' ph' : SpockIR.Env}
    (hloc : Loc L.cf env F.sh real' ph') :
    Inv L F k real' ph' (upd env F.fr (.data (encEnv ph'))) :=
  ⟨h.ct, h.ok, hloc.upd_env _ h.ok.frame, h.hd.upd h.ok.frame _, Source.upd_same _ _ _,
    h.cur.frame _⟩

/-- Binding a local to related values, in both environments and in the frame variable. -/
theorem Inv.put (h : Inv L F k real ph env) (l : LocalId) {shp : Shape} {v w : Val}
    (hv : RelV L.cf env shp v w) (hs : ∀ hh, hh ∈ hvar shp → hh < k ∧ hh ≠ F.fr) :
    Inv L { F with sh := F.sh.set l shp } k (real.put l v)
      (ph.put l w) (upd env F.fr (.data (encEnv (ph.put l w)))) :=
  ⟨h.ct, h.ok.set l hs, (h.loc.put hv).upd_env _ (h.ok.set l hs).frame,
    (h.hd.set l fun hh e => by subst e; exact ⟨v, hv⟩).upd (h.ok.set l hs).frame _,
    Source.upd_same _ _ _, h.cur.frame _⟩

/-- The handles current in a frame with no operations since its start: the live handle. -/
theorem Fr.current_nil {F : Fr} (hs : F.steps = []) {h : Var} {c : Nat}
    (hc : F.current h c = true) : h = F.live := by
  unfold Fr.current Fr.since at hc
  rw [hs] at hc
  by_cases hh : h = F.live
  · exact hh
  · simp [hh, stepsSince] at hc

/-- The invariant does not need the operations since the frame's start. -/
theorem Inv.reset (h : Inv L F k real ph env) : Inv L { F with steps := [] } k real ph env :=
  ⟨h.ct, h.ok, h.loc, h.hd, h.fr, fun hm => ⟨(h.cur hm).1, fun h' c hc => by
    have := Fr.current_nil (F := { F with steps := [] }) rfl hc
    subst this
    exact (h.cur hm).2 _ c (F.current_live c)⟩⟩

/-- A frame with no operations since its start, whose live handle is a tuple of the carrier
fields, a variable below `k` and not the frame variable. -/
theorem CurOK.start {env : CEnv} (hs : F.steps = []) (hk : F.live < k) (hfr : F.live ≠ F.fr)
    {t : Val} (he : env F.live = .hnd t) (ht : TupOK L.cf t) : CurOK L F k env := fun hm => by
  obtain ⟨xs, rfl, hl⟩ := ht.multi (Layout.multi_iff.1 hm)
  refine ⟨⟨xs, he, hl⟩, fun h c hc => ?_⟩
  have := Fr.current_nil hs hc
  subst this
  exact ⟨hk, hfr, _, _, he, he, rfl⟩

/-- The frame after a bound model action: the state local holds the handle `h'` the action
returned, now live, with no operations since. -/
theorem Inv.callPut (h : Inv L F k real ph env) (l : LocalId) {h' : Var} {t1 : Val}
    {T1 : TypeId} {fs1 : List Val} (he : env h' = .hnd t1) (hlt : fitsF L.cf fs1.length)
    (hk : h' < k) (hne : h' ≠ F.fr) (ht : TupOK L.cf t1) :
    Inv L { F with sh := F.sh.set l (.st h'), live := h', steps := [] } k
      (real.put l (.struct T1 (plugF L.cf fs1 t1))) (ph.put l (.struct T1 fs1))
      (upd env F.fr (.data (encEnv (ph.put l (.struct T1 fs1))))) :=
  let h2 := h.put l (shp := .st h') (v := .struct T1 (plugF L.cf fs1 t1)) (w := .struct T1 fs1)
    ⟨t1, T1, fs1, he, rfl, hlt, rfl⟩ (fun hh hhv => by
      simp only [Discipline.hvar, List.mem_singleton] at hhv
      subst hhv; exact ⟨hk, hne⟩)
  ⟨h2.ct, h2.ok, h2.loc, h2.hd, h2.fr,
    CurOK.start (F := { F with sh := F.sh.set l (.st h'), live := h', steps := [] }) rfl hk hne
      (by rw [Source.upd_other _ _ hne]; exact he) ht⟩

/-- The handle of the live state is a tuple of the carrier fields. -/
theorem Inv.tupOf (h : Inv L F k real ph env) (hne : L.cf ≠ []) {hv : Var} (hl : hv = F.live)
    {t : Val} (he : env hv = .hnd t) : TupOK L.cf t := by
  by_cases hm : L.multi = true
  · obtain ⟨xs, hx, hlen⟩ := (h.cur hm).1
    rw [← hl, he] at hx
    cases hx
    exact TupOK.of_multi hlen
  · rw [L.single (by simpa using hm) hne]; trivial

/-- `Inv.put` with one carrier field, and any live handle. -/
theorem Inv.put1 (h : Inv L F k real ph env) (hL : L.cf = [L.cf0]) (hm : L.multi = false)
    (l : LocalId) {shp : Shape} {v w : Val} (hv : RelV [L.cf0] env shp v w)
    (hs : ∀ hh, hh ∈ hvar shp → hh < k ∧ hh ≠ F.fr) (live : Var) :
    Inv L { F with sh := F.sh.set l shp, live := live } k (real.put l v)
      (ph.put l w) (upd env F.fr (.data (encEnv (ph.put l w)))) :=
  let h' := h.put l (hL ▸ hv) hs
  ⟨h'.ct, h'.ok, h'.loc, h'.hd, h'.fr, CurOK.single hm⟩

/-- The variables of the shape a `let` binds are named by the frame. -/
theorem LetOK.hvar {v : Expr} {shp : Shape} (h : LetOK cf S sh v shp) :
    ∀ hh, hh ∈ hvar shp → ∃ l, hh ∈ hvar (sh.get l) := by
  rcases h with ⟨_, rfl⟩ | ⟨b, _, rfl⟩ | ⟨b, ty, h0, _, hp, rfl⟩ | ⟨b, ty, h0, hb, c', av, _, hp, rfl⟩
  · intro hh h; cases h
  · intro hh h; exact ⟨b, h⟩
  · intro hh h; exact ⟨b, by rw [hp]; simp only [Discipline.hvar] at h ⊢; exact h⟩
  · intro hh h; exact ⟨b, by rw [hp]; simp only [Discipline.hvar] at h ⊢; exact h⟩

/-- The handle variable of a receiver is one of the frame. -/
theorem Recv.hvar {cf : Nat} {e : Expr} {hv : Var} (h : Recv cf sh e hv) :
    ∃ l, hv ∈ hvar (sh.get l) := by
  rcases h with ⟨s, _, _, hs⟩ | ⟨l, _, hs⟩
  · exact ⟨s, by rw [hs]; simp [Discipline.hvar]⟩
  · exact ⟨l, by rw [hs]; simp [Discipline.hvar]⟩

/-- The handle variable of a receiver at a key is one of the frame. -/
theorem RecvK.hvar {cf : Nat} {e : Expr} {hv : Var} {kl : LocalId} {ke : Expr}
    (h : RecvK cf sh e hv kl ke) : ∃ l, hv ∈ hvar (sh.get l) := by
  obtain ⟨s, _, _, _, _, hs, _⟩ := h
  exact ⟨s, by rw [hs]; simp [Discipline.hvar]⟩

/-- The handle variables of an instance receiver are one local's. -/
theorem RecvI.hvar {e : Expr} {hv h₀ av : Var} (h : RecvI sh e hv h₀ av) :
    ∃ l, hv ∈ hvar (sh.get l) ∧ h₀ ∈ hvar (sh.get l) ∧ av ∈ hvar (sh.get l) := by
  obtain ⟨l, _, _, hs⟩ := h
  exact ⟨l, by rw [hs]; simp [Discipline.hvar]⟩

/-- The handle variable of a yielded state is one of the frame. -/
theorem YForm.hvar {cf : Nat} {cs : List Nat} {e : Expr} {hv : Var} (h : YForm cf cs S sh e hv) :
    ∃ l, hv ∈ hvar (sh.get l) := by
  cases h with
  | @loc s _ hk hs => exact ⟨s, by rw [hs]; simp [Discipline.hvar]⟩
  | @struct t fs cx hl _ hk hc hcl hh hclean => exact ⟨hl, by rw [hh]; simp [Discipline.hvar]⟩
  | @upd s ty ups h0 b hk hs hf =>
    have key : ∀ (ups : List (List PathStep × Expr)) (b b' : Var × Bool),
        Fold (fun u (b b' : Var × Bool) => UpStep cf cs S sh u b.1 b'.1) ups b b' →
        (∃ l, b.1 ∈ Discipline.hvar (sh.get l)) →
        ∃ l, b'.1 ∈ Discipline.hvar (sh.get l) := by
      intro ups
      induction ups with
      | nil => intro b b' hf hb; cases hf; exact hb
      | cons u us ih =>
        intro b b' hf hb
        obtain ⟨b1, h1, h2⟩ := hf
        refine ih b1 b' h2 ?_
        rcases h1 with ⟨_, hl, _, hs⟩ | ⟨_, _, _, _, he, _⟩
        · exact ⟨hl, by rw [hs]; simp [Discipline.hvar]⟩
        · rw [he]; exact hb
    exact key ups _ _ hf ⟨s, by rw [hs]; simp [Discipline.hvar]⟩

/-! ## Branching on an index -/

/-- A chain of tests on an index runs the term at the index. -/
theorem seval_chain {hdl : Handler OpE Val Err} {ob : Val → Val} (K : Den) {cv : Var}
    {env : CEnv} {i : Nat}
    (hv : ∀ m, PDesc.run (.idx m) ((env cv).obs ob) = decide (i = m)) :
    ∀ (ts : List ITm) (j : Nat), j ≤ i → i - j < ts.length →
      ∀ {tr : List (Event OpE)} {o : Out Unit Err (Val × Val)},
      SEval hdl ob ((chain cv j ts).toTm K) env () tr o ↔
        ∃ t, ts[i - j]? = some t ∧ SEval hdl ob (t.toTm K) env () tr o
  | [], j, _, h => absurd h (Nat.not_lt_zero _)
  | [t], j, hj, h => by
    have : i - j = 0 := by simp only [List.length_singleton] at h; omega
    simp only [chain, this, List.getElem?_cons_zero, Option.some.injEq, exists_eq_left']
  | t :: t2 :: ts, j, hj, h => by
    simp only [chain, ITm.toTm]
    have ih := seval_chain (hdl := hdl) K hv (t2 :: ts) (j + 1)
    constructor
    · intro hs
      cases hs with
      | iteT hp he =>
        rw [hv j] at hp
        have hij : i = j := by simpa using hp
        subst hij
        exact ⟨t, by simp, he⟩
      | iteF hp he =>
        rw [hv j] at hp
        have hij : i ≠ j := by simpa using hp
        have h1 : j + 1 ≤ i := by omega
        have h2 : i - (j + 1) < (t2 :: ts).length := by
          simp only [List.length_cons] at h ⊢; omega
        obtain ⟨t', ht', hs'⟩ := (ih h1 h2).1 he
        refine ⟨t', ?_, hs'⟩
        rw [show i - j = i - (j + 1) + 1 by omega, List.getElem?_cons_succ]
        exact ht'
    · rintro ⟨t', ht', hs'⟩
      by_cases hij : i = j
      · subst hij
        simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at ht'
        subst ht'
        exact .iteT (by rw [hv]; simp) hs'
      · have h1 : j + 1 ≤ i := by omega
        have h2 : i - (j + 1) < (t2 :: ts).length := by
          simp only [List.length_cons] at h ⊢; omega
        rw [show i - j = i - (j + 1) + 1 by omega, List.getElem?_cons_succ] at ht'
        exact .iteF (by rw [hv]; simpa using hij) ((ih h1 h2).2 ⟨t', ht', hs'⟩)

/-- The test of an index on an integer. -/
theorem idx_int (m i : Nat) : PDesc.run (.idx m) (.int (Int.ofNat i)) = decide (i = m) := by
  by_cases h : i = m
  · simp [PDesc.run, h]
  · have : ¬ ((i : Int) = (m : Int)) := fun he => h (Int.ofNat.inj he)
    simp [PDesc.run, h, this]

/-- The test of an index on an arm's index and bindings. -/
theorem idx_tuple (m i : Nat) (v : Val) :
    PDesc.run (.idx m) (.tuple [.int ((i : Nat) : Int), v]) = decide (i = m) := by
  by_cases h : i = m
  · simp [PDesc.run, h]
  · have : ¬ ((i : Int) = (m : Int)) := fun he => h (Int.ofNat.inj he)
    simp [PDesc.run, h, this]

/-! ## Arguments -/

/-- The arguments of an operation the IR evaluates: the handle, then the values the term
computes. -/
theorem op_args {cf : Nat} (hS : FnsOK c.prog [cf] S) (hloc : Loc [cf] env sh real ph) {recv : Expr}
    {rest : List Expr} {hv : Var} (hr : Recv cf sh recv hv)
    (hclean : ∀ e ∈ rest, Clean [cf] S sh.view e) (n : Nat) {vals : List Val}
    (h : evalsF (n + 3) c fuel real (recv :: rest) = .ok vals) :
    ∃ t vs, vals = t :: vs ∧ env hv = .hnd t ∧ evalsF (n + 3) c fuel ph rest = .ok vs := by
  rw [evalsF_cons] at h
  obtain ⟨t, ht, h⟩ := M.bind_ok h
  obtain ⟨vs, hvs, h⟩ := M.bind_ok h
  cases h
  exact ⟨t, vs, rfl, recv_rel hr hloc n fuel ht, by
    rw [← evalsF_clean c [cf] S hS _ fuel hclean hloc.agE]; exact hvs⟩

/-- The arguments of an operation the term computes: the IR evaluates them after the receiver,
to the handle and the same values, or fails. -/
theorem op_args_bwd {cf : Nat} (hS : FnsOK c.prog [cf] S) (hloc : Loc [cf] env sh real ph) {recv : Expr}
    {rest : List Expr} {hv : Var} (hr : Recv cf sh recv hv)
    (hclean : ∀ e ∈ rest, Clean [cf] S sh.view e) (n : Nat) :
    (∃ e, evalsF (n + 3) c fuel real (recv :: rest) = .error e) ∨
      ∃ t vs, evalsF (n + 3) c fuel real (recv :: rest) = .ok (t :: vs) ∧ env hv = .hnd t ∧
        evalsF (n + 3) c fuel ph rest = .ok vs := by
  cases h : evalsF (n + 3) c fuel real (recv :: rest) with
  | error e => exact Or.inl ⟨e, rfl⟩
  | ok vals =>
    obtain ⟨t, vs, rfl, h1, h2⟩ := op_args hS hloc hr hclean n h
    exact Or.inr ⟨t, vs, rfl, h1, h2⟩

/-- A local whose shape is data in the view (data, or a key) has one value in both
environments. -/
theorem RelV.eq_of_view {shp : Shape} {v w : Val} (h : RelV cf env shp v w)
    (hd : shp.view = .data) : v = w := by
  cases shp with
  | data => exact h
  | key _ => exact h.1
  | _ => cases hd

/-- Marking a local that holds data as the key of an operation whose arguments `av` holds, key
first, keeps the invariant. -/
theorem Inv.key (h : Inv L F k real ph env) (kl : LocalId) {av : Var} (hav : av < k ∧ av ≠ F.fr)
    (hd : (F.sh.get kl).view = .data)
    (hk : ∀ v, real[kl]? = some v → ∃ rest, env av = .data (.seq (v :: rest))) :
    Inv L { F with sh := F.sh.set kl (.key av) } k real ph env := by
  have hok : FrOK F.fr (F.sh.set kl (.key av)) k :=
    h.ok.set kl (fun hh hhv => by
      simp only [Discipline.hvar, List.mem_singleton] at hhv
      subst hhv; exact hav)
  refine ⟨h.ct, hok, ⟨h.loc.1, fun i h₁ h₂ => ?_⟩, h.hd.set kl (fun _ e => by cases e), h.fr,
    h.cur⟩
  rw [Shapes.get_set]
  by_cases hi : i = kl
  · subst hi
    have hv := RelV.eq_of_view (h.loc.2 i h₁ h₂) hd
    obtain ⟨rest, he⟩ := hk real[i] (Array.getElem?_eq_getElem h₁)
    simp only [ite_true]
    exact ⟨hv, rest, he⟩
  · simp only [hi, ite_false]
    exact h.loc.2 i h₁ h₂

/-- The receiver of an operation at a key, `s.cf[k]`, and the operation's other arguments, when
the IR evaluates them: the entry at the key of the handle's map, then the same values; the term
evaluates the key and the other arguments to the same values. -/
theorem opK_args {cf : Nat} (hS : FnsOK c.prog [cf] S) (hloc : Loc [cf] env sh real ph) {recv ke : Expr}
    {rest : List Expr} {hv : Var} {kl : LocalId} (hr : RecvK cf sh recv hv kl ke)
    (hclean : ∀ e ∈ rest, Clean [cf] S sh.view e) (n : Nat) {vals : List Val}
    (h : evalsF (n + 4) c fuel real (recv :: rest) = .ok vals) :
    ∃ t m kv vs, vals = t :: vs ∧ env hv = .hnd m ∧ idxV m kv = .ok t ∧ real[kl]? = some kv ∧
      evalsF (n + 4) c fuel ph (ke :: rest) = .ok (kv :: vs) := by
  obtain ⟨s, ty, ty', hk, hke, hs, hkd⟩ := hr
  obtain ⟨tyr, rfl⟩ := exprKind_eq hk
  obtain ⟨tyk, rfl⟩ := exprKind_eq hke
  rw [evalsF_cons] at h
  obtain ⟨t, ht, h⟩ := M.bind_ok h
  obtain ⟨vs, hvs, h⟩ := M.bind_ok h
  cases h
  have hvs' : evalsF (n + 4) c fuel ph rest = .ok vs := by
    rw [← evalsF_clean c [cf] S hS _ fuel hclean hloc.agE]; exact hvs
  simp only [evalF] at ht
  rcases hloc.get s with ⟨h1, _⟩ | ⟨v, w, h1, _, hrs⟩
  · rw [h1] at ht; cases ht
  rw [hs] at hrs
  obtain ⟨m, T, fs, hm, rfl, hlt, rfl⟩ := RelV.st_one.1 hrs
  rcases hloc.get kl with ⟨h2, _⟩ | ⟨kv, kw, h2, h3, hrk⟩
  · rw [h1, h2] at ht
    simp [bind, Except.bind, pure, Except.pure, unsup, throw, throwThe, MonadExceptOf.throw, hlt]
      at ht
  have hkw := hrk.eq_of_view hkd
  subst hkw
  have hcf : (fs.set cf m)[cf]? = some m := by simp [hlt]
  rw [h1, h2] at ht
  simp only [bind, Except.bind, pure, Except.pure, hcf] at ht
  refine ⟨t, m, kv, vs, rfl, hm, ?_, h2, ?_⟩
  · rw [← ht]
    cases m <;> rfl
  · rw [evalsF_cons]
    simp only [evalF, h3, bind, Except.bind, pure, Except.pure]
    rw [hvs']

/-- The receiver of an operation on an instance, and the operation's other arguments, when the
IR evaluates them: the instance, which is the entry at the key of the handle's map (the map of
`h₀` with it put back), then the same values; the term evaluates the other arguments to the same
values. -/
theorem opI_args {cf : Nat} (hS : FnsOK c.prog [cf] S) (hloc : Loc [cf] env sh real ph) {recv : Expr}
    {rest : List Expr} {hv h₀ av : Var} (hr : RecvI sh recv hv h₀ av)
    (hclean : ∀ e ∈ rest, Clean [cf] S sh.view e) (n : Nat) {vals : List Val}
    (h : evalsF (n + 4) c fuel real (recv :: rest) = .ok vals) :
    ∃ t m m₀ kv krest vs, vals = t :: vs ∧ env hv = .hnd m ∧ env h₀ = .hnd m₀ ∧
      env av = .data (.seq (kv :: krest)) ∧ updatePath [.index kv] m₀ t = .ok m ∧
      idxV m kv = .ok t ∧ evalsF (n + 4) c fuel ph rest = .ok vs := by
  obtain ⟨l, c', hk, hs⟩ := hr
  obtain ⟨tyr, rfl⟩ := exprKind_eq hk
  rw [evalsF_cons] at h
  obtain ⟨t, ht, h⟩ := M.bind_ok h
  obtain ⟨vs, hvs, h⟩ := M.bind_ok h
  cases h
  have hvs' : evalsF (n + 4) c fuel ph rest = .ok vs := by
    rw [← evalsF_clean c [cf] S hS _ fuel hclean hloc.agE]; exact hvs
  simp only [evalF] at ht
  rcases hloc.get l with ⟨h1, _⟩ | ⟨v, w, h1, _, hrl⟩
  · rw [h1] at ht; cases ht
  rw [h1] at ht
  cases ht
  rw [hs] at hrl
  obtain ⟨m₀, kv, krest, m, hm₀, hav, hup, hm⟩ := hrl
  exact ⟨_, m, m₀, kv, krest, vs, rfl, hm, hm₀, hav, hup, idxV_updK hup, hvs'⟩

/-- The arguments of a bound model action: the state with its handle, then the same values. -/
theorem call_args_rel (hS : FnsOK c.prog cf S) (hloc : Loc cf env sh real ph) {s : LocalId}
    {h : Var} (hs : sh.get s = .st h) {rest : List Expr}
    (hclean : ∀ e ∈ rest, Clean cf S sh.view e) (n : Nat) (ty : TyId) :
    RelM (fun vr vp => ∃ t T fs vs, env h = .hnd t ∧ fitsF cf fs.length ∧
        vp = .struct T fs :: vs ∧ vr = .struct T (plugF cf fs t) :: vs)
      (evalsF (n + 2) c fuel real (.mk (.local_ s) ty :: rest))
      (evalsF (n + 2) c fuel ph (.mk (.local_ s) ty :: rest)) := by
  rw [evalsF_cons, evalsF_cons]
  have hl := local_rel (c := c) hloc n fuel s ty
  rw [hs] at hl
  refine RelM.bind hl fun a b hab => ?_
  rw [evalsF_clean c cf S hS _ fuel hclean hloc.agE]
  cases evalsF (n + 2) c fuel ph rest with
  | error e => exact rfl
  | ok vs =>
    obtain ⟨t, T, fs, he, rfl, hlt, rfl⟩ := hab
    exact ⟨t, T, fs, vs, he, hlt, rfl, rfl⟩

/-- The frames of a bound model action: its state is related, its other arguments equal. -/
theorem ofArgs_loc {h : Var} {t : Val} {T : TypeId} {fs vs : List Val} (he : env h = .hnd t)
    (hlt : fitsF cf fs.length) (n : Nat) :
    Loc cf env [(0, .st h)] (Env.ofArgs (.struct T (plugF cf fs t) :: vs) n)
      (Env.ofArgs (.struct T fs :: vs) n) := by
  refine ⟨by rw [ofArgs_size, ofArgs_size], fun l h₁ h₂ => ?_⟩
  have hl : l < n := by rwa [ofArgs_size] at h₁
  have e₁ := ofArgs_get (.struct T (plugF cf fs t) :: vs) n l hl
  have e₂ := ofArgs_get (.struct T fs :: vs) n l hl
  rw [Array.getElem?_eq_getElem h₁] at e₁
  rw [Array.getElem?_eq_getElem h₂] at e₂
  rw [Option.some.inj e₁, Option.some.inj e₂]
  cases l with
  | zero => exact ⟨t, T, fs, he, rfl, hlt, rfl⟩
  | succ l =>
    show RelV cf env .data _ _
    simp [RelV]

/-! ## The two directions -/

/-- What the theorems assume of a model: the evaluator runs the layout's program, the functions
passed a state are clean, and an operation with a result yields a pair. -/
structure Hyp (L : Layout) (c : Ctx) (fuel : Nat) (S : List FnReq) : Prop where
  prog : c.prog = L.prog
  fns : FnsOK c.prog L.cf S
  pair : OpsPair (L.den c fuel)
  ne : L.cf ≠ []
  nodup : L.cf.Nodup
  clen : L.ctor.length = L.cf.length

/-- A good outcome of a term for the successor `s'`: the datum is a state, and `s'` is that
state with the returned handle in the carrier field. -/
def Good (L : Layout) (o : Out Unit Err (Val × Val)) (s' : Val) : Prop :=
  ∃ T fs t', o = .ok (.struct T fs, t') () ∧ fitsF L.cf fs.length ∧
    s' = .struct T (plugF L.cf fs t') ∧ TupOK L.cf t'

/-- A good outcome with one carrier field. -/
theorem Good.one {L : Layout} (hL : L.cf = [L.cf0]) {o : Out Unit Err (Val × Val)} {s' : Val} :
    Good L o s' ↔ ∃ T fs t', o = .ok (.struct T fs, t') () ∧ L.cf0 < fs.length ∧
      s' = .struct T (fs.set L.cf0 t') := by
  unfold Good; rw [hL]
  simp only [fitsF_one, plugF_one, TupOK, and_true]

/-- The handle variable of the only shaped local of a callee's frame. -/
theorem hvar_callee {h hh : Var} {l : LocalId}
    (hl : hh ∈ hvar (Shapes.get [(0, Shape.st h)] l)) : hh = h := by
  cases l with
  | zero => simpa [Shapes.get, hvar] using hl
  | succ l => simp [Shapes.get, List.lookup] at hl; cases hl

/-! ## Several carrier fields: tuples, `plugF`, and the yield of an update -/

theorem part_multi {cf : List Nat} (hm : 1 < cf.length) (c : Nat) (xs : List Val) :
    part cf c (.tuple xs) = xs.getD c P := by
  match cf, hm with
  | _ :: _ :: _, _ => rfl

theorem Layout.pre_multi {L : Layout} (hm : L.multi = true) (c : Nat) :
    L.pre c = [.component c] := by
  simp [Layout.pre, hm]

theorem readPath_comp {xs : List Val} {c : Nat} (hc : c < xs.length) (p : List PathV) :
    readPath (.component c :: p) (.tuple xs) = readPath p xs[c] := by
  simp only [readPath, compV, List.getElem?_eq_getElem hc, bind, Except.bind, pure, Except.pure]

theorem updatePath_comp {xs : List Val} {c : Nat} (hc : c < xs.length) (p : List PathV)
    (v : Val) : updatePath (.component c :: p) (.tuple xs) v =
      (updatePath p xs[c] v).map fun y => .tuple (xs.set c y) := by
  simp only [updatePath, setAt, List.getElem?_eq_getElem hc]
  cases updatePath p xs[c] v <;> rfl

/-- `part` of a tuple at a component within range. -/
theorem part_multi_get {cf : List Nat} (hm : 1 < cf.length) {xs : List Val} {c : Nat}
    (hc : c < xs.length) : part cf c (.tuple xs) = xs[c] := by
  rw [part_multi hm]; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc]

/-- Setting one component changes only its part. -/
theorem part_set {cf : List Nat} (hm : 1 < cf.length) {xs : List Val} {c c' : Nat}
    (hc : c < xs.length) (v : Val) :
    part cf c' (.tuple (xs.set c v)) = if c' = c then v else part cf c' (.tuple xs) := by
  rw [part_multi hm, part_multi hm]
  by_cases h : c' = c
  · subst h; simp [List.getD_eq_getElem?_getD, hc]
  · simp [h, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm h)]


theorem plugN_at (cf : List Nat) (t : Val) :
    ∀ (is : List Nat) (c0 : Nat) (fs : List Val) (c : Nat) (hc : c < is.length), is.Nodup →
      (plugN cf t is c0 fs)[is[c]]? = fs[is[c]]?.map (fun _ => part cf (c0 + c) t)
  | [], _, _, c, hc, _ => absurd hc (Nat.not_lt_zero _)
  | i :: is, c0, fs, 0, _, hn => by
    have hi : i ∉ is := (List.nodup_cons.1 hn).1
    simp only [plugN, List.getElem_cons_zero]
    rw [plugN_off cf t is _ _ hi, List.getElem?_set_self']
    cases fs[i]? <;> rfl
  | i :: is, c0, fs, c + 1, hc, hn => by
    have hn' := List.nodup_cons.1 hn
    have hlt : c < is.length := by simpa using hc
    simp only [plugN, List.getElem_cons_succ]
    rw [plugN_at cf t is (c0 + 1) _ c hlt hn'.2]
    have hne : i ≠ is[c] := fun h => hn'.1 (h ▸ List.getElem_mem hlt)
    rw [List.getElem?_set_ne hne, Nat.add_right_comm, Nat.add_assoc]

theorem plugF_multi {cf : List Nat} (hm : 1 < cf.length) (fs : List Val) (t : Val) :
    plugF cf fs t = plugN cf t cf 0 fs := by
  match cf, hm with
  | _ :: _ :: _, _ => rfl

theorem plugF_at {cf : List Nat} (hm : 1 < cf.length) (hn : cf.Nodup) (fs : List Val) (t : Val)
    {c : Nat} (hc : c < cf.length) :
    (plugF cf fs t)[cf[c]]? = fs[cf[c]]?.map (fun _ => part cf c t) := by
  rw [plugF_multi hm, plugN_at cf t cf 0 fs c hc hn, Nat.zero_add]

/-- Every index is a carrier field's or off them. -/
theorem mem_or_off (cf : List Nat) (j : Nat) : (∃ c, ∃ hc : c < cf.length, cf[c] = j) ∨ j ∉ cf := by
  by_cases h : j ∈ cf
  · obtain ⟨c, hc, he⟩ := List.getElem_of_mem h
    exact Or.inl ⟨c, hc, he⟩
  · exact Or.inr h

/-- `plugF` depends on the handle only through its parts. -/
theorem plugF_parts {cf : List Nat} (hm : 1 < cf.length) (hn : cf.Nodup) (fs : List Val)
    {t t' : Val} (hp : ∀ c, c < cf.length → part cf c t = part cf c t') :
    plugF cf fs t = plugF cf fs t' := by
  refine List.ext_getElem? fun j => ?_
  rcases mem_or_off cf j with ⟨c, hc, rfl⟩ | hj
  · rw [plugF_at hm hn _ _ hc, plugF_at hm hn _ _ hc, hp c hc]
  · rw [plugF_off _ _ hj, plugF_off _ _ hj]

/-- Setting a carrier field sets the handle's component. -/
theorem plugF_set_car {cf : List Nat} (hm : 1 < cf.length) (hn : cf.Nodup) (fs : List Val)
    {us : List Val} (hl : us.length = cf.length) {c : Nat} (hc : c < cf.length) (v : Val) :
    (plugF cf fs (.tuple us)).set cf[c] v = plugF cf fs (.tuple (us.set c v)) := by
  refine List.ext_getElem? fun j => ?_
  rcases mem_or_off cf j with ⟨c', hc', rfl⟩ | hj
  · rw [plugF_at hm hn _ _ hc', part_multi hm]
    by_cases he : c' = c
    · subst he
      rw [List.getElem?_set_self', plugF_at hm hn _ _ hc']
      have : c' < us.length := hl ▸ hc'
      cases fs[cf[c']]? <;> simp [List.getD_eq_getElem?_getD, this]
    · have hne : cf[c] ≠ cf[c'] := fun h => he ((List.Nodup.getElem_inj hn).1 h).symm
      rw [List.getElem?_set_ne hne, plugF_at hm hn _ _ hc', part_multi hm]
      simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm he)]
  · have hne : cf[c] ≠ j := fun h => hj (h ▸ List.getElem_mem hc)
    rw [List.getElem?_set_ne hne, plugF_off _ _ hj, plugF_off _ _ hj]

/-- Setting a field off the carrier fields commutes with the handle. -/
theorem plugF_set_off {cf : List Nat} (hm : 1 < cf.length) (hn : cf.Nodup) (fs : List Val)
    (t : Val) {i : Nat} (hi : i ∉ cf) (y : Val) :
    (plugF cf fs t).set i y = plugF cf (fs.set i y) t := by
  refine List.ext_getElem? fun j => ?_
  rcases mem_or_off cf j with ⟨c', hc', rfl⟩ | hj
  · have hne : i ≠ cf[c'] := fun h => hi (h ▸ List.getElem_mem hc')
    rw [List.getElem?_set_ne hne, plugF_at hm hn _ _ hc', plugF_at hm hn _ _ hc',
      List.getElem?_set_ne hne]
  · rw [plugF_off _ _ hj]
    by_cases he : i = j
    · subst he; simp [List.getElem?_set_self', plugF_off _ _ hj]
    · rw [List.getElem?_set_ne he, List.getElem?_set_ne he, plugF_off _ _ hj]

/-! ### The yield of an update on several carrier fields -/

/-- The real run may fail where the placeholder's does not; where the real run succeeds, so
does the placeholder's, with related values. -/
def Sim {α : Type} (R : α → α → Prop) (ra pa : M α) : Prop :=
  match ra with
  | .error _ => True
  | .ok a => match pa with
    | .ok b => R a b
    | .error _ => False

theorem RelM.sim {α : Type} {R : α → α → Prop} {ra pa : M α} (h : RelM R ra pa) : Sim R ra pa := by
  cases ra <;> cases pa <;> first | exact h.elim | exact trivial | exact h

theorem Sim.bind {α β : Type} {R : α → α → Prop} {R' : β → β → Prop} {ra pa : M α}
    {f g : α → M β} (h : Sim R ra pa) (hf : ∀ a b, R a b → Sim R' (f a) (g b)) :
    Sim R' (ra >>= f) (pa >>= g) := by
  cases ra with
  | error e => trivial
  | ok a =>
    cases pa with
    | error e => exact h.elim
    | ok b => exact hf a b h

/-- Steps of the real run alone. -/
theorem Sim.left {α β : Type} {R' : β → β → Prop} {ra : M α} {f : α → M β} {pb : M β}
    (hf : ∀ a, ra = .ok a → Sim R' (f a) pb) : Sim R' (ra >>= f) pb := by
  cases ra with
  | error e => trivial
  | ok a => exact hf a rfl

theorem fitsF_multi {cf : List Nat} (hm : 1 < cf.length) (n : Nat) :
    fitsF cf n ↔ ∀ i ∈ cf, i < n := by
  match cf, hm with
  | _ :: _ :: _, _ => exact Iff.rfl

theorem hndAt_multi {cf : List Nat} (hm : 1 < cf.length) (c : Nat) (x : Source.Val Val Val)
    (m : Val) : hndAt cf c x m ↔ ∃ mh, x = .hnd mh ∧ part cf c mh = m := by
  match cf, hm with
  | _ :: _ :: _, _ => exact Iff.rfl

theorem Layout.carOf_some {L : Layout} {i c : Nat} (h : L.carOf i = some c) :
    ∃ hc : c < L.cf.length, L.cf[c] = i := by
  obtain ⟨hc, he, -⟩ := List.idxOf?_eq_some_iff.1 h
  exact ⟨hc, he⟩

theorem Layout.carOf_none {L : Layout} {i : Nat} (h : L.carOf i = none) : i ∉ L.cf :=
  List.idxOf?_eq_none_iff.1 h

theorem updatePath_field {T : TypeId} {fs : List Val} {i : Nat} {x : Val} (hx : fs[i]? = some x)
    (p : List PathV) (v : Val) : updatePath (.field i :: p) (.struct T fs) v =
      (updatePath p x v).map fun y => .struct T (fs.set i y) := by
  simp only [updatePath, setAt, hx]
  cases updatePath p x v <;> rfl

/-- A yield's state part-way through its updates, on a model with several carrier fields: the
placeholder state, and the real state with a handle whose part on a carrier field is the live
handle's `tl` once an update put it back (`done`), and the yielded state's handle's `t₀` before. -/
def Mid (cf : List Nat) (tl t₀ : Val) (done : List Nat) (cr cp : Val) : Prop :=
  ∃ T fs us, cp = .struct T fs ∧ fitsF cf fs.length ∧ us.length = cf.length ∧
    cr = .struct T (plugF cf fs (.tuple us)) ∧
    ∀ c (hc : c < us.length), us[c] = if c ∈ done then part cf c tl else part cf c t₀

/-- Putting the live handle's part back into carrier field `c`. -/
theorem Mid.put {cf : List Nat} (hm : 1 < cf.length) (hn : cf.Nodup) {tl t₀ : Val}
    {done : List Nat} {T : TypeId} {fs us : List Val} (hf : fitsF cf fs.length)
    (hl : us.length = cf.length)
    (hu : ∀ c (hc : c < us.length), us[c] = if c ∈ done then part cf c tl else part cf c t₀)
    {c : Nat} (hc : c < cf.length) :
    Mid cf tl t₀ (c :: done) (.struct T ((plugF cf fs (.tuple us)).set cf[c] (part cf c tl)))
      (.struct T fs) := by
  refine ⟨T, fs, us.set c (part cf c tl), rfl, hf, by simpa using hl, ?_, fun c' hc' => ?_⟩
  · rw [plugF_set_car hm hn fs hl hc]
  · simp only [List.getElem_set, List.mem_cons]
    by_cases he : c = c'
    · subst he; simp
    · have := hu c' (by simpa using hc')
      simp only [he, ite_false, Ne.symm he, false_or]
      exact this

/-- An update off the carrier fields, in both runs. -/
theorem updatePath_offM {cf : List Nat} (hm : 1 < cf.length) (hn : cf.Nodup) {tl t₀ : Val}
    {done : List Nat} {T : TypeId} {fs us : List Val} (hf : fitsF cf fs.length)
    (hl : us.length = cf.length)
    (hu : ∀ c (hc : c < us.length), us[c] = if c ∈ done then part cf c tl else part cf c t₀)
    {i : Nat} (hi : i ∉ cf) (pv : List PathV) (new : Val) :
    RelM (Mid cf tl t₀ done) (updatePath (.field i :: pv) (.struct T (plugF cf fs (.tuple us))) new)
      (updatePath (.field i :: pv) (.struct T fs) new) := by
  simp only [updatePath, setAt]
  rw [plugF_off _ _ hi]
  cases hf' : fs[i]? with
  | none => exact rfl
  | some x =>
    simp only []
    cases hu' : updatePath pv x new with
    | error e => exact rfl
    | ok y =>
      refine ⟨T, fs.set i y, us, rfl, by simpa using hf, hl, ?_, hu⟩
      show Val.struct T ((plugF cf fs (.tuple us)).set i y) = _
      rw [plugF_set_off hm hn _ _ hi]


section mups

theorem pathV_fk (n : Nat) (env' : SpockIR.Env) (i : Nat) (ke : Expr) :
    pathV n c fuel env' [.field i, .index ke] =
      (evalF n c fuel env' ke).map fun kv => [.field i, .index kv] := by
  simp only [pathV, List.mapM_cons, List.mapM_nil]
  cases evalF n c fuel env' ke <;> rfl

theorem curI_val (hm : L.multi = true) (hcur : CurOK L F k env) {tl : Val}
    (htl : env F.live = .hnd tl) (hloc : Loc L.cf env F.sh real ph) {cc : Nat} {v : Expr}
    (hv : CurI F cc v) (n : Nat) {a : Val} (ha : evalF (n + 1) c fuel real v = .ok a) :
    a = part L.cf cc tl := by
  obtain ⟨l, h, h₀, hk, hs, hc⟩ := hv
  obtain ⟨ty, rfl⟩ := exprKind_eq hk
  have hr := local_rel (c := c) hloc n fuel l ty
  rw [hs, ha] at hr
  cases hp : evalF (n + 1) c fuel ph (.mk (.local_ l) ty) with
  | error e => rw [hp] at hr; exact hr.elim
  | ok b =>
    rw [hp] at hr
    obtain ⟨mh, hmh, rfl⟩ := (hndAt_multi (Layout.multi_iff.1 hm) _ _ _).1 hr
    obtain ⟨-, -, m, m', hm1, hm2, hp'⟩ := (hcur hm).2 h cc hc
    rw [hmh] at hm1; cases hm1
    rw [htl] at hm2; cases hm2
    exact hp'

/-- Where the real run of a yield's update to a carrier field succeeds, the state keeps the
`Mid` relation, with the field put back. -/
theorem mup_car (hm : L.multi = true) (hn : L.cf.Nodup) (hcur : CurOK L F k env) {tl t₀ : Val}
    (htl : env F.live = .hnd tl) (ht0 : env h₀ = .hnd t₀) (hloc : Loc L.cf env F.sh real ph)
    (n : Nat) {d d' : List Nat} {u : List PathStep × Expr} (hu : MUp L S F h₀ d u d')
    {i : Nat} {rest : List PathStep} (hp : u.1 = .field i :: rest) (hi : (L.carOf i).isSome)
    {cr cp a : Val} (hmid : Mid L.cf tl t₀ d cr cp)
    (ha : upStep (n + 1) c fuel real u cr = .ok a) : Mid L.cf tl t₀ d' a cp := by
  have hm' := Layout.multi_iff.1 hm
  obtain ⟨T, fs, us, rfl, hf, hl, rfl, hus⟩ := hmid
  cases hu with
  | @whole i' cc v hci hnd hk hcv =>
    cases hp
    obtain ⟨hc, rfl⟩ := Layout.carOf_some hci
    have hpv : pathV (n + 1) c fuel real [PathStep.field L.cf[cc]] = .ok [PathV.field L.cf[cc]] := rfl
    simp only [upStep, hpv] at ha
    obtain ⟨val, hval, hup⟩ := M.bind_ok (m := evalF (n + 1) c fuel real v) ha
    rw [curI_val hm hcur htl hloc hcv n hval] at hup
    have hlt : L.cf[cc] < (plugF L.cf fs (.tuple us)).length := by
      rw [plugF_length]; exact (fitsF_multi hm' _).1 hf _ (List.getElem_mem hc)
    rw [updatePath_cf _ hlt] at hup
    cases hup
    exact Mid.put hm' hn hf hl hus hc
  | @key i' cc ke v kl hl' h av hci hnd hk hke hv hsl hsk hcur' =>
    cases hp
    obtain ⟨hc, rfl⟩ := Layout.carOf_some hci
    obtain ⟨tyk, rfl⟩ := exprKind_eq hke
    obtain ⟨tyv, rfl⟩ := exprKind_eq hv
    simp only [upStep] at ha
    obtain ⟨pv, hpv, ha⟩ := M.bind_ok ha
    obtain ⟨val, hval, hup⟩ := M.bind_ok ha
    -- the key
    have hrk := local_rel (c := c) hloc n fuel kl tyk
    rw [hsk] at hrk
    rw [pathV_fk] at hpv
    cases hkv : evalF (n + 1) c fuel real (.mk (.local_ kl) tyk) with
    | error e => rw [hkv] at hpv; cases hpv
    | ok kv =>
    rw [hkv] at hpv; cases hpv
    rw [hkv] at hrk
    cases hpk : evalF (n + 1) c fuel ph (.mk (.local_ kl) tyk) with
    | error e => rw [hpk] at hrk; exact hrk.elim
    | ok kw =>
    rw [hpk] at hrk
    obtain ⟨-, rest1, hav1⟩ := hrk
    -- the instance
    have hrv := local_rel (c := c) hloc n fuel hl' tyv
    rw [hsl, hval] at hrv
    cases hpv' : evalF (n + 1) c fuel ph (.mk (.local_ hl') tyv) with
    | error e => rw [hpv'] at hrv; exact hrv.elim
    | ok vw =>
    rw [hpv'] at hrv
    obtain ⟨m, kk, rest2, m', hm0, hav2, hupd, hnd'⟩ := hrv
    rw [hav1] at hav2; cases hav2
    rw [ht0] at hm0; cases hm0
    obtain ⟨mh, hmh, hpm⟩ := (hndAt_multi hm' _ _ _).1 hnd'
    obtain ⟨-, -, m1, m2, hm1, hm2, hp'⟩ := (hcur hm).2 h cc hcur'
    rw [hmh] at hm1; cases hm1
    rw [htl] at hm2; cases hm2
    -- the update
    have hlt : L.cf[cc] < fs.length := (fitsF_multi hm' _).1 hf _ (List.getElem_mem hc)
    have hx : (plugF L.cf fs (.tuple us))[L.cf[cc]]? = some (part L.cf cc t₀) := by
      rw [plugF_at hm' hn _ _ hc, List.getElem?_eq_getElem hlt]
      have := hus cc (hl ▸ hc)
      simp only [hnd, ite_false] at this
      simp [part_multi_get hm' (hl ▸ hc), this]
    rw [updatePath_field hx, hupd] at hup
    cases hup
    rw [← hpm, hp']
    exact Mid.put hm' hn hf hl hus hc
  | off hci _ _ =>
    cases hp
    rw [hci] at hi; cases hi

/-- An update off the carrier fields keeps the `Mid` relation. -/
theorem mup_off (hS : FnsOK c.prog L.cf S) (hm : L.multi = true) (hn : L.cf.Nodup) {tl t₀ : Val}
    (hloc : Loc L.cf env F.sh real ph) (n : Nat) {d : List Nat} {i : Nat} {rest : List PathStep}
    {v : Expr} (hi : L.carOf i = none)
    (hix : ∀ ix, PathStep.index ix ∈ rest → Clean L.cf S F.sh.view ix)
    (hv : Clean L.cf S F.sh.view v) {cr cp : Val} (hmid : Mid L.cf tl t₀ d cr cp) :
    RelM (Mid L.cf tl t₀ d) (upStep (n + 1) c fuel real (.field i :: rest, v) cr)
      (upStep (n + 1) c fuel ph (.field i :: rest, v) cp) := by
  obtain ⟨T, fs, us, rfl, hf, hl, rfl, hus⟩ := hmid
  have hveq : evalF (n + 1) c fuel real v = evalF (n + 1) c fuel ph v :=
    evalF_clean c L.cf S hS _ fuel hv hloc.agE
  have hpeq : pathV (n + 1) c fuel real (PathStep.field i :: rest) =
      pathV (n + 1) c fuel ph (PathStep.field i :: rest) := by
    refine mapM_congr_mem _ fun st hst => ?_
    cases st with
    | field i => rfl
    | component i => rfl
    | index k =>
      have hk : evalF (n + 1) c fuel real k = evalF (n + 1) c fuel ph k :=
        evalF_clean c L.cf S hS _ fuel (hix k (by simpa using hst)) hloc.agE
      simp only [hk]
  simp only [upStep, hveq, hpeq]
  cases hpv : pathV (n + 1) c fuel ph (PathStep.field i :: rest) with
  | error e => exact rfl
  | ok pv =>
    cases hvv : evalF (n + 1) c fuel ph v with
    | error e => exact rfl
    | ok new =>
      have hshape : ∃ pv', pv = PathV.field i :: pv' := by
        simp only [pathV, List.mapM_cons, bind, Except.bind, pure, Except.pure] at hpv
        split at hpv
        · cases hpv
        · cases hpv; exact ⟨_, rfl⟩
      obtain ⟨pv', rfl⟩ := hshape
      exact updatePath_offM (Layout.multi_iff.1 hm) hn hf hl hus (Layout.carOf_none hi) pv' new

/-- The updates of a yield on a model with several carrier fields: where the real run succeeds,
the placeholder's run of the updates off the carrier fields does too, in the `Mid` relation. -/
theorem mups_sim (hS : FnsOK c.prog L.cf S) (hm : L.multi = true) (hn : L.cf.Nodup)
    (hcur : CurOK L F k env) {tl t₀ : Val} (htl : env F.live = .hnd tl)
    (ht0 : env h₀ = .hnd t₀) (hloc : Loc L.cf env F.sh real ph) (n : Nat)
    {d ups d'} (hu : MUps L S F h₀ d ups d') :
    ∀ {cr cp : Val}, Mid L.cf tl t₀ d cr cp →
      Sim (Mid L.cf tl t₀ d') (upLoop (n + 1) c fuel real ups cr)
        (upLoop (n + 1) c fuel ph (offUps L ups) cp) := by
  induction hu with
  | nil => intro cr cp hmid; exact hmid
  | @cons d1 d2 d3 u us h1 _ ih =>
    intro cr cp hmid
    simp only [upLoop]
    cases h1 with
    | @whole i cc v hci hnd hk hcv =>
      have hoff : offUps L (([.field i], v) :: us) = offUps L us := by
        simp [offUps, hci]
      rw [hoff]
      exact Sim.left fun a ha =>
        ih (mup_car (S := S) hm hn hcur htl ht0 hloc n (.whole hci hnd hk hcv) rfl (by simp [hci]) hmid ha)
    | @key i cc ke v kl hl h av hci hnd hk hke hv hsl hsk hcur' =>
      have hoff : offUps L (([.field i, .index ke], v) :: us) = offUps L us := by
        simp [offUps, hci]
      rw [hoff]
      exact Sim.left fun a ha =>
        ih (mup_car (S := S) hm hn hcur htl ht0 hloc n (.key hci hnd hk hke hv hsl hsk hcur') rfl
          (by simp [hci]) hmid ha)
    | @off i rest v hci hix hv =>
      have hoff : offUps L ((.field i :: rest, v) :: us) = (.field i :: rest, v) :: offUps L us := by
        simp [offUps, hci]
      rw [hoff]
      simp only [upLoop]
      exact Sim.bind (mup_off hS hm hn hloc n hci hix hv hmid).sim fun a b hab => ih hab

/-- A yielded state: the placeholder state, and the real one with the handle `tl` in the carrier
fields. -/
def YRel (cf : List Nat) (tl : Val) (cr cp : Val) : Prop :=
  ∃ T fs, cp = .struct T fs ∧ fitsF cf fs.length ∧ cr = .struct T (plugF cf fs tl)

/-- Once every carrier field is put back or still current, the updates yield the live handle. -/
theorem Mid.fin {cf : List Nat} (hm : 1 < cf.length) (hn : cf.Nodup) {tl t₀ : Val}
    {done : List Nat} {cr cp : Val} (h : Mid cf tl t₀ done cr cp)
    (hc : ∀ c, c < cf.length → c ∉ done → part cf c t₀ = part cf c tl) : YRel cf tl cr cp := by
  obtain ⟨T, fs, us, rfl, hf, hl, rfl, hus⟩ := h
  refine ⟨T, fs, rfl, hf, ?_⟩
  rw [plugF_parts hm hn fs (t' := tl) fun c' hc' => ?_]
  rw [part_multi_get hm (hl ▸ hc'), hus c' (hl ▸ hc')]
  split
  · rfl
  · exact hc c' hc' ‹_›

/-- The state a `Mid` run starts from. -/
theorem Mid.start {cf : List Nat} (hm : 1 < cf.length) (hn : cf.Nodup) {tl t₀ : Val}
    {T : TypeId} {fs : List Val} (hf : fitsF cf fs.length) :
    Mid cf tl t₀ [] (.struct T (plugF cf fs t₀)) (.struct T fs) := by
  refine ⟨T, fs, (List.range cf.length).map (part cf · t₀), rfl, hf, by simp, ?_, fun c hc => ?_⟩
  · rw [plugF_parts hm hn fs fun c hc => ?_]
    rw [part_multi_get hm (by simpa using hc)]
    simp
  · simp

theorem current_of_since {F : Fr} {h : Var} {cs : List Nat} (hs : F.since h = some cs) {c : Nat}
    (hc : c ∉ cs) : F.current h c = true := by
  simp [Fr.current, hs, hc]

/-- The yield of an update on a model with several carrier fields: where the real run succeeds,
the placeholder's run of the updates off the carrier fields does too, with the live handle. -/
theorem myUpd_sim (hS : FnsOK c.prog L.cf S) (hn : L.cf.Nodup) (hm : L.multi = true)
    (hcur : CurOK L F k env) (hloc : Loc L.cf env F.sh real ph) {tl : Val}
    (htl : env F.live = .hnd tl) {s : LocalId} {ty ty' : TyId}
    {ups : List (List PathStep × Expr)} {h₀ : Var} {cs done : List Nat}
    (hs : F.sh.get s = .st h₀) (hsi : F.since h₀ = some cs) (hu : MUps L S F h₀ [] ups done)
    (hd : ∀ c ∈ cs, c ∈ done) :
    Sim (YRel L.cf tl) ((sem c fuel).eval real (.mk (.update (.mk (.local_ s) ty) ups) ty'))
      ((sem c fuel).eval ph (.mk (.update (.mk (.local_ s) ty) (offUps L ups)) ty')) := by
  have hm' := Layout.multi_iff.1 hm
  rw [sem_eval, sem_eval, evalF_update, evalF_update]
  have hl := local_rel (c := c) hloc (budget - 4 + 1) fuel s ty
  rw [hs] at hl
  refine Sim.bind hl.sim fun a b hab => ?_
  obtain ⟨t₀, T, fs, ht0, rfl, hf, rfl⟩ := hab
  have hsim := mups_sim (fuel := fuel) hS hm hn hcur htl ht0 hloc (budget - 4 + 1) hu
    (Mid.start hm' hn (tl := tl) (T := T) hf)
  cases hr : upLoop (budget - 4 + 1 + 1) c fuel real ups (.struct T (plugF L.cf fs t₀)) with
  | error e => trivial
  | ok a =>
    rw [hr] at hsim
    cases hp : upLoop (budget - 4 + 1 + 1) c fuel ph (offUps L ups) (.struct T fs) with
    | error e => rw [hp] at hsim; exact hsim.elim
    | ok b =>
      rw [hp] at hsim
      refine Mid.fin hm' hn hsim fun c' hc' hnd => ?_
      have hcs : c' ∉ cs := fun h => hnd (hd c' h)
      obtain ⟨-, -, m, m', hm1, hm2, hp'⟩ := (hcur hm).2 h₀ c' (current_of_since hsi hcs)
      rw [ht0] at hm1; cases hm1
      rw [htl] at hm2; cases hm2
      exact hp'

variable (ob : Val → Val)

/-- A yield term `x ← e'; return (x, hh)` on a model with several carrier fields, forward: a real
successor is a good outcome. -/
theorem yterm_fwd {fr hh x : Var} {e e' : Expr} {tl s' : Val}
    (hfr : env fr = .data (encEnv ph)) (hhe : env hh = .hnd tl) (hhx : hh ≠ x)
    (ht : TupOK L.cf tl)
    (hsim : Sim (YRel L.cf tl) ((sem c fuel).eval real e) ((sem c fuel).eval ph e'))
    (hev : (sem c fuel).eval real e = .ok s') :
    ∃ log o, SEval (hd (L.den c fuel)) ob
      ((ITm.act x (.val e') [fr] (.ret x hh)).toTm (L.den c fuel)) env () log o ∧ Good L o s' := by
  rw [hev] at hsim
  cases hp : (sem c fuel).eval ph e' with
  | error er => rw [hp] at hsim; exact hsim.elim
  | ok d =>
    rw [hp] at hsim
    obtain ⟨T, fs, rfl, hf, rfl⟩ := hsim
    refine ⟨[], _, ?_, ⟨T, fs, tl, rfl, hf, rfl, ht⟩⟩
    simp only [ITm.toTm]
    refine SEval.actOk (d := .struct T fs) (s' := ()) ?_ ?_
    · rw [obs1 hfr, run_val]; exact run_liftM_ok.2 hp
    · have := SEval.ret (hd := hd (L.den c fuel)) (ob := ob) (x := x) (h := hh)
        (env := upd env x (.data (.struct T fs))) (s := ()) (t := tl)
        (by rw [Source.upd_other _ _ hhx]; exact hhe)
      rw [Source.upd_same] at this
      exact this

/-- A yield term `x ← e'; return (x, hh)` on a model with several carrier fields, backward: an
outcome of the term is a real error or a good outcome of a real successor. -/
theorem yterm_bwd {fr hh x : Var} {e e' : Expr} {tl : Val}
    (hfr : env fr = .data (encEnv ph)) (hhe : env hh = .hnd tl) (hhx : hh ≠ x)
    (ht : TupOK L.cf tl)
    (hsim : Sim (YRel L.cf tl) ((sem c fuel).eval real e) ((sem c fuel).eval ph e'))
    {log : List (Event OpE)} {o : Out Unit Err (Val × Val)}
    (hs : SEval (hd (L.den c fuel)) ob
      ((ITm.act x (.val e') [fr] (.ret x hh)).toTm (L.den c fuel)) env () log o) :
    (∃ er, (sem c fuel).eval real e = .error er) ∨
      ∃ s', Good L o s' ∧ (sem c fuel).eval real e = .ok s' := by
  simp only [ITm.toTm] at hs
  cases hre : (sem c fuel).eval real e with
  | error er => exact Or.inl ⟨er, rfl⟩
  | ok v =>
  rw [hre] at hsim
  rcases seval_act_iff.1 hs with ⟨d, ha, hk⟩ | ⟨er, ha, -, rfl⟩
  · rw [obs1 hfr, run_val] at ha
    have hp : (sem c fuel).eval ph e' = .ok d := run_liftM_ok.1 ha
    rw [hp] at hsim
    obtain ⟨T, fs, rfl, hf, rfl⟩ := hsim
    obtain ⟨t1, hh1, rfl⟩ := seval_ret_inv hk
    rw [Source.upd_other _ _ hhx, hhe] at hh1
    cases hh1
    refine Or.inr ⟨_, ⟨T, fs, tl, ?_, hf, rfl, ht⟩, rfl⟩
    rw [Source.upd_same]
    rfl
  · rw [obs1 hfr, run_val] at ha
    have hp : (sem c fuel).eval ph e' = .error er := run_liftM_err.1 ha
    rw [hp] at hsim
    exact hsim.elim

end mups


/-- A state local related by its shape, with the live handle. -/
theorem yrel_of_st {cf : List Nat} {env : CEnv} {h : Var} {tl : Val} {ra pa : M Val}
    (hr : RelM (RelV cf env (.st h)) ra pa) (he : env h = .hnd tl) : Sim (YRel cf tl) ra pa := by
  cases ra with
  | error e => trivial
  | ok a =>
    cases pa with
    | error e => exact hr.elim
    | ok b =>
      obtain ⟨t, T, fs, ht, rfl, hf, rfl⟩ := hr
      rw [he] at ht; cases ht
      exact ⟨T, fs, rfl, hf, rfl⟩

/-- The yield of a state local on a model with several carrier fields. -/
theorem myLoc_sim (hm : L.multi = true) (hI : Inv L F k real ph env) {s : LocalId} {h : Var}
    {ty : TyId} (hs : F.sh.get s = .st h) (hl : h = F.live) :
    ∃ xs, env h = .hnd (.tuple xs) ∧ xs.length = L.cf.length ∧
      Sim (YRel L.cf (.tuple xs)) ((sem c fuel).eval real (.mk (.local_ s) ty))
        ((sem c fuel).eval ph (.mk (.local_ s) ty)) := by
  obtain ⟨xs, hxs, hlen⟩ := (hI.cur hm).1
  rw [← hl] at hxs
  refine ⟨xs, hxs, hlen, ?_⟩
  have := local_rel (c := c) hI.loc (budget - 4 + 2) fuel s ty
  rw [hs] at this
  exact yrel_of_st this hxs

/-- The live handle on a model with several carrier fields: a tuple, below `k`. -/
theorem Inv.liveTup (hm : L.multi = true) (hI : Inv L F k real ph env) :
    ∃ xs, env F.live = .hnd (.tuple xs) ∧ xs.length = L.cf.length ∧ F.live < k :=
  let ⟨xs, h1, h2⟩ := (hI.cur hm).1
  ⟨xs, h1, h2, ((hI.cur hm).2 F.live 0 (F.current_live 0)).1⟩

/-! ## Operations on a model with several carrier fields -/

theorem stepsSince_append (h : Var) (a b : Var) (c : Nat) :
    ∀ st : List (Var × Var × Nat), stepsSince h (st ++ [(a, b, c)]) =
      match stepsSince h st with
      | some cs => some (cs ++ [c])
      | none => if a == h then some [c] else none
  | [] => by simp [stepsSince]
  | (a', b', c') :: rest => by
    simp only [List.cons_append, stepsSince]
    split
    · simp [List.map_append]
    · exact stepsSince_append h a b c rest

/-- After an operation on carrier field `c` from the live handle to `h'`, a handle current for
`c''` is `h'`, or was current for `c''` before and `c'' ≠ c`. -/
theorem Fr.current_step (F : Fr) (sh' : Shapes) (h' : Var) (c : Nat) {hh : Var} {c'' : Nat}
    (hc : ({ F with sh := sh', live := h', steps := F.steps ++ [(F.live, h', c)] } : Fr).current
      hh c'' = true) : hh = h' ∨ (F.current hh c'' = true ∧ c'' ≠ c) := by
  by_cases e : hh = h'
  · exact Or.inl e
  right
  simp only [Fr.current, Fr.since, beq_iff_eq, e, ite_false, stepsSince_append] at hc
  by_cases el : hh = F.live
  · subst el
    have hcur : F.current F.live c'' = true := F.current_live c''
    refine ⟨hcur, ?_⟩
    revert hc
    cases stepsSince F.live F.steps <;> simp (config := { contextual := true })
  · simp only [Fr.current, Fr.since, beq_iff_eq, el, ite_false]
    revert hc
    cases stepsSince hh F.steps with
    | none => simp [Ne.symm el]
    | some cs => simp (config := { contextual := true })


theorem part_set_ne {cf : List Nat} (hm : 1 < cf.length) {xs : List Val} {c c' : Nat}
    (hne : c' ≠ c) (v : Val) : part cf c' (.tuple (xs.set c v)) = part cf c' (.tuple xs) := by
  rw [part_multi hm, part_multi hm]
  simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hne)]


/-- An operation on carrier field `c` from the live handle, whose new handle `h'` is the live
handle with component `c` replaced, keeps `CurOK`. -/
theorem CurOK.step {env : CEnv} (hcur : CurOK L F k env) (hm : L.multi = true) {xs : List Val}
    (hlv : env F.live = .hnd (.tuple xs)) {c : Nat} {mq : Val} {h' : Var}
    (hh' : env h' = .hnd (.tuple (xs.set c mq))) {kk : Nat} (hkk : k ≤ kk) (h'kk : h' < kk)
    (hfr : h' ≠ F.fr) (sh' : Shapes) :
    CurOK L { F with sh := sh', live := h', steps := F.steps ++ [(F.live, h', c)] } kk env :=
  fun _ => by
  obtain ⟨⟨xs0, hx0, hlen⟩, hold⟩ := hcur hm
  rw [hlv] at hx0; cases hx0
  refine ⟨⟨xs.set c mq, hh', by simpa using hlen⟩, fun hh c'' hc => ?_⟩
  rcases Fr.current_step F sh' h' c hc with rfl | ⟨hc', hne⟩
  · exact ⟨h'kk, hfr, _, _, hh', hh', rfl⟩
  · obtain ⟨hlt, hne', m, m', e1, e2, hp⟩ := hold hh c'' hc'
    rw [hlv] at e2; cases e2
    refine ⟨Nat.lt_of_lt_of_le hlt hkk, hne', m, _, e1, hh', ?_⟩
    rw [hp, part_set_ne (Layout.multi_iff.1 hm) hne]


/-- An operation at a path of the handle runs the handler action on the part at that path. -/
theorem hd_callP {c : Ctx} {fuel : Nat} {n : OpName} {a : ActionId}
    (h : L.impl n = some a) (pc : PathV) (q : List PathV) (vs : List Val) :
    (hd (L.den c fuel)) Val (OpE.call n (pc :: q) vs) = opAt (L.den c fuel) a (pc :: q) vs := by
  simp [hd, Layout.den, h]

theorem opAt_comp (K : Den) {o : ActionId} {c : Nat} {q : List PathV} {args : List Val}
    {xs : List Val} (hc : c < xs.length) {r m' : Val} :
    (opAt K o (.component c :: q) args).Run (.tuple xs) (.ok r m') ↔
      ∃ t t' mq, readPath q xs[c] = .ok t ∧ (opProg K o args).Run t (.ok r t') ∧
        updatePath q xs[c] t' = .ok mq ∧ m' = .tuple (xs.set c mq) := by
  rw [opAtP_ok, readPath_comp hc]
  constructor
  · rintro ⟨t, t', h1, h2, h3⟩
    rw [updatePath_comp hc] at h3
    cases hu : updatePath q xs[c] t' with
    | error e => rw [hu] at h3; cases h3
    | ok mq => rw [hu] at h3; cases h3; exact ⟨t, t', mq, h1, h2, hu, rfl⟩
  · rintro ⟨t, t', mq, h1, h2, h3, rfl⟩
    refine ⟨t, t', h1, h2, ?_⟩
    rw [updatePath_comp hc, h3]; rfl

theorem opAt_comp_err (K : Den) {o : ActionId} {c : Nat} {q : List PathV} {args : List Val}
    {xs : List Val} (hc : c < xs.length) {s : Val} {e : Err}
    (h : (opAt K o (.component c :: q) args).Run (.tuple xs) (.err e s)) :
    readPath q xs[c] = .error e ∨ (∃ t s', readPath q xs[c] = .ok t ∧ (opProg K o args).Run t (.err e s')) ∨
      ∃ t r t', readPath q xs[c] = .ok t ∧ (opProg K o args).Run t (.ok r t') ∧
        updatePath q xs[c] t' = .error e := by
  rcases opAtP_err K h with h1 | ⟨t, s', h1, h2⟩ | ⟨t, r, t', h1, h2, h3⟩
  · rw [readPath_comp hc] at h1; exact Or.inl h1
  · rw [readPath_comp hc] at h1; exact Or.inr (Or.inl ⟨t, s', h1, h2⟩)
  · rw [readPath_comp hc] at h1
    rw [updatePath_comp hc] at h3
    refine Or.inr (Or.inr ⟨t, r, t', h1, h2, ?_⟩)
    cases hu : updatePath q xs[c] t' with
    | error e' => rw [hu] at h3; cases h3; rfl
    | ok mq => rw [hu] at h3; cases h3

/-- Where a part at the path of an operation can be read, one can be put back. -/
theorem upd_exists {q : List PathV} (hq : q = [] ∨ ∃ kv, q = [.index kv]) {b t : Val}
    (hr : readPath q b = .ok t) (t' : Val) : ∃ mq, updatePath q b t' = .ok mq := by
  rcases hq with rfl | ⟨kv, rfl⟩
  · exact ⟨t', rfl⟩
  · rw [readPath_index] at hr
    exact idxV_put hr t'


section core

/-- A handle current for `c` has the live handle's part `c`. -/
theorem cur_part (hm : L.multi = true) (hI : Inv L F k real ph env) {xs : List Val}
    (hlv : env F.live = .hnd (.tuple xs)) {cc : Nat} (hcc : cc < xs.length) {hh : Var}
    (hc : F.current hh cc = true) {m : Val} (he : env hh = .hnd m) : part L.cf cc m = xs[cc] := by
  obtain ⟨-, -, m1, m2, e1, e2, hp⟩ := (hI.cur hm).2 hh cc hc
  rw [he] at e1; cases e1
  rw [hlv] at e2; cases e2
  rw [hp, part_multi_get (Layout.multi_iff.1 hm) hcc]

/-- The receiver of an operation on carrier field `c` of a state: the live handle's part `c`. -/
theorem mrecv_st (hn : L.cf.Nodup) (hm : L.multi = true) (hI : Inv L F k real ph env) {xs : List Val}
    (hlv : env F.live = .hnd (.tuple xs)) (hlen : xs.length = L.cf.length) {s : LocalId}
    {ty ty' : TyId} {i cc : Nat} {h : Var} (hci : L.carOf i = some cc) (hs : F.sh.get s = .st h)
    (hcur : F.current h cc = true) (n : Nat) {tr : Val}
    (he : evalF (n + 2) c fuel real (.mk (.field (.mk (.local_ s) ty) i) ty') = .ok tr) :
    ∃ hcc : cc < xs.length, tr = xs[cc] ∧ ∃ t, env h = .hnd t ∧ part L.cf cc t = xs[cc] := by
  have hm' := Layout.multi_iff.1 hm
  obtain ⟨hc, rfl⟩ := Layout.carOf_some hci
  have hcc : cc < xs.length := hlen ▸ hc
  simp only [evalF] at he
  rcases hI.loc.get s with ⟨h1, _⟩ | ⟨v, w, h1, _, hrs⟩
  · rw [h1] at he; cases he
  rw [h1] at he
  rw [hs] at hrs
  obtain ⟨t, T, fs, hht, rfl, hf, rfl⟩ := hrs
  have hlt : L.cf[cc] < fs.length := (fitsF_multi hm' _).1 hf _ (List.getElem_mem hc)
  have hx : (plugF L.cf fs t)[L.cf[cc]]? = some (part L.cf cc t) := by
    rw [plugF_at hm' hn _ _ hc, List.getElem?_eq_getElem hlt]; rfl
  simp only [bind, Except.bind, pure, Except.pure, hx] at he
  cases he
  exact ⟨hcc, cur_part hm hI hlv hcc hcur hht, t, hht, cur_part hm hI hlv hcc hcur hht⟩

theorem evalF_index (n : Nat) (env' : SpockIR.Env) (b ke : Expr) (ty : TyId) :
    evalF (n + 1) c fuel env' (.mk (.index b ke) ty) =
      (do let bv ← evalF n c fuel env' b; let kv ← evalF n c fuel env' ke; idxV bv kv) := by
  simp only [evalF]
  refine bind_congr_right _ fun bv => bind_congr_right _ fun kv => ?_
  cases bv <;> rfl

/-- The receiver of an operation at a key of a per-key carrier field `c` of a state: the entry
at the key of the live handle's part `c`. -/
theorem mrecv_stK (hn : L.cf.Nodup) (hm : L.multi = true) (hI : Inv L F k real ph env)
    {xs : List Val} (hlv : env F.live = .hnd (.tuple xs)) (hlen : xs.length = L.cf.length)
    {s kl : LocalId} {ty ty' tyr : TyId} {i cc : Nat} {h : Var} {ke : Expr}
    (hci : L.carOf i = some cc) (hs : F.sh.get s = .st h) (hke : exprKind ke = .local_ kl)
    (hkd : (F.sh.get kl).view = .data) (hcur : F.current h cc = true) (n : Nat) {tr : Val}
    (he : evalF (n + 3) c fuel real
      (.mk (.index (.mk (.field (.mk (.local_ s) ty) i) ty') ke) tyr) = .ok tr) :
    ∃ hcc : cc < xs.length, ∃ kv, real[kl]? = some kv ∧ ph[kl]? = some kv ∧
      idxV xs[cc] kv = .ok tr ∧ ∃ t, env h = .hnd t ∧ part L.cf cc t = xs[cc] := by
  obtain ⟨tyk, rfl⟩ := exprKind_eq hke
  rw [evalF_index] at he
  obtain ⟨bv, hbv, he⟩ := M.bind_ok he
  obtain ⟨kv, hkv, he⟩ := M.bind_ok he
  obtain ⟨hcc, rfl, t, ht, hpt⟩ := mrecv_st hn hm hI hlv hlen hci hs hcur n hbv
  simp only [evalF] at hkv
  rcases hI.loc.get kl with ⟨h1, _⟩ | ⟨v, w, h1, h2, hrk⟩
  · rw [h1] at hkv; cases hkv
  rw [h1] at hkv
  cases hkv
  have hvw := RelV.eq_of_view hrk hkd
  subst hvw
  exact ⟨hcc, _, h1, h2, he, t, ht, hpt⟩


/-- The receiver of an operation on an instance current for carrier field `c`: the live
handle's part `c`. -/
theorem mrecv_inst0 (hm : L.multi = true) (hI : Inv L F k real ph env)
    {xs : List Val} (hlv : env F.live = .hnd (.tuple xs)) (hlen : xs.length = L.cf.length)
    {l : LocalId} {ty : TyId} {h h₀ : Var} {cc : Nat}
    (hs : F.sh.get l = .inst h h₀ cc none) (hc : cc < L.cf.length) (hcur : F.current h cc = true)
    (n : Nat) {tr : Val} (he : evalF (n + 1) c fuel real (.mk (.local_ l) ty) = .ok tr) :
    ∃ hcc : cc < xs.length, tr = xs[cc] := by
  have hm' := Layout.multi_iff.1 hm
  have hcc : cc < xs.length := hlen ▸ hc
  simp only [evalF] at he
  rcases hI.loc.get l with ⟨h1, _⟩ | ⟨v, w, h1, _, hrl⟩
  · rw [h1] at he; cases he
  rw [h1] at he
  cases he
  rw [hs] at hrl
  obtain ⟨mh, hmh, rfl⟩ := (hndAt_multi hm' _ _ _).1 hrl
  exact ⟨hcc, cur_part hm hI hlv hcc hcur hmh⟩

/-- The receiver of an operation on an instance at a key current for carrier field `c`: the
entry at the key, which put back into `h₀`'s part `c` gives the live handle's part `c`. -/
theorem mrecv_instK (hm : L.multi = true) (hI : Inv L F k real ph env)
    {xs : List Val} (hlv : env F.live = .hnd (.tuple xs)) (hlen : xs.length = L.cf.length)
    {l : LocalId} {ty : TyId} {h h₀ av₀ : Var} {cc : Nat}
    (hs : F.sh.get l = .inst h h₀ cc (some av₀)) (hc : cc < L.cf.length)
    (hcur : F.current h cc = true) (n : Nat) {tr : Val}
    (he : evalF (n + 1) c fuel real (.mk (.local_ l) ty) = .ok tr) :
    ∃ hcc : cc < xs.length, ∃ m kv rest, env h₀ = .hnd m ∧ env av₀ = .data (.seq (kv :: rest)) ∧
      updatePath [.index kv] (part L.cf cc m) tr = .ok xs[cc] := by
  have hm' := Layout.multi_iff.1 hm
  have hcc : cc < xs.length := hlen ▸ hc
  simp only [evalF] at he
  rcases hI.loc.get l with ⟨h1, _⟩ | ⟨v, w, h1, _, hrl⟩
  · rw [h1] at he; cases he
  rw [h1] at he
  cases he
  rw [hs] at hrl
  obtain ⟨m, kv, rest, m', hm0, hav, hup, hnd⟩ := hrl
  obtain ⟨mh, hmh, rfl⟩ := (hndAt_multi hm' _ _ _).1 hnd
  refine ⟨hcc, m, kv, rest, hm0, hav, ?_⟩
  rw [hup, cur_part hm hI hlv hcc hcur hmh]

/-- How an operation's new handle relates to the part it ran on: the part itself, or, at a key
`av` holds, the part of `X`'s handle with the entry at the key put back. -/
def AvRel (cf : List Nat) (env : CEnv) (X : Var) (cc : Nat) : Option Var → Val → Val → Prop
  | none, t', mq => mq = t'
  | some av, t', mq => ∃ m kv rest, env X = .hnd m ∧ env av = .data (.seq (kv :: rest)) ∧
      updatePath [.index kv] (part cf cc m) t' = .ok mq

theorem opShape_rel {cf : List Nat} (hm : 1 < cf.length) {env' : CEnv} (res : Bool) {h' X : Var}
    {cc : Nat} {avo : Option Var} {t' r mq : Val} {xs : List Val} (hc : cc < xs.length)
    (hh' : env' h' = .hnd (.tuple (xs.set cc mq))) (hav : AvRel cf env' X cc avo t' mq) :
    RelV cf env' (opShape res h' X cc avo) (if res then .tuple [t', r] else t')
      ((if res then Wrap.pair else Wrap.hnd).apply r) := by
  have hpart : hndAt cf cc (env' h') mq :=
    (hndAt_multi hm _ _ _).2 ⟨_, hh', by rw [part_multi_get hm (by simpa using hc)]; simp⟩
  cases avo with
  | none =>
    have hq : mq = t' := hav
    subst hq
    cases res
    · exact hpart
    · exact ⟨mq, r, P, rfl, rfl, hpart⟩
  | some av =>
    obtain ⟨m, kv, rest, hX, hav', hup⟩ := hav
    cases res
    · exact ⟨m, kv, rest, mq, hX, hav', hup, hpart⟩
    · exact ⟨t', r, P, m, kv, rest, mq, rfl, rfl, hX, hav', hup, hpart⟩

/-- Binding an operation's result on carrier field `c`: the new handle `h'` is the live
handle with component `c` replaced, and becomes live. -/
theorem Inv.opPut (h : Inv L F kk real ph env) (hm : L.multi = true) (l : LocalId) {shp : Shape}
    {v w : Val} (hv : RelV L.cf env shp v w) (hs : ∀ hh, hh ∈ hvar shp → hh < kk ∧ hh ≠ F.fr)
    {xs : List Val} {cc : Nat} {mq : Val} {h' : Var} (hlv : env F.live = .hnd (.tuple xs))
    (hh' : env h' = .hnd (.tuple (xs.set cc mq))) (h'kk : h' < kk) (hfr : h' ≠ F.fr) :
    Inv L { F with sh := F.sh.set l shp, live := h', steps := F.steps ++ [(F.live, h', cc)] } kk
      (real.put l v) (ph.put l w) (upd env F.fr (.data (encEnv (ph.put l w)))) :=
  let h2 := h.put l hv hs
  have hlf : F.live ≠ F.fr := ((h.cur hm).2 F.live 0 (F.current_live 0)).2.1
  ⟨h2.ct, h2.ok, h2.loc, h2.hd, h2.fr,
    CurOK.step (h.cur.frame _) hm (by rw [Source.upd_other _ _ hlf]; exact hlv)
      (by rw [Source.upd_other _ _ hfr]; exact hh') (Nat.le_refl _) h'kk hfr _⟩

/-- The environment after an operation's arguments `av`, its new handle `h'` and its result
`x`, all fresh. -/
theorem Inv.opEnv (hI : Inv L F k real ph env) {av h' x : Var} {kk : Nat} (hav : k ≤ av)
    (hh' : av < h') (hx : h' < x) (hkk : x < kk) (d M r : Val) :
    Inv L F kk real ph (upd (upd (upd env av (.data d)) h' (.hnd M)) x (.data r)) ∧ (upd (upd (upd env av (.data d)) h' (.hnd M)) x (.data r)) av = .data d ∧ (upd (upd (upd env av (.data d)) h' (.hnd M)) x (.data r)) h' = .hnd M ∧
      (∀ y, y < k → (upd (upd (upd env av (.data d)) h' (.hnd M)) x (.data r)) y = env y) := by
  have hkh' : k ≤ h' := Nat.le_of_lt (Nat.lt_of_le_of_lt hav hh')
  have hkx : k ≤ x := Nat.le_of_lt (Nat.lt_of_le_of_lt hkh' hx)
  refine ⟨(((hI.fresh hav _).fresh hkh' _).fresh hkx _).mono (Nat.le_of_lt (Nat.lt_of_le_of_lt hkx hkk)),
    ?_, ?_, fun y hy => ?_⟩
  · rw [Source.upd_other _ _ (Nat.ne_of_gt (Nat.lt_trans hh' hx)).symm,
      Source.upd_other _ _ (Nat.ne_of_gt hh').symm, Source.upd_same]
  · rw [Source.upd_other _ _ (Nat.ne_of_gt hx).symm, Source.upd_same]
  · rw [Source.upd_other _ _ (ne_of_lt_le hy hkx), Source.upd_other _ _ (ne_of_lt_le hy hkh'),
      Source.upd_other _ _ (ne_of_lt_le hy hav)]

theorem opArgs_seq (vs : List Val) : opArgs [.seq vs] = vs := by simp [opArgs, arg0]

variable (ob : Val → Val)

/-- An operation on a model with several carrier fields, from the receiver's form (`MRecv`),
where the IR evaluates its arguments: what the term's arguments compute, the path the operation
runs at, the part it reads, and the invariant after it. -/
theorem mop_core (hS : FnsOK c.prog L.cf S) (hn : L.cf.Nodup) (hm : L.multi = true)
    (hI : Inv L F k real ph env) {recv : Expr} {rest : List Expr} {cc : Nat} {h : Var}
    {how : MHow} (hr : MRecv L F recv cc h how) (hclean : ∀ e ∈ rest, Clean L.cf S F.sh.view e)
    {vals : List Val} (hv : (sem c fuel).evals real (recv :: rest) = .ok vals) :
    ∃ tr vs d xs q, ∃ hcc : cc < xs.length, vals = tr :: vs ∧
      ADesc.run (L.den c fuel) (mDesc rest how) (Source.obsArgs ob env (F.fr :: mExtra how)) =
        liftM (.ok d) ∧
      (∀ nm, opCmd nm { pre := L.pre cc, keyed := mKeyed how } [d] =
        OpE.call nm (.component cc :: q) vs) ∧
      env F.live = .hnd (.tuple xs) ∧ readPath q xs[cc] = .ok tr ∧
      (q = [] ∨ ∃ kv, q = [.index kv]) ∧
      ∀ (l : LocalId) (res : Bool) (av h' x : Var) (kk : Nat) (t' r mq : Val),
        k ≤ av → av < h' → h' < x → x < kk → updatePath q xs[cc] t' = .ok mq →
        Inv L { F with sh := mShapes F l res h' cc h av how, live := h',
                       steps := F.steps ++ [(F.live, h', cc)] } kk
          (real.put l (if res then .tuple [t', r] else t'))
          (ph.put l ((if res then Wrap.pair else Wrap.hnd).apply r))
          (upd (upd (upd (upd env av (.data d)) h' (.hnd (.tuple (xs.set cc mq)))) x (.data r))
            F.fr (.data (encEnv (ph.put l ((if res then Wrap.pair else Wrap.hnd).apply r))))) := by
  have hm' := Layout.multi_iff.1 hm
  obtain ⟨xs, hlv, hlen, hlk⟩ := hI.liveTup hm
  have hlfr : F.live ≠ F.fr := ((hI.cur hm).2 F.live 0 (F.current_live 0)).2.1
  rw [sem_evals, evalsF_cons] at hv
  obtain ⟨tr, htr, hv⟩ := M.bind_ok hv
  obtain ⟨vs, hvs, hv⟩ := M.bind_ok hv
  cases hv
  have hvs' : (sem c fuel).evals ph rest = .ok vs := by
    rw [sem_evals, ← evalsF_clean c L.cf S hS _ fuel hclean hI.loc.agE]; exact hvs
  have hpre : L.pre cc = [.component cc] := by simp [Layout.pre, hm]
  have hfrk := hI.ok.1
  cases hr with
  | st he hci hnk hs hcur =>
    obtain ⟨ty', rfl⟩ := exprKind_eq he
    obtain ⟨hcc, rfl, -⟩ := mrecv_st hn hm hI hlv hlen hci hs hcur _ htr
    refine ⟨_, vs, .seq vs, xs, [], hcc, rfl, ?_, fun nm => ?_, hlv, rfl, Or.inl rfl, ?_⟩
    · show ADesc.run _ (.args rest) (Source.obsArgs ob env [F.fr]) = _
      rw [obs1 hI.fr, run_args]
      show liftM ((sem c fuel).evals ph rest >>= fun vs => pure (Val.seq vs)) = _
      rw [hvs']; rfl
    · simp [opCmd, mKeyed, hpre, opArgs_seq]
    · intro l res av h' x kk t' r mq hav hh' hx hkk hup
      cases hup
      obtain ⟨hI2, -, he2, hold⟩ := hI.opEnv hav hh' hx hkk (.seq vs) (.tuple (xs.set cc t')) r
      exact hI2.opPut hm l (opShape_rel hm' res (X := F.live) (avo := none) hcc he2 rfl)
        (fun hh hhv => by
          simp only [opShape] at hhv
          cases res <;> simp [hvar] at hhv <;> rcases hhv with rfl | rfl <;>
            first
            | exact ⟨Nat.lt_trans hx hkk, (ne_of_lt_le hfrk (Nat.le_of_lt (Nat.lt_of_le_of_lt hav hh'))).symm⟩
            | exact ⟨Nat.lt_of_lt_of_le hlk (Nat.le_of_lt (Nat.lt_of_le_of_lt hav (Nat.lt_trans hh' (Nat.lt_trans hx hkk)))), hlfr⟩)
        (by rw [hold _ hlk]; exact hlv) he2 (Nat.lt_trans hx hkk)
        (ne_of_lt_le hfrk (Nat.le_of_lt (Nat.lt_of_le_of_lt hav hh'))).symm
  | stK he hci hnk hs hke hkd hcur =>
    obtain ⟨tyr, rfl⟩ := exprKind_eq he
    obtain ⟨tyk, rfl⟩ := exprKind_eq hke
    rename_i _ kl
    obtain ⟨hcc, kv, hkl, hkp, hidx, t, ht, hpt⟩ :=
      mrecv_stK hn hm hI hlv hlen hci hs hke hkd hcur (budget - 5) htr
    have hkeph : evalF (budget - 4 + 2) c fuel ph (.mk (.local_ kl) tyk) = .ok kv := by
      simp only [evalF, hkp]; rfl
    have hhk := hI.ok.2 _ h (by rw [hs]; simp [hvar])
    refine ⟨_, vs, .seq (kv :: vs), xs, [.index kv], hcc, rfl, ?_, fun nm => ?_, hlv,
      by rw [readPath_index]; exact hidx, Or.inr ⟨kv, rfl⟩, ?_⟩
    · show ADesc.run _ (.args (_ :: rest)) (Source.obsArgs ob env [F.fr]) = _
      rw [obs1 hI.fr, run_args]
      show liftM ((sem c fuel).evals ph (_ :: rest) >>= fun vs => pure (Val.seq vs)) = _
      rw [sem_evals, evalsF_cons, hkeph, ← sem_evals, hvs']; rfl
    · simp [opCmd, mKeyed, hpre, opArgs_seq]
    · intro l res av h' x kk t' r mq hav hh' hx hkk hup
      obtain ⟨hI2, hav2, he2, hold⟩ :=
        hI.opEnv hav hh' hx hkk (.seq (kv :: vs)) (.tuple (xs.set cc mq)) r
      have hakk : av < kk := Nat.lt_trans hh' (Nat.lt_trans hx hkk)
      have hh'kk : h' < kk := Nat.lt_trans hx hkk
      have hh'fr : h' ≠ F.fr := (ne_of_lt_le hfrk (Nat.le_of_lt (Nat.lt_of_le_of_lt hav hh'))).symm
      have hIk := hI2.key _ ⟨hakk, (ne_of_lt_le hfrk hav).symm⟩ hkd
        (fun v hv => by rw [hkl] at hv; cases hv; exact ⟨vs, hav2⟩)
      exact hIk.opPut hm _ (opShape_rel hm' res (X := h) (avo := some av) hcc he2
          ⟨t, kv, vs, by rw [hold _ hhk.1]; exact ht, hav2, by rw [hpt]; exact hup⟩)
        (fun hh hhv => by
          simp only [opShape] at hhv
          cases res <;> simp [hvar] at hhv <;> rcases hhv with rfl | rfl | rfl <;>
            first
            | exact ⟨hh'kk, hh'fr⟩
            | exact ⟨hakk, (ne_of_lt_le hfrk hav).symm⟩
            | exact ⟨Nat.lt_of_lt_of_le hhk.1 (Nat.le_of_lt (Nat.lt_of_le_of_lt hav hakk)), hhk.2⟩)
        (by rw [hold _ hlk]; exact hlv) he2 hh'kk hh'fr
  | inst he hs hc hcur =>
    rename_i h₀ avo
    obtain ⟨tyl, rfl⟩ := exprKind_eq he
    have hh0 := hI.ok.2 _ h₀ (by rw [hs]; simp [hvar])
    cases avo with
    | none =>
      obtain ⟨hcc, rfl⟩ := mrecv_inst0 hm hI hlv hlen hs hc hcur _ htr
      refine ⟨_, vs, .seq vs, xs, [], hcc, rfl, ?_, fun nm => ?_, hlv, rfl, Or.inl rfl, ?_⟩
      · show ADesc.run _ (.args rest) (Source.obsArgs ob env [F.fr]) = _
        rw [obs1 hI.fr, run_args]
        show liftM ((sem c fuel).evals ph rest >>= fun vs => pure (Val.seq vs)) = _
        rw [hvs']; rfl
      · simp [opCmd, mKeyed, hpre, opArgs_seq]
      · intro l res av h' x kk t' r mq hav hh' hx hkk hup
        cases hup
        obtain ⟨hI2, -, he2, hold⟩ := hI.opEnv hav hh' hx hkk (.seq vs) (.tuple (xs.set cc t')) r
        have hh'kk : h' < kk := Nat.lt_trans hx hkk
        have hh'fr : h' ≠ F.fr :=
          (ne_of_lt_le hfrk (Nat.le_of_lt (Nat.lt_of_le_of_lt hav hh'))).symm
        exact hI2.opPut hm l (opShape_rel hm' res (X := h₀) (avo := none) hcc he2 rfl)
          (fun hh hhv => by
            simp only [opShape] at hhv
            cases res <;> simp [hvar] at hhv <;> rcases hhv with rfl | rfl <;>
              first
              | exact ⟨hh'kk, hh'fr⟩
              | exact ⟨Nat.lt_of_lt_of_le hh0.1 (Nat.le_of_lt (Nat.lt_of_le_of_lt hav (Nat.lt_trans hh' hh'kk))), hh0.2⟩)
          (by rw [hold _ hlk]; exact hlv) he2 hh'kk hh'fr
    | some av₀ =>
      have ha0 := hI.ok.2 _ av₀ (by rw [hs]; simp [hvar])
      obtain ⟨hcc, m, kv, rest0, hm0, hav0, hup0⟩ := mrecv_instK hm hI hlv hlen hs hc hcur _ htr
      refine ⟨_, vs, .seq (kv :: vs), xs, [.index kv], hcc, rfl, ?_, fun nm => ?_, hlv,
        by rw [readPath_index]; exact idxV_updK hup0, Or.inr ⟨kv, rfl⟩, ?_⟩
      · show ADesc.run _ (.argsK rest) (Source.obsArgs ob env [F.fr, av₀]) = _
        rw [obs2 hI.fr hav0, run_argsK]
        show liftM ((sem c fuel).evals ph rest >>= fun vs => pure (Val.seq (kv :: vs))) = _
        rw [hvs']; rfl
      · simp [opCmd, mKeyed, hpre, opArgs_seq]
      · intro l res av h' x kk t' r mq hav hh' hx hkk hup
        obtain ⟨hI2, -, he2, hold⟩ :=
          hI.opEnv hav hh' hx hkk (.seq (kv :: vs)) (.tuple (xs.set cc mq)) r
        have hh'kk : h' < kk := Nat.lt_trans hx hkk
        have hkkk : k ≤ kk := Nat.le_of_lt (Nat.lt_of_le_of_lt hav (Nat.lt_trans hh' hh'kk))
        have hh'fr : h' ≠ F.fr :=
          (ne_of_lt_le hfrk (Nat.le_of_lt (Nat.lt_of_le_of_lt hav hh'))).symm
        exact hI2.opPut hm l (opShape_rel hm' res (X := h₀) (avo := some av₀) hcc he2
            ⟨m, kv, rest0, by rw [hold _ hh0.1]; exact hm0, by rw [hold _ ha0.1]; exact hav0,
              updK_updK hup0 hup⟩)
          (fun hh hhv => by
            simp only [opShape] at hhv
            cases res <;> simp [hvar] at hhv <;> rcases hhv with rfl | rfl | rfl <;>
              first
              | exact ⟨hh'kk, hh'fr⟩
              | exact ⟨Nat.lt_of_lt_of_le hh0.1 hkkk, hh0.2⟩
              | exact ⟨Nat.lt_of_lt_of_le ha0.1 hkkk, ha0.2⟩)
          (by rw [hold _ hlk]; exact hlv) he2 hh'kk hh'fr

end core

/-! ## State literals on a model with several carrier fields -/

section ks

/-- `mapOf_fill`, for any local whose real value is `t`. -/
theorem mapOf_fillV (hS : FnsOK c.prog cf S) (hloc : Loc cf env sh real ph) {cx body : Expr}
    {ml hl : LocalId} {d : Domain} {t : Val} (hc : exprKind cx = .mapOf ml d body)
    (hb : exprKind body = .local_ hl) (hne : ml ≠ hl) (hd : CleanD cf S sh.view d)
    (hv : ∀ v, real[hl]? = some v → v = t) (n fuel : Nat) :
    (∃ er, evalF (n + 2) c fuel real cx = .error er ∧ evalF (n + 2) c fuel ph cx = .error er) ∨
      ∃ es, evalF (n + 2) c fuel ph cx = .ok (.map es) ∧
        evalF (n + 2) c fuel real cx = .ok (fillMap es t) := by
  obtain ⟨ty, rfl⟩ := exprKind_eq hc
  obtain ⟨tb, rfl⟩ := exprKind_eq hb
  have hdom : domainF (n + 1) c fuel real d = domainF (n + 1) c fuel ph d :=
    domainF_clean c cf S hS _ fuel hd hloc.agE
  have hput : ∀ (env' : SpockIR.Env) x, (env'.put ml x)[hl]? = env'[hl]? := by
    intro env' x
    simp [Env.put, hne]
  have hf : ∀ x, (evalF (n + 1) c fuel (real.put ml x) (.mk (.local_ hl) tb) = .ok t ∧
      ∃ w, evalF (n + 1) c fuel (ph.put ml x) (.mk (.local_ hl) tb) = .ok w) ∨
      ∃ e, evalF (n + 1) c fuel (real.put ml x) (.mk (.local_ hl) tb) = .error e ∧
        evalF (n + 1) c fuel (ph.put ml x) (.mk (.local_ hl) tb) = .error e := by
    intro x
    simp only [evalF, hput]
    rcases hloc.get hl with ⟨h1, h2⟩ | ⟨v, w, h1, h2, -⟩
    · rw [h1, h2]; exact Or.inr ⟨_, rfl, rfl⟩
    · have := hv v h1
      subst this
      rw [h1, h2]; exact Or.inl ⟨rfl, w, rfl⟩
  have hu : ∀ env' : SpockIR.Env, evalF (n + 2) c fuel env' (.mk (.mapOf ml d (.mk (.local_ hl) tb)) ty) =
      (do
        let xs ← domainF (n + 1) c fuel env' d
        let s ← forIn xs [] fun x s => do
          let v ← evalF (n + 1) c fuel (env'.put ml x) (.mk (.local_ hl) tb)
          pure (ForInStep.yield (Val.put x v s))
        pure (Val.map s)) := fun _ => by simp only [evalF]
  rw [hu, hu, hdom]
  cases hD : domainF (n + 1) c fuel ph d with
  | error er => exact Or.inl ⟨er, rfl, rfl⟩
  | ok xs =>
    have hfl := forIn_fill xs _ _ t hf []
    simp only [List.map_nil] at hfl
    exact fill_out xs t _ _ hfl

/-- Where the fills of a state literal come from: a field at a per-key carrier's index, each
carrier field once. -/
theorem MFields.keys {ps : List (Expr × Nat)} {fills : List (Nat × Expr)}
    (h : MFields L S F ps fills) (hn : (ps.map (·.2)).Nodup) :
    (fills.map (·.1)).Nodup ∧ ∀ cc f, (cc, f) ∈ fills →
      ∃ i, (f, i) ∈ ps ∧ L.carOf i = some cc ∧ L.keyed cc = true := by
  induction h with
  | nil => exact ⟨List.nodup_nil, fun _ _ h => by cases h⟩
  | @cons f i r fs rs hf _ ih =>
    simp only [List.map_cons] at hn
    have hn' := List.nodup_cons.1 hn
    obtain ⟨ihn, ihm⟩ := ih hn'.2
    have hmem : ∀ cc f', (cc, f') ∈ rs → ∃ i', (f', i') ∈ fs ∧ L.carOf i' = some cc ∧
        L.keyed cc = true := ihm
    cases hf with
    | off _ _ => exact ⟨by simpa using ihn, fun cc f' h => by
        obtain ⟨i', h1, h2, h3⟩ := hmem cc f' (by simpa using h)
        exact ⟨i', List.mem_cons_of_mem _ h1, h2, h3⟩⟩
    | whole _ _ _ => exact ⟨by simpa using ihn, fun cc f' h => by
        obtain ⟨i', h1, h2, h3⟩ := hmem cc f' (by simpa using h)
        exact ⟨i', List.mem_cons_of_mem _ h1, h2, h3⟩⟩
    | @fill cc ml d body hl hci hk _ _ _ _ _ =>
      refine ⟨?_, fun cc' f' h => ?_⟩
      · simp only [Option.toList_some, List.singleton_append, List.map_cons]
        refine List.nodup_cons.2 ⟨fun hc => ?_, ihn⟩
        obtain ⟨⟨c2, f2⟩, h2, rfl⟩ := List.mem_map.1 hc
        obtain ⟨i', h1, h3, -⟩ := hmem _ f2 h2
        obtain ⟨_, e1⟩ := Layout.carOf_some hci
        obtain ⟨_, e2⟩ := Layout.carOf_some h3
        have : i = i' := e1.symm.trans e2
        subst this
        exact hn'.1 (List.mem_map.2 ⟨_, h1, rfl⟩)
      · simp only [Option.toList_some, List.singleton_append, List.mem_cons] at h
        rcases h with h | h
        · cases h; exact ⟨i, List.mem_cons_self .., hci, hk⟩
        · obtain ⟨i', h1, h2, h3⟩ := hmem cc' f' h
          exact ⟨i', List.mem_cons_of_mem _ h1, h2, h3⟩

/-- Every field of a state literal has its `MField`, whose fill is among the fills. -/
theorem MFields.field {ps : List (Expr × Nat)} {fills : List (Nat × Expr)}
    (h : MFields L S F ps fills) {f : Expr} {i : Nat} (hm : (f, i) ∈ ps) :
    ∃ r, MField L S F f i r ∧ ∀ x ∈ r.toList, x ∈ fills := by
  induction h with
  | nil => cases hm
  | @cons f' i' r fs rs hf _ ih =>
    rcases List.mem_cons.1 hm with he | hm'
    · cases he; exact ⟨r, hf, fun x hx => List.mem_append_left _ hx⟩
    · obtain ⟨r', h1, h2⟩ := ih hm'
      exact ⟨r', h1, fun x hx => List.mem_append_right _ (h2 x hx)⟩

/-- A local holding the instance current for carrier field `c`: its real value is the live
handle's part `c`. -/
theorem inst_cur_val (hm : L.multi = true) (hI : Inv L F k real ph env) {xs : List Val}
    (hlv : env F.live = .hnd (.tuple xs)) {l : LocalId} {h h₀ : Var} {cc : Nat}
    (hs : F.sh.get l = .inst h h₀ cc none) (hcur : F.current h cc = true) {v : Val}
    (hv : real[l]? = some v) : v = xs.getD cc P := by
  rcases hI.loc.get l with ⟨h1, _⟩ | ⟨v', w, h1, _, hr⟩
  · rw [h1] at hv; cases hv
  rw [h1] at hv; cases hv
  rw [hs] at hr
  obtain ⟨mh, hmh, rfl⟩ := (hndAt_multi (Layout.multi_iff.1 hm) _ _ _).1 hr
  obtain ⟨-, -, m1, m2, e1, e2, hp⟩ := (hI.cur hm).2 h cc hcur
  rw [hmh] at e1; cases e1
  rw [hlv] at e2; cases e2
  rw [hp, part_multi (Layout.multi_iff.1 hm)]

/-- A field of a state literal on a model with several carrier fields, by its index: off the
carrier fields the same value; on a carrier field the live handle's part, or on a per-key one the
placeholder's map filled with it. -/
def FRel (L : Layout) (xs : List Val) (i : Nat) (v w : Val) : Prop :=
  match L.carOf i with
  | none => v = w
  | some cc => if L.keyed cc then ∃ es, w = .map es ∧ v = fillMap es (xs.getD cc P)
      else v = xs.getD cc P

theorem mfield_rel (hS : FnsOK c.prog L.cf S) (hm : L.multi = true) (hI : Inv L F k real ph env)
    {xs : List Val} (hlv : env F.live = .hnd (.tuple xs)) {f : Expr} {i : Nat}
    {r : Option (Nat × Expr)} (hf : MField L S F f i r) (n : Nat) :
    RelM (FRel L xs i) (evalF (n + 2) c fuel real f) (evalF (n + 2) c fuel ph f) := by
  cases hf with
  | off hci hcl =>
    rw [evalF_clean c L.cf S hS _ fuel hcl hI.loc.agE]
    cases evalF (n + 2) c fuel ph f with
    | error e => exact rfl
    | ok w => show FRel L xs i w w; simp [FRel, hci]
  | whole hci hk hcv =>
    obtain ⟨l, h, h₀, hkf, hs, hcur⟩ := hcv
    obtain ⟨ty, rfl⟩ := exprKind_eq hkf
    simp only [evalF]
    rcases hI.loc.get l with ⟨h1, h2⟩ | ⟨v, w, h1, h2, -⟩
    · rw [h1, h2]; exact rfl
    · rw [h1, h2]
      show FRel L xs i v w
      simp only [FRel, hci, hk]
      exact inst_cur_val hm hI hlv hs hcur h1
  | fill hci hk hkf hb hne hd hcv =>
    obtain ⟨l, h, h₀, hkb, hs, hcur⟩ := hcv
    rw [hb] at hkb; cases hkb
    rcases mapOf_fillV (t := xs.getD _ P) hS hI.loc hkf hb hne hd
        (fun v hv => inst_cur_val hm hI hlv hs hcur hv) n fuel with ⟨er, h1, h2⟩ | ⟨es, h1, h2⟩
    · rw [h1, h2]; exact rfl
    · rw [h1, h2]
      show FRel L xs i _ _
      simp only [FRel, hci, hk, ite_true]
      exact ⟨es, rfl, rfl⟩

/-- **A state literal on a model with several carrier fields**: the IR's value and the
placeholder's are structs whose fields are related by `FRel`, or one error in both. -/
theorem struct_multi (hS : FnsOK c.prog L.cf S) (hm : L.multi = true)
    (hI : Inv L F k real ph env) {xs : List Val} (hlv : env F.live = .hnd (.tuple xs))
    {T : TypeId} {fs : List Expr} {ty : TyId} {fills : List (Nat × Expr)}
    (hfs : MFields L S F fs.zipIdx fills) (n : Nat) :
    RelM (fun v w => ∃ vs ws, v = .struct T vs ∧ w = .struct T ws ∧ vs.length = fs.length ∧
        ws.length = fs.length ∧ ∀ i v' w', vs[i]? = some v' → ws[i]? = some w' →
          FRel L xs i v' w' ∧ ∀ e, fs[i]? = some e → evalF (n + 2) c fuel ph e = .ok w')
      (evalF (n + 4) c fuel real (.mk (.struct T fs) ty))
      (evalF (n + 4) c fuel ph (.mk (.struct T fs) ty)) := by
  simp only [evalF, evalsF]
  have hrel := mapM_relIdx (R := fun i v w => FRel L xs i v w ∧
      ∀ e, fs[i]? = some e → evalF (n + 2) c fuel ph e = .ok w)
    (f := evalF (n + 2) c fuel real) (g := evalF (n + 2) c fuel ph) fs 0 (fun i e hie => by
      rw [Nat.zero_add]
      obtain ⟨r, hf, -⟩ := hfs.field (List.mem_zipIdx_iff_getElem?.2 hie)
      have := mfield_rel (fuel := fuel) hS hm hI hlv hf n
      cases hp : evalF (n + 2) c fuel ph e with
      | error er =>
        rw [hp] at this
        cases hr : evalF (n + 2) c fuel real e with
        | error er' => rw [hr] at this; exact this
        | ok v => rw [hr] at this; exact this.elim
      | ok w =>
        rw [hp] at this
        cases hr : evalF (n + 2) c fuel real e with
        | error er => rw [hr] at this; exact this.elim
        | ok v =>
          rw [hr] at this
          exact ⟨this, fun e' he' => by rw [hie] at he'; cases he'; exact hp⟩)
  refine RelM.bind hrel fun vs ws hvw => ?_
  obtain ⟨hlv', hlw, hpt⟩ := hvw
  exact ⟨vs, ws, rfl, rfl, hlv', hlw, fun i v w h1 h2 => by simpa using hpt i v w h1 h2⟩

/-- The fill of a per-key carrier field `c`: component `c` of the handle becomes the map with
every value the instance it held. -/
theorem fill_comp_run (K : Den) (es : List (Val × Val)) {ys : List Val} {cc : Nat}
    (hc : cc < ys.length) {o : Out Val Err Val} :
    ((hd K) Val (OpE.fill [.component cc] (arg0 [Val.map es]))).Run (.tuple ys) o ↔
      o = .ok P (.tuple (ys.set cc (fillMap es ys[cc]))) := by
  show (fillAt [.component cc] es).Run (.tuple ys) o ↔ _
  unfold fillAt
  rw [Act.run_get_bind, readPath_comp hc]
  simp only [readPath, updatePath_comp hc]
  show (Act.bind (Act.set (Val.tuple (ys.set cc (fillMap es ys[cc])))) fun _ => Act.pure P).Run _ o ↔ _
  rw [Act.run_bind]
  constructor
  · rintro (⟨a, s', h1, h2⟩ | ⟨e, s', h1, -⟩)
    · cases Act.run_set.1 h1; exact Act.run_pure.1 h2
    · cases Act.run_set.1 h1
  · rintro rfl
    exact Or.inl ⟨(), _, Act.run_set.2 rfl, Act.run_pure.2 rfl⟩

/-- What the fills of a state literal need, from handle `ys` to the final handle `zs`: each fill
to come evaluates to a map whose fill of `ys`'s component is `zs`'s, once; the other components
of `ys` are `zs`'s. -/
structure FillsOK (L : Layout) (c : Ctx) (fuel : Nat) (ph : SpockIR.Env) (rem : List (Nat × Expr))
    (ys zs : List Val) : Prop where
  len : ys.length = L.cf.length
  zlen : zs.length = L.cf.length
  nodup : (rem.map (·.1)).Nodup
  fill : ∀ cc f, (cc, f) ∈ rem → cc < L.cf.length ∧
    ∃ es, (sem c fuel).eval ph f = .ok (.map es) ∧ zs.getD cc P = fillMap es (ys.getD cc P)
  off : ∀ cc, cc < L.cf.length → cc ∉ rem.map (·.1) → ys.getD cc P = zs.getD cc P

/-- After the first fill. -/
theorem FillsOK.next {rem : List (Nat × Expr)} {ys zs : List Val} {cc : Nat} {f : Expr}
    (h : FillsOK L c fuel ph ((cc, f) :: rem) ys zs) {es : List (Val × Val)}
    (hes : (sem c fuel).eval ph f = .ok (.map es)) (hc : cc < ys.length) :
    FillsOK L c fuel ph rem (ys.set cc (fillMap es ys[cc])) zs := by
  obtain ⟨hlen, hzlen, hnd, hfill, hoff⟩ := h
  simp only [List.map_cons] at hnd
  have hnd' := List.nodup_cons.1 hnd
  obtain ⟨-, es0, hes0, hz⟩ := hfill cc f (List.mem_cons_self ..)
  rw [hes] at hes0; cases hes0
  refine ⟨by simpa using hlen, hzlen, hnd'.2, fun c' f' hm => ?_, fun c' hc' hn => ?_⟩
  · obtain ⟨h1, es', h2, h3⟩ := hfill c' f' (List.mem_cons_of_mem _ hm)
    have hne : c' ≠ cc := fun e => hnd'.1 (e ▸ List.mem_map.2 ⟨_, hm, rfl⟩)
    refine ⟨h1, es', h2, ?_⟩
    rw [h3]
    simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hne)]
  · by_cases he : c' = cc
    · subst he
      rw [hz]
      simp [List.getD_eq_getElem?_getD, hc]
    · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm he), ← List.getD_eq_getElem?_getD]
      exact hoff c' hc' (by simp [he]; simpa using hn)

variable (ob : Val → Val)

/-- **The fills of a state literal, forward**: the term fills each per-key carrier's component
of the handle, then yields the placeholder's state with the final handle. -/
theorem mfills_fwd (hm : L.multi = true) {e : Expr} {x : Var} {d : Val}
    (hde : (sem c fuel).eval ph e = .ok d) :
    ∀ {kc : Nat} {hv : Var} {rem : List (Nat × Expr)} {t : ITm}, MFills L F e x kc hv rem t →
    ∀ {envc : CEnv} {ys zs : List Val}, envc F.fr = .data (encEnv ph) → F.fr < kc → x < kc →
      hv < kc → hv ≠ x → envc hv = .hnd (.tuple ys) → FillsOK L c fuel ph rem ys zs →
      ∃ log, SEval (hd (L.den c fuel)) ob (t.toTm (L.den c fuel)) envc () log
        (.ok (d, .tuple zs) ()) := by
  intro kc hv rem t hf
  induction hf with
  | @nil kc hv =>
    intro envc ys zs hfr hfk hxk hvk hvx hys hok
    have hyz : ys = zs := by
      refine List.ext_getElem (hok.len.trans hok.zlen.symm) fun i h1 h2 => ?_
      have := hok.off i (hok.len ▸ h1) (by simp)
      simpa [List.getD_eq_getElem?_getD, h1, h2] using this
    subst hyz
    refine ⟨[], ?_⟩
    simp only [ITm.toTm]
    refine SEval.actOk (d := d) (s' := ()) ?_ ?_
    · rw [obs1 hfr, run_val]; exact run_liftM_ok.2 hde
    · have := SEval.ret (hd := hd (L.den c fuel)) (ob := ob) (x := x) (h := hv)
        (env := upd envc x (.data d)) (s := ()) (t := .tuple ys)
        (by rw [Source.upd_other _ _ hvx]; exact hys)
      rw [Source.upd_same] at this
      exact this
  | @cons kc hv cc cx more t _ ih =>
    intro envc ys zs hfr hfk hxk hvk hvx hys hok
    obtain ⟨hcl, es, hes, -⟩ := hok.fill cc cx (List.mem_cons_self ..)
    have hcy : cc < ys.length := hok.len ▸ hcl
    have hok' := hok.next hes hcy
    let ys' := ys.set cc (fillMap es ys[cc])
    let env1 := upd envc kc (.data (.map es))
    let env2 := upd (upd env1 (kc + 1) (.hnd (.tuple ys'))) (kc + 2) (.data (id P))
    have hfr2 : env2 F.fr = .data (encEnv ph) := by
      simp only [env2, env1]
      rw [Source.upd_other _ _ (ne_of_lt_le hfk (Nat.le_add_right kc 2)),
        Source.upd_other _ _ (ne_of_lt_le hfk (Nat.le_add_right kc 1)),
        Source.upd_other _ _ (ne_of_lt_le hfk (Nat.le_refl kc))]
      exact hfr
    have hys2 : env2 (kc + 1) = .hnd (.tuple ys') := by
      simp only [env2]
      rw [Source.upd_other _ _ (Nat.ne_of_lt (Nat.lt_succ_self (kc + 1))), Source.upd_same]
    obtain ⟨log, hk⟩ := ih hfr2 (Nat.lt_of_lt_of_le hfk (Nat.le_add_right kc 3))
      (Nat.lt_of_lt_of_le hxk (Nat.le_add_right kc 3)) (Nat.add_lt_add_left (by decide) kc)
      (Nat.ne_of_gt (Nat.lt_of_lt_of_le hxk (Nat.le_succ kc))) hys2 hok'
    refine ⟨?_, ?_⟩
    rotate_left
    simp only [ITm.toTm]
    refine SEval.actOk (d := .map es) (s' := ()) ?_ ?_
    · rw [obs1 hfr, run_val]; exact run_liftM_ok.2 hes
    · refine SEval.opOk (t := Val.tuple ys) (t' := Val.tuple ys') (r := P) (tr := log) ?_ ?_ hk
      · show upd envc kc _ hv = _
        rw [Source.upd_other _ _ (Nat.ne_of_lt hvk)]; exact hys
      · show ((hd (L.den c fuel)) Val (OpE.fill (L.pre cc) (arg0 (Source.obsArgs ob (upd envc kc _) [kc])))).Run _ _
        rw [obs1 (Source.upd_same _ _ _)]
        have hpre : L.pre cc = [.component cc] := by simp [Layout.pre, hm]
        rw [hpre]
        exact (fill_comp_run _ es hcy).2 rfl

/-- **The fills of a state literal, backward**: the term's only outcome is the placeholder's
state with the final handle. -/
theorem mfills_bwd (hm : L.multi = true) {e : Expr} {x : Var} {d : Val}
    (hde : (sem c fuel).eval ph e = .ok d) :
    ∀ {kc : Nat} {hv : Var} {rem : List (Nat × Expr)} {t : ITm}, MFills L F e x kc hv rem t →
    ∀ {envc : CEnv} {ys zs : List Val}, envc F.fr = .data (encEnv ph) → F.fr < kc → x < kc →
      hv < kc → hv ≠ x → envc hv = .hnd (.tuple ys) → FillsOK L c fuel ph rem ys zs →
      ∀ {log : List (Event OpE)} {o : Out Unit Err (Val × Val)},
        SEval (hd (L.den c fuel)) ob (t.toTm (L.den c fuel)) envc () log o →
        o = .ok (d, .tuple zs) () := by
  intro kc hv rem t hf
  induction hf with
  | @nil kc hv =>
    intro envc ys zs hfr hfk hxk hvk hvx hys hok log o hs
    have hyz : ys = zs := by
      refine List.ext_getElem (hok.len.trans hok.zlen.symm) fun i h1 h2 => ?_
      have := hok.off i (hok.len ▸ h1) (by simp)
      simpa [List.getD_eq_getElem?_getD, h1, h2] using this
    subst hyz
    simp only [ITm.toTm] at hs
    rcases seval_act_iff.1 hs with ⟨d', ha, hk⟩ | ⟨er, ha, -, rfl⟩
    · rw [obs1 hfr, run_val] at ha
      have hp : (sem c fuel).eval ph e = .ok d' := run_liftM_ok.1 ha
      rw [hde] at hp; cases hp
      obtain ⟨t1, hh, rfl⟩ := seval_ret_inv hk
      rw [Source.upd_other _ _ hvx, hys] at hh
      cases hh
      rw [Source.upd_same]
      rfl
    · rw [obs1 hfr, run_val] at ha
      have hp : (sem c fuel).eval ph e = .error er := run_liftM_err.1 ha
      rw [hde] at hp; cases hp
  | @cons kc hv cc cx more t _ ih =>
    intro envc ys zs hfr hfk hxk hvk hvx hys hok log o hs
    obtain ⟨hcl, es, hes, -⟩ := hok.fill cc cx (List.mem_cons_self ..)
    have hcy : cc < ys.length := hok.len ▸ hcl
    have hok' := hok.next hes hcy
    have hpre : L.pre cc = [.component cc] := by simp [Layout.pre, hm]
    simp only [ITm.toTm] at hs
    rcases seval_act_iff.1 hs with ⟨d', ha, hk⟩ | ⟨er, ha, -, rfl⟩
    · rw [obs1 hfr, run_val] at ha
      have hp : (sem c fuel).eval ph cx = .ok d' := run_liftM_ok.1 ha
      rw [hes] at hp; cases hp
      obtain ⟨t0, hh0, hcase⟩ := seval_op_inv hk
      rw [Source.upd_other _ _ (Nat.ne_of_lt hvk), hys] at hh0
      cases hh0
      rw [obs1 (Source.upd_same _ _ _)] at hcase
      rcases hcase with ⟨r, t', tr', hc, hk2⟩ | ⟨er, t', hc, rfl⟩
      · rw [hpre] at hc
        have := (fill_comp_run _ es hcy).1 hc
        cases this
        refine ih ?_ (Nat.lt_of_lt_of_le hfk (Nat.le_add_right kc 3))
          (Nat.lt_of_lt_of_le hxk (Nat.le_add_right kc 3)) (Nat.add_lt_add_left (by decide) kc)
          (Nat.ne_of_gt (Nat.lt_of_lt_of_le hxk (Nat.le_succ kc))) ?_ hok' hk2
        · rw [Source.upd_other _ _ (ne_of_lt_le hfk (Nat.le_add_right kc 2)),
            Source.upd_other _ _ (ne_of_lt_le hfk (Nat.le_add_right kc 1)),
            Source.upd_other _ _ (ne_of_lt_le hfk (Nat.le_refl kc))]
          exact hfr
        · rw [Source.upd_other _ _ (Nat.ne_of_lt (Nat.lt_succ_self (kc + 1))), Source.upd_same]
      · rw [hpre] at hc
        cases (fill_comp_run _ es hcy).1 hc
    · rw [obs1 hfr, run_val] at ha
      have hp : (sem c fuel).eval ph cx = .error er := run_liftM_err.1 ha
      rw [hes] at hp; cases hp

theorem Layout.carOf_get (hn : L.cf.Nodup) {cc : Nat} (hc : cc < L.cf.length) :
    L.carOf L.cf[cc] = some cc :=
  List.idxOf?_eq_some_iff.2 ⟨hc, rfl, fun j hj e =>
    Nat.ne_of_lt hj ((List.Nodup.getElem_inj hn).1 e)⟩

theorem zipIdx_nodup {α : Type} (fs : List α) : ((fs.zipIdx).map (·.2)).Nodup := by
  rw [List.zipIdx_map_snd 0 fs]; exact List.nodup_range'

/-- **A state literal on a model with several carrier fields**, where the IR evaluates it: the
placeholder's state, the fills to run from the live handle to the final one, and that the real
state is the placeholder's with the final handle. -/
theorem myStruct_setup (hS : FnsOK c.prog L.cf S) (hn : L.cf.Nodup) (hm : L.multi = true)
    (hI : Inv L F k real ph env) {e : Expr} {T : TypeId} {fs : List Expr}
    {fills : List (Nat × Expr)} (he : exprKind e = .struct T fs)
    (hfs : MFields L S F fs.zipIdx fills) (hl : ∀ i ∈ L.cf, i < fs.length) {s' : Val}
    (hev : (sem c fuel).eval real e = .ok s') :
    ∃ ws xs zs, (sem c fuel).eval ph e = .ok (.struct T ws) ∧ env F.live = .hnd (.tuple xs) ∧
      FillsOK L c fuel ph fills xs zs ∧ Good L (.ok (.struct T ws, .tuple zs) ()) s' := by
  have hm' := Layout.multi_iff.1 hm
  obtain ⟨ty, rfl⟩ := exprKind_eq he
  obtain ⟨xs, hlv, hlen, -⟩ := hI.liveTup hm
  have hr := struct_multi (fuel := fuel) (T := T) (ty := ty) hS hm hI hlv hfs (budget - 5)
  have hev' : evalF (budget - 5 + 4) c fuel real (.mk (.struct T fs) ty) = .ok s' := hev
  rw [hev'] at hr
  cases hp : evalF (budget - 5 + 4) c fuel ph (.mk (.struct T fs) ty) with
  | error er => rw [hp] at hr; exact hr.elim
  | ok w =>
  rw [hp] at hr
  obtain ⟨vs, ws, rfl, rfl, hlv', hlw, hpt⟩ := hr
  have hat : ∀ i (hi : i < fs.length), FRel L xs i (vs[i]'(hlv' ▸ hi)) (ws[i]'(hlw ▸ hi)) ∧
      ∀ e, fs[i]? = some e → evalF (budget - 5 + 2) c fuel ph e = .ok (ws[i]'(hlw ▸ hi)) :=
    fun i hi => hpt i _ _ (List.getElem?_eq_getElem _) (List.getElem?_eq_getElem _)
  let zs := L.cf.map fun i => vs.getD i P
  have hz : ∀ cc (hc : cc < L.cf.length), zs.getD cc P = vs.getD L.cf[cc] P := by
    intro cc hc; simp [zs, List.getD_eq_getElem?_getD, hc]
  obtain ⟨hkn, hkm⟩ := MFields.keys hfs (zipIdx_nodup fs)
  refine ⟨ws, xs, zs, hp, hlv, ⟨hlen, by simp [zs], hkn, fun cc f hcf => ?_, fun cc hc hnk => ?_⟩, ?_⟩
  · obtain ⟨i, hmi, hci, hk⟩ := hkm cc f hcf
    have hfi : fs[i]? = some f := List.mem_zipIdx_iff_getElem?.1 hmi
    have hi : i < fs.length := by
      rcases Nat.lt_or_ge i fs.length with h1 | h1
      · exact h1
      · rw [List.getElem?_eq_none h1] at hfi; cases hfi
    obtain ⟨hc, rfl⟩ := Layout.carOf_some hci
    obtain ⟨hfr, hev2⟩ := hat _ hi
    simp only [FRel, hci, hk, ite_true] at hfr
    obtain ⟨es, hw, hv⟩ := hfr
    refine ⟨hc, es, ?_, ?_⟩
    · have := hev2 f hfi
      rw [hw] at this
      show evalF (budget - 4 + 3) c fuel ph f = _
      exact evalF_mono (h := by omega) (hr := this) (hb := fun ⟨_, _, h⟩ => by cases h)
    · rw [hz cc hc, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hlv' ▸ hi)]
      exact hv
  · have hi := hl _ (List.getElem_mem hc)
    have hci := Layout.carOf_get hn hc
    obtain ⟨hfr, -⟩ := hat _ hi
    cases hk : L.keyed cc with
    | true =>
      exfalso
      obtain ⟨r, hf, hsub⟩ := hfs.field (List.mem_zipIdx_iff_getElem?.2
        (List.getElem?_eq_getElem hi))
      cases hf with
      | off h1 _ => rw [hci] at h1; cases h1
      | whole h1 h2 _ => rw [hci] at h1; cases h1; rw [hk] at h2; cases h2
      | fill h1 _ _ _ _ _ _ =>
        rw [hci] at h1; cases h1
        exact hnk (List.mem_map.2 ⟨_, hsub (cc, _) (List.mem_singleton_self _), rfl⟩)
    | false =>
      simp only [FRel, hci, hk] at hfr
      rw [hz cc hc, List.getD_eq_getElem?_getD (l := vs), List.getElem?_eq_getElem (hlv' ▸ hi)]
      exact hfr.symm
  · refine ⟨T, ws, _, rfl, (fitsF_multi hm' _).2 fun i h => hlw ▸ hl i h, ?_,
      TupOK.of_multi (by simp [zs])⟩
    congr 1
    refine List.ext_getElem? fun j => ?_
    rcases mem_or_off L.cf j with ⟨cc, hc, rfl⟩ | hj
    · have hi := hl _ (List.getElem_mem hc)
      have hzc : cc < zs.length := by simpa [zs] using hc
      rw [plugF_at hm' hn _ _ hc, List.getElem?_eq_getElem (l := ws) (hlw ▸ hi),
        List.getElem?_eq_getElem (l := vs) (hlv' ▸ hi), part_multi_get hm' hzc]
      simp [zs, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hlv' ▸ hi)]
    · rw [plugF_off _ _ hj]
      by_cases hjl : j < fs.length
      · obtain ⟨hfr, -⟩ := hat _ hjl
        have hcn : L.carOf j = none := List.idxOf?_eq_none_iff.2 hj
        simp only [FRel, hcn] at hfr
        rw [List.getElem?_eq_getElem (hlv' ▸ hjl), List.getElem?_eq_getElem (hlw ▸ hjl), hfr]
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

end ks

/-! ## Reads -/

/-- A call of a function the program has, at a budget written as a successor. -/
theorem evalF_call_some {f : FnId} {fn : Function} (hf : c.prog.fns[f]? = some fn) (n : Nat)
    (env' : SpockIR.Env) (args : List Expr) (ty : TyId) :
    evalF (n + 1) c fuel env' (.mk (.call f args) ty) =
      (evalsF n c fuel env' args >>= fun vals => callTail n c fuel f fn vals) := by
  simp only [evalF, hf]; rfl

/-- The function a read names is one the program has. -/
theorem rdOf_fn {f : FnId} {n : OpName} (h : L.rdOf f = some n) :
    ∃ fn, L.prog.fns[f]? = some fn := by
  unfold Layout.rdOf at h
  cases hf : L.prog.fns[f]? with
  | none => simp [hf] at h
  | some fn => exact ⟨fn, rfl⟩

/-- A read call: a call of the function that implements the read. -/
theorem readCall_fn (H : Hyp L c fuel S) {e : Expr} {nm : OpName} {recv : Expr}
    {rest : List Expr} (h : L.readCall e = some (nm, recv, rest)) :
    ∃ f fn ty, e = .mk (.call f (recv :: rest)) ty ∧ c.prog.fns[f]? = some fn ∧
      L.rimpl nm = some f := by
  unfold Layout.readCall at h
  split at h
  · rename_i f recv' rest' ty
    split at h
    · rename_i n hn
      split at h
      · rename_i hi
        cases h
        obtain ⟨fn, hf⟩ := rdOf_fn hn
        exact ⟨f, fn, ty, rfl, by rw [H.prog]; exact hf, by simpa using hi⟩
      · cases h
    · cases h
  · cases h

theorem budget_sem : budget - 4 + 3 = budget - 2 + 1 := by decide
theorem budget_args : budget - 2 = budget - 3 + 1 := by decide
theorem budget_recv : budget - 3 = budget - 5 + 2 := by decide

/-- The handle a read reads is an old variable. -/
theorem RdAt.lt {recv : Expr} {hv : Var} {pre : List PathV} (hI : Inv L F k real ph env)
    (h : RdAt L F recv hv pre) : hv < k := by
  cases h with
  | one _ hr => obtain ⟨l0, hl0⟩ := hr.hvar; exact (hI.ok.2 l0 _ hl0).1
  | many hm _ => obtain ⟨_, _, _, h⟩ := hI.liveTup hm; exact h

/-- **A read the IR evaluates.** The term reads the same handle, computes the same arguments,
and its read evaluates to the same value. -/
theorem read_ok (H : Hyp L c fuel S) (hI : Inv L F k real ph env) {e : Expr} {nm : OpName}
    {recv : Expr} {rest : List Expr} {hv : Var} {pre : List PathV}
    (hrc : L.readCall e = some (nm, recv, rest)) (hrd : RdAt L F recv hv pre)
    (hcl : ∀ e ∈ rest, Clean L.cf S F.sh.view e) {v : Val}
    (he : (sem c fuel).eval real e = .ok v) :
    ∃ m vs, env hv = .hnd m ∧ evalsF (budget - 2) c fuel ph rest = .ok vs ∧
      readRun (L.den c fuel) nm pre vs m = .ok v := by
  obtain ⟨f, fn, ty, rfl, hf, hri⟩ := readCall_fn H hrc
  rw [sem_eval, budget_sem, evalF_call_some hf] at he
  obtain ⟨vals, hvals, hcall⟩ := M.bind_ok he
  rw [budget_args, evalsF_cons] at hvals
  obtain ⟨r, hr, hvals⟩ := M.bind_ok hvals
  obtain ⟨vs, hvs, hv'⟩ := M.bind_ok hvals
  cases hv'
  have hvs' : evalsF (budget - 2) c fuel ph rest = .ok vs := by
    rw [budget_args, ← evalsF_clean c L.cf S H.fns _ fuel hcl hI.loc.agE]; exact hvs
  have hread : ∀ m, readPath pre m = .ok r → readRun (L.den c fuel) nm pre vs m = .ok v := by
    intro m hm
    simp only [readRun, Layout.den, hri, callFn, hf, hm, bind, Except.bind]
    exact hcall
  rw [budget_recv] at hr
  cases hrd with
  | one hm hrv =>
    have hloc1 : Loc [L.cf0] env F.sh real ph := L.single hm H.ne ▸ hI.loc
    exact ⟨r, vs, recv_rel hrv hloc1 (budget - 5) fuel hr, hvs', hread r rfl⟩
  | many hm hmr =>
    cases hmr with
    | st hk hci hkd hs hcur =>
      obtain ⟨ty', rfl⟩ := exprKind_eq hk
      obtain ⟨xs, hlv, hlen, -⟩ := hI.liveTup hm
      obtain ⟨hcc, rfl, -⟩ := mrecv_st H.nodup hm hI hlv hlen hci hs hcur (budget - 5) hr
      refine ⟨.tuple xs, vs, hlv, hvs', hread _ ?_⟩
      rw [Layout.pre_multi hm, readPath_comp hcc]; rfl

/-- A read whose function evaluates runs, and leaves the handle as it was. -/
theorem hd_read_ok (K : Den) {n : OpName} {p : List PathV} {args : List Val} {m v : Val}
    (h : readRun K n p args m = .ok v) :
    ((hd K) Val (OpE.read n p args)).Run m (.ok v m) := by
  show (Act.bind Act.get fun m => match readRun K n p args m with
    | .ok v => Act.pure v | .error e => Act.fail e).Run m _
  rw [Act.run_get_bind, h]; exact Act.run_pure.2 rfl

/-- That is the read's only run. -/
theorem hd_read_inv (K : Den) {n : OpName} {p : List PathV} {args : List Val} {m v : Val}
    (h : readRun K n p args m = .ok v) {o : Out Val Err Val}
    (hr : ((hd K) Val (OpE.read n p args)).Run m o) : o = .ok v m := by
  change (Act.bind Act.get fun m => match readRun K n p args m with
    | .ok v => Act.pure v | .error e => Act.fail e).Run m o at hr
  rw [Act.run_get_bind, h] at hr
  exact Act.run_pure.1 hr

/-- The step that evaluates a read's arguments. -/
theorem run_rargs (K : Den) (ph : SpockIR.Env) (es : List Expr) :
    ADesc.run K (.rargs es) [encEnv ph] =
      liftM (evalsF (budget - 2) K.c K.fuel ph es >>= fun vs => pure (.seq vs)) := by
  simp [ADesc.run, arg0]

/-- The step that reads a value as a condition. -/
theorem run_asBool (K : Den) (v : Val) :
    ADesc.run K .asBool [v] = liftM (v.asBool >>= fun b => pure (.bool b)) := by
  simp [ADesc.run, arg0]


variable (ob : Val → Val)

/-- **Successors are good runs.** A successor of a step, from a frame under the invariant, is a
good run of the step's term. -/
theorem tr_fwd (H : Hyp L c fuel S) {s : Step} {t : ITm} (h : Tr L S F k s t) :
    ∀ {real ph : SpockIR.Env} {env : CEnv}, Inv L F k real ph env →
    ∀ {s' : Val}, Steps (sem c fuel) real s (.ok s') →
    ∃ log o, SEval (hd (L.den c fuel)) ob (t.toTm (L.den c fuel)) env () log o ∧ Good L o s' := by
  induction h with
  | @rdIte F k cnd nm recv rest hv pre av x b st se t e hrc hrd hcl hav hx hb _ _ iht ihe =>
    intro real ph env hI s' hst
    cases hst with
    | ite hbv hrest =>
    rename_i bv
    obtain ⟨v, hev, hab⟩ := M.bind_ok hbv
    obtain ⟨m, vs, hm, hvs, hrr⟩ := read_ok H hI hrc hrd hcl hev
    have hm1 : upd env av (.data (.seq vs)) hv = .hnd m := by
      rw [Source.upd_other _ _ (ne_of_lt_le (hrd.lt hI) hav)]; exact hm
    have hX : upd (upd env av (.data (.seq vs))) hv (.hnd m) = upd env av (.data (.seq vs)) := by
      rw [← hm1]; exact Source.upd_self _ _
    have hxk : k ≤ x := Nat.le_of_lt (Nat.lt_of_le_of_lt hav hx)
    have hIX : Inv L F k real ph (upd (upd env av (.data (.seq vs))) x (.data v)) :=
      (hI.fresh hav _).fresh hxk _
    have hact : (ADesc.run (L.den c fuel) (.rargs rest) (Source.obsArgs ob env [F.fr])).Run ()
        (.ok (.seq vs) ()) := by
      rw [obs1 hI.fr, run_rargs]
      refine run_liftM_ok.2 ?_
      show (evalsF (budget - 2) c fuel ph rest >>= fun vs => pure (Val.seq vs)) = _
      rw [hvs]; rfl
    have hop : ((hd (L.den c fuel)) Val
        (OpE.read nm pre (opArgs (Source.obsArgs ob (upd env av (.data (.seq vs))) [av])))).Run m
        (.ok v m) := by
      rw [obs1 (Source.upd_same _ _ _), opArgs_seq]; exact hd_read_ok _ hrr
    have hI' : Inv L F (b + 1) real ph
        (upd (upd (upd env av (.data (.seq vs))) x (.data v)) b (.data (.bool bv))) :=
      (hIX.fresh (Nat.le_of_lt (Nat.lt_of_le_of_lt hxk hb)) _).mono
        (Nat.le_succ_of_le (Nat.le_of_lt (Nat.lt_of_le_of_lt hxk hb)))
    have hasb : (ADesc.run (L.den c fuel) .asBool
        (Source.obsArgs ob (upd (upd env av (.data (.seq vs))) x (.data v)) [x])).Run ()
        (.ok (.bool bv) ()) := by
      rw [obs1 (Source.upd_same _ _ _), run_asBool]
      refine run_liftM_ok.2 ?_
      rw [hab]; rfl
    simp only [ITm.toTm]
    cases bv with
    | true =>
      obtain ⟨log, o, hk, hg⟩ := iht hI' hrest
      refine ⟨_, o, SEval.actOk (s' := ()) hact (SEval.opOk hm1 hop (by
        rw [hX]
        exact SEval.actOk (s' := ()) hasb (SEval.iteT (by rw [Source.upd_same]; rfl) hk))), hg⟩
    | false =>
      obtain ⟨log, o, hk, hg⟩ := ihe hI' hrest
      refine ⟨_, o, SEval.actOk (s' := ()) hact (SEval.opOk hm1 hop (by
        rw [hX]
        exact SEval.actOk (s' := ()) hasb (SEval.iteF (by rw [Source.upd_same]; rfl) hk))), hg⟩
  | @rdLet F k l v nm recv rest hv pre av x ks t hrc hrd hcl hav hx _ ih =>
    intro real ph env hI s' hst
    cases hst with
    | let_ hev hrest =>
    rename_i y
    obtain ⟨m, vs, hm, hvs, hrr⟩ := read_ok H hI hrc hrd hcl hev
    have hm1 : upd env av (.data (.seq vs)) hv = .hnd m := by
      rw [Source.upd_other _ _ (ne_of_lt_le (hrd.lt hI) hav)]; exact hm
    have hX : upd (upd env av (.data (.seq vs))) hv (.hnd m) = upd env av (.data (.seq vs)) := by
      rw [← hm1]; exact Source.upd_self _ _
    have hxk : k ≤ x := Nat.le_of_lt (Nat.lt_of_le_of_lt hav hx)
    have hIX : Inv L F k real ph (upd (upd env av (.data (.seq vs))) x (.data y)) :=
      (hI.fresh hav _).fresh hxk _
    have hact : (ADesc.run (L.den c fuel) (.rargs rest) (Source.obsArgs ob env [F.fr])).Run ()
        (.ok (.seq vs) ()) := by
      rw [obs1 hI.fr, run_rargs]
      refine run_liftM_ok.2 ?_
      show (evalsF (budget - 2) c fuel ph rest >>= fun vs => pure (Val.seq vs)) = _
      rw [hvs]; rfl
    have hop : ((hd (L.den c fuel)) Val
        (OpE.read nm pre (opArgs (Source.obsArgs ob (upd env av (.data (.seq vs))) [av])))).Run m
        (.ok y m) := by
      rw [obs1 (Source.upd_same _ _ _), opArgs_seq]; exact hd_read_ok _ hrr
    have hI' := (hIX.put l (shp := .data) (v := y) (w := y) rfl
      (fun hh hhv => by simp [Discipline.hvar] at hhv)).mono (Nat.le_succ_of_le hxk)
    obtain ⟨log, o, hk, hg⟩ := ih hI' hrest
    have hput : (ADesc.run (L.den c fuel) (.put l .data)
        (Source.obsArgs ob (upd (upd env av (.data (.seq vs))) x (.data y)) [F.fr, x])).Run ()
        (.ok (encEnv (ph.put l y)) ()) := by
      rw [obs2 hIX.fr (Source.upd_same _ _ _), run_put]
      exact Act.run_pure.2 rfl
    simp only [ITm.toTm]
    exact ⟨_, o, SEval.actOk (s' := ()) hact (SEval.opOk hm1 hop (by
      rw [hX]; exact SEval.actOk (s' := ()) hput hk)), hg⟩
  | @keyed F k e0 t0 hsg hky =>
    intro real ph env hI s' hst
    have hS1 : FnsOK c.prog [L.cf0] S := L.single hsg H.ne ▸ H.fns
    have hloc1 : Loc [L.cf0] env F.sh real ph := L.single hsg H.ne ▸ hI.loc
    try simp only [L.single hsg H.ne] at *
    have hL := L.single hsg H.ne
    cases hst with
    | yield hev =>
    cases hky with
    | @upd b ke v ups kl hl h1 h0 av x c' he hke hv hsl hsk hy hx =>
      rw [hL] at hy
      obtain ⟨ty, rfl⟩ := exprKind_eq he
      have hev' : evalF (budget - 4 + 3) c fuel real
          (.mk (.update b (ups ++ [([.field L.cf0, .index ke], v)])) ty) = .ok s' := hev
      rw [evalF_updK] at hev'
      obtain ⟨cr, hcr, hst⟩ := M.bind_ok hev'
      have hr : RelM (RelV [L.cf0] env (.st h0))
          (evalF (budget - 4 + 3) c fuel real (.mk (.update b ups) ty))
          (evalF (budget - 4 + 3) c fuel ph (.mk (.update b ups) ty)) :=
        yield_rel hS1 hy hloc1 (budget - 4) fuel
      rw [hcr] at hr
      cases hp : evalF (budget - 4 + 3) c fuel ph (.mk (.update b ups) ty) with
      | error er => rw [hp] at hr; exact hr.elim
      | ok d =>
        rw [hp] at hr
        have hrel := upStepK_ok hke hv hsl hsk hloc1 (budget - 4 + 1) fuel hr hst
        obtain ⟨t0, T, fs, he1, rfl, hlt, rfl⟩ := RelV.st_one.1 hrel
        have hh1k := (hI.ok.2 hl h1 (by rw [hsl]; simp [Discipline.hvar])).1
        have hhx : h1 ≠ x := ne_of_lt_le hh1k hx
        refine ⟨[], _, ?_, (Good.one hL).2 ⟨T, fs, t0, rfl, hlt, rfl⟩⟩
        simp only [ITm.toTm]
        refine SEval.actOk (d := .struct T fs) (s' := ()) ?_ ?_
        · rw [obs1 hI.fr, run_val]; exact run_liftM_ok.2 hp
        · have := SEval.ret (hd := hd (L.den c fuel)) (ob := ob) (x := x) (h := h1)
            (env := upd env x (.data (.struct T fs))) (s := ()) (t := t0)
            (by rw [Source.upd_other _ _ hhx]; exact he1)
          rw [Source.upd_same] at this
          exact this
    | @fill cx body t fs ml hl d h m he hc hcx hb hne hdD hy hm =>
      rw [hL] at hy hdD
      obtain ⟨ty, rfl⟩ := exprKind_eq he
      obtain ⟨hsh, hclean⟩ := fill_form hc hb hy
      obtain ⟨tH, hH⟩ := hI.hd hl h hsh
      have hcx' := mapOf_fill hS1 hloc1 hcx hb hne hsh hdD hH (budget - 5) fuel
      have hr := struct_fill (t := tH) hS1 hloc1 he hc (budget - 4) fuel hcx' hclean
      have hev' : evalF (budget - 4 + 3) c fuel real (.mk (.struct t fs) ty) = .ok s' := hev
      rw [hev'] at hr
      cases hp : evalF (budget - 4 + 3) c fuel ph (.mk (.struct t fs) ty) with
      | error er => rw [hp] at hr; exact hr.elim
      | ok w =>
        rw [hp] at hr
        obtain ⟨ws, es, rfl, hlw, -, hpc, rfl⟩ := hr
        have hpc3 : evalF (budget - 4 + 3) c fuel ph cx = .ok (.map es) :=
          evalF_mono (h := by omega) (hr := hpc) (hb := fun ⟨_, _, h⟩ => by cases h)
        have hhk : h < k := (hI.ok.2 hl h (by rw [hsh]; simp [Discipline.hvar])).1
        have hfrk := hI.ok.1
        refine ⟨?_, _, ?_, (Good.one hL).2 ⟨t, ws, fillMap es tH, rfl, hlw, rfl⟩⟩
        rotate_left
        simp only [ITm.toTm]
        refine SEval.actOk (d := .map es) (s' := ()) ?_ ?_
        · rw [obs1 hI.fr, run_val]; exact run_liftM_ok.2 hpc3
        · refine SEval.opOk (t := tH) (t' := fillMap es tH) (r := P) (tr := []) ?_ ?_ ?_
          · rw [Source.upd_other _ _ (ne_of_lt_le hhk hm)]; exact hH
          · rw [obs1 (Source.upd_same _ _ _)]
            exact fill_run _ es tH
          · refine SEval.actOk (d := .struct t ws) (s' := ()) ?_ ?_
            · have hfr : (upd (upd (upd env m (.data (.map es))) (m + 1) (.hnd (fillMap es tH)))
                  (m + 2) (.data (id P))) F.fr = .data (encEnv ph) := by
                rw [Source.upd_other _ _ (ne_of_lt_le hfrk (show k ≤ m + 2 by omega)),
                  Source.upd_other _ _ (ne_of_lt_le hfrk (show k ≤ m + 1 by omega)),
                  Source.upd_other _ _ (ne_of_lt_le hfrk hm)]
                exact hI.fr
              rw [obs1 hfr, run_val]; exact run_liftM_ok.2 hp
            · have := SEval.ret (hd := hd (L.den c fuel)) (ob := ob) (x := m + 3) (h := m + 1)
                (env := upd (upd (upd (upd env m (.data (.map es))) (m + 1)
                  (.hnd (fillMap es tH))) (m + 2) (.data (id P))) (m + 3) (.data (.struct t ws)))
                (s := ()) (t := fillMap es tH)
                (by rw [Source.upd_other _ _ (Nat.ne_of_lt (Nat.add_lt_add_left (by decide : 1 < 3) m)),
                  Source.upd_other _ _ (Nat.ne_of_lt (Nat.add_lt_add_left (by decide : 1 < 2) m)), Source.upd_same])
              rw [Source.upd_same] at this
              exact this
  | @yield F k e h x hsg hy hx =>
    intro real ph env hI s' hst
    have hS1 : FnsOK c.prog [L.cf0] S := L.single hsg H.ne ▸ H.fns
    have hloc1 : Loc [L.cf0] env F.sh real ph := L.single hsg H.ne ▸ hI.loc
    try simp only [L.single hsg H.ne] at *
    have hL := L.single hsg H.ne
    cases hst with
    | yield hev =>
    have hr : RelM (RelV [L.cf0] env (.st h)) ((sem c fuel).eval real e) ((sem c fuel).eval ph e) :=
      yield_rel hS1 hy hloc1 (budget - 4) fuel
    rw [hev] at hr
    cases hp : (sem c fuel).eval ph e with
    | error er => rw [hp] at hr; exact hr.elim
    | ok d =>
      rw [hp] at hr
      obtain ⟨t0, T, fs, he, rfl, hlt, rfl⟩ := RelV.st_one.1 hr
      obtain ⟨l0, hl0⟩ := hy.hvar
      have hhx : h ≠ x := ne_of_lt_le (hI.ok.2 l0 h hl0).1 hx
      refine ⟨[], _, ?_, (Good.one hL).2 ⟨T, fs, t0, rfl, hlt, rfl⟩⟩
      simp only [ITm.toTm]
      refine SEval.actOk (d := .struct T fs) (s' := ()) ?_ ?_
      · rw [obs1 hI.fr, run_val]; exact run_liftM_ok.2 hp
      · have := SEval.ret (hd := hd (L.den c fuel)) (ob := ob) (x := x) (h := h)
          (env := upd env x (.data (.struct T fs))) (s := ()) (t := t0)
          (by rw [Source.upd_other _ _ hhx]; exact he)
        rw [Source.upd_same] at this
        exact this
  | stop => intro real ph env hI s' hst; cases hst
  | anyNil =>
    intro real ph env hI s' hst
    cases hst with
    | any hb _ => cases hb
  | @let_ F k l v ks shp t hl _ ih =>
    intro real ph env hI s' hst
    cases hst with
    | let_ hev hrest =>
    have hr : RelM (RelV L.cf env shp) ((sem c fuel).eval real v) ((sem c fuel).eval ph v) :=
      let_rel H.fns hl hI.loc (budget - 3) fuel
    rw [hev] at hr
    cases hp : (sem c fuel).eval ph v with
    | error er => rw [hp] at hr; exact hr.elim
    | ok y =>
      rw [hp] at hr
      have hI' := hI.put l hr (fun hh hhv => by
        obtain ⟨l0, hl0⟩ := hl.hvar hh hhv
        exact hI.ok.2 l0 hh hl0)
      obtain ⟨log, o, hk, hg⟩ := ih hI' hrest
      refine ⟨log, o, ?_, hg⟩
      simp only [ITm.toTm]
      refine SEval.actOk (s' := ()) ?_ hk
      rw [obs1 hI.fr, run_letE]
      refine run_liftM_ok.2 ?_
      show ((sem c fuel).eval ph v >>= fun y => pure (encEnv (ph.put l y))) = _
      rw [hp]; rfl
  | @oneOf F k l d ks t hd _ ih =>
    intro real ph env hI s' hst
    cases hst with
    | oneOf hdom hx hrest =>
    have heq : (sem c fuel).domain real d = (sem c fuel).domain ph d :=
      domainF_clean c L.cf S H.fns _ fuel hd hI.loc.agE
    rw [heq] at hdom
    obtain ⟨log, o, hk, hg⟩ :=
      ih (hI.put l (shp := .data) rfl (fun hh hhv => by cases hhv)) hrest
    refine ⟨log, o, ?_, hg⟩
    simp only [ITm.toTm]
    refine SEval.actOk (s' := ()) ?_ hk
    rw [obs1 hI.fr]
    exact (run_oneOf_ok _ ph l d hdom).2 ⟨_, hx, rfl⟩
  | @any F k cv bs ts hne hc hlen hts ih =>
    intro real ph env hI s' hst
    cases hst with
    | any hb hrest =>
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
    have hit : i < ts.length := hlen ▸ hi
    have hI' : Inv L F (cv + 1) real ph (upd env cv (.data (.int (Int.ofNat i)))) :=
      (hI.fresh hc _).mono (Nat.le_succ_of_le hc)
    obtain ⟨log, o, hk, hg⟩ := ih i bs[i] ts[i] (List.getElem?_eq_getElem hi)
      (List.getElem?_eq_getElem hit) hI' hrest
    refine ⟨log, o, ?_, hg⟩
    simp only [ITm.toTm]
    refine SEval.actOk (s' := ()) (d := .int (Int.ofNat i)) ((run_choice _ _ _).2 ⟨i, hi, rfl⟩) ?_
    exact (seval_chain _ (i := i) (fun m => by rw [Source.upd_same]; exact idx_int m i) ts 0
      (Nat.zero_le _) (by simpa using hit)).2 ⟨ts[i], by simp, hk⟩
  | @ite F k cnd b st se t e hc hb _ _ iht ihe =>
    intro real ph env hI s' hst
    cases hst with
    | ite hbv hrest =>
    rename_i bv
    have heq : (sem c fuel).eval real cnd = (sem c fuel).eval ph cnd :=
      evalF_clean c L.cf S H.fns _ fuel hc hI.loc.agE
    rw [heq] at hbv
    have hI' : Inv L F (b + 1) real ph (upd env b (.data (.bool bv))) :=
      (hI.fresh hb _).mono (Nat.le_succ_of_le hb)
    have hact : (ADesc.run (L.den c fuel) (.cond cnd) (Source.obsArgs ob env [F.fr])).Run ()
        (.ok (.bool bv) ()) := by
      rw [obs1 hI.fr, run_cond']
      refine run_liftM_ok.2 ?_
      show (((sem c fuel).eval ph cnd >>= fun v => v.asBool) >>= fun b => pure (Val.bool b)) = _
      rw [hbv]; rfl
    simp only [ITm.toTm]
    cases bv with
    | true =>
      obtain ⟨log, o, hk, hg⟩ := iht hI' hrest
      exact ⟨log, o, SEval.actOk (s' := ()) hact
        (SEval.iteT (by rw [Source.upd_same]; rfl) hk), hg⟩
    | false =>
      obtain ⟨log, o, hk, hg⟩ := ihe hI' hrest
      exact ⟨log, o, SEval.actOk (s' := ()) hact
        (SEval.iteF (by rw [Source.upd_same]; rfl) hk), hg⟩
  | @match_ F k sc arms m ts hc hm hlen hbinds hts ih =>
    intro real ph env hI s' hst
    cases hst with
    | match_ hev hfind hrest =>
    rename_i v real' kstep
    have heq : (sem c fuel).eval real sc = (sem c fuel).eval ph sc :=
      evalF_clean c L.cf S H.fns _ fuel hc hI.loc.agE
    rw [heq] at hev
    rcases arms_rel (Q := Loc L.cf env F.sh) (B := fun l => F.sh.get l = .data)
      (fun l v r p hB hQ => hQ.put_data hB v) v arms 0 hbinds hI.loc with
      ⟨hnone, -⟩ | ⟨i, p, b, r', p', hi, hf, hidx, hloc'⟩
    · rw [hnone] at hfind; cases hfind
    · rw [hf] at hfind
      cases hfind
      simp only [Nat.zero_add] at hidx
      have hil : i < arms.length := (List.getElem?_eq_some_iff.1 hi).1
      have hit : i < ts.length := hlen ▸ hil
      have hI1 : Inv L F (m + 1) real ph (upd env m (.data (.tuple [.int (i : Int), encEnv p']))) :=
        (hI.fresh hm _).mono (Nat.le_succ_of_le hm)
      have hI2 := hI1.rebind (hloc'.upd_env _ (hI.ok.fresh hm))
      obtain ⟨log, o, hk, hg⟩ := ih i p _ ts[i] hi (List.getElem?_eq_getElem hit) hI2 hrest
      refine ⟨log, o, ?_, hg⟩
      simp only [ITm.toTm]
      refine SEval.actOk (s' := ()) (d := .tuple [.int (i : Int), encEnv p']) ?_ ?_
      · rw [obs1 hI.fr, run_arms]
        refine run_liftM_ok.2 ?_
        show ((sem c fuel).eval ph sc >>= fun v => armIdx v ph 0 (arms.map (·.1))) = _
        rw [hev]; exact hidx
      · refine (seval_chain _ (i := i) (fun j => by rw [Source.upd_same]; exact idx_tuple j i _) _ 0
          (Nat.zero_le _) (by simpa using hit)).2 ⟨_, by simp [List.getElem?_eq_getElem hit]; rfl, ?_⟩
        simp only [ITm.toTm]
        refine SEval.actOk (s' := ()) (d := encEnv p') ?_ hk
        rw [obs1 (Source.upd_same _ _ _)]
        exact Act.run_pure.2 rfl
  | @op F k l a recv rest ks mk h av h' x kk t hsg hm himpl hrecv hclean hav hh' hx hne hlt1 hlt2 _ ih =>
    intro real ph env hI s' hst
    have hS1 : FnsOK c.prog [L.cf0] S := L.single hsg H.ne ▸ H.fns
    have hloc1 : Loc [L.cf0] env F.sh real ph := L.single hsg H.ne ▸ hI.loc
    try simp only [L.single hsg H.ne] at *
    have hL := L.single hsg H.ne
    cases hst with
    | bind hv hcall hmem hrest =>
    rename_i vals succs s1
    obtain ⟨tr, vs, rfl, hh, hvs⟩ :=
      op_args (c := c) (fuel := fuel) hS1 hloc1 hrecv hclean (budget - 4) hv
    have hrun := actionProg_indep (s1 := tr) ((call_sem_ok hcall s1).1 hmem)
    obtain ⟨l0, hl0⟩ := hrecv.hvar
    have hhk := (hI.ok.2 l0 h hl0).1
    have hres : (L.den c fuel).res a = mk.res := by simp [Layout.den, hm]
    have key : ∃ r t', ((hd (L.den c fuel)) Val (OpE.call (mk.iface, mk.op) [] vs)).Run tr
        (.ok r t') ∧ ∀ env' : CEnv, env' h' = .hnd t' →
          RelV [L.cf0] env' (if mk.res then .pair h' else .hnd h') s1
            ((if mk.res then Wrap.pair else Wrap.hnd).apply r) := by
      cases hmr : mk.res with
      | true =>
        obtain ⟨t', r, rfl⟩ := H.pair a tr vs _ _ (by rw [hres, hmr]) hrun
        exact ⟨r, t', by
          rw [hd_call himpl]; exact (opProg_ok _).2 ⟨_, hrun, Or.inl ⟨by rw [hres, hmr], rfl⟩⟩,
          fun env' he => ⟨t', r, P, he, rfl, rfl⟩⟩
      | false =>
        exact ⟨P, s1, by
          rw [hd_call himpl]; exact (opProg_ok _).2 ⟨_, hrun, Or.inr ⟨by rw [hres, hmr], rfl, rfl⟩⟩,
          fun env' he => he⟩
    obtain ⟨r, t', hop, hrel⟩ := key
    have hI2 : Inv L F kk real ph
        (upd (upd (upd env av (.data (.seq vs))) h' (.hnd t')) x (.data r)) :=
      (((hI.fresh hav _).fresh hh' _).fresh hx _).mono
        (Nat.le_of_lt (Nat.lt_of_le_of_lt hx hlt2))
    have he2 : (upd (upd (upd env av (.data (.seq vs))) h' (.hnd t')) x (.data r)) h' = .hnd t' := by
      rw [Source.upd_other _ _ hne, Source.upd_same]
    have hI3 := hI2.put1 hL hsg l (hrel _ he2) (fun hh hhv => by
      have : hh = h' := by
        cases hmr : mk.res <;> simp [hmr, Discipline.hvar] at hhv <;> exact hhv
      subst this
      exact ⟨hlt1, (ne_of_lt_le hI.ok.1 hh').symm⟩) h'
    obtain ⟨log, o, hk, hg⟩ := ih hI3 hrest
    refine ⟨?_, o, ?_, hg⟩
    rotate_left
    simp only [ITm.toTm]
    refine SEval.actOk (s' := ()) (d := .seq vs) ?_ ?_
    · rw [obs1 hI.fr, run_args]
      refine run_liftM_ok.2 ?_
      show ((sem c fuel).evals ph rest >>= fun vs => pure (Val.seq vs)) = _
      rw [show (sem c fuel).evals ph rest = .ok vs from hvs]; rfl
    · refine SEval.opOk (t := tr) (t' := t') (r := r) (tr := log) ?_ ?_ ?_
      · rw [Source.upd_other _ _ (ne_of_lt_le hhk hav)]; exact hh
      · rw [obs1 (Source.upd_same _ _ _)]; exact hop
      · refine SEval.actOk (s' := ()) ?_ hk
        simp only [id_eq]
        rw [obs2 hI2.fr (Source.upd_same _ _ _), run_put]
        exact Act.run_pure.2 rfl
  | @opK F k l a recv rest ks mk h av h' x kl ke kk t hsg hm himpl hrecv hclean hav hh' hx hkk _ ih =>
    intro real ph env hI s' hst
    have hS1 : FnsOK c.prog [L.cf0] S := L.single hsg H.ne ▸ H.fns
    have hloc1 : Loc [L.cf0] env F.sh real ph := L.single hsg H.ne ▸ hI.loc
    try simp only [L.single hsg H.ne] at *
    have hL := L.single hsg H.ne
    cases hst with
    | bind hv hcall hmem hrest =>
    rename_i vals succs s1
    obtain ⟨tr, m, kv, vs, rfl, hh, hidx, hkl, hvs⟩ :=
      opK_args (c := c) (fuel := fuel) hS1 hloc1 hrecv hclean (budget - 5) hv
    have hrun := actionProg_indep (s1 := tr) ((call_sem_ok hcall s1).1 hmem)
    obtain ⟨l0, hl0⟩ := hrecv.hvar
    have hhk := (hI.ok.2 l0 h hl0).1
    have hres : (L.den c fuel).res a = mk.res := by simp [Layout.den, hm]
    have key : ∃ r t', (opProg (L.den c fuel) a vs).Run tr (.ok r t') ∧
        ∀ m' env', updatePath [.index kv] m t' = .ok m' → env' h = .hnd m →
          env' av = .data (.seq (kv :: vs)) → env' h' = .hnd m' →
          RelV [L.cf0] env' (instShape mk.res h' h av) s1
            ((if mk.res then Wrap.pair else Wrap.hnd).apply r) := by
      cases hmr : mk.res with
      | true =>
        obtain ⟨t', r, rfl⟩ := H.pair a tr vs _ _ (by rw [hres, hmr]) hrun
        exact ⟨r, t', (opProg_ok _).2 ⟨_, hrun, Or.inl ⟨by rw [hres, hmr], rfl⟩⟩,
          fun m' env' hu hm0 hav' he => ⟨t', r, P, m, kv, vs, m', rfl, rfl,
            hm0, hav', hu, he⟩⟩
      | false =>
        exact ⟨P, s1, (opProg_ok _).2 ⟨_, hrun, Or.inr ⟨by rw [hres, hmr], rfl, rfl⟩⟩,
          fun m' env' hu hm0 hav' he => ⟨m, kv, vs, m', hm0, hav', hu, he⟩⟩
    obtain ⟨r, t', hop, hrel⟩ := key
    obtain ⟨m', hm'⟩ := idxV_put hidx t'
    have hkh' : k ≤ h' := Nat.le_of_lt (Nat.lt_of_le_of_lt hav hh')
    have hkx : k ≤ x := Nat.le_of_lt (Nat.lt_of_le_of_lt hkh' hx)
    have hxkk : x < kk := hkk
    have nxa : x ≠ av := Nat.ne_of_gt (Nat.lt_trans hh' hx)
    have nha : h' ≠ av := Nat.ne_of_gt hh'
    have nxh : x ≠ h' := Nat.ne_of_gt hx
    have hakk : av < kk := Nat.lt_trans hh' (Nat.lt_trans hx hkk)
    have hI2 : Inv L F kk real ph
        (upd (upd (upd env av (.data (.seq (kv :: vs)))) h' (.hnd m')) x (.data r)) :=
      (((hI.fresh hav _).fresh hkh' _).fresh hkx _).mono (Nat.le_of_lt (Nat.lt_of_le_of_lt hkx hkk))
    have hfrk := hI.ok.1
    have hav2 : (upd (upd (upd env av (.data (.seq (kv :: vs)))) h' (.hnd m')) x (.data r)) av =
        .data (.seq (kv :: vs)) := by
      rw [Source.upd_other _ _ nxa.symm, Source.upd_other _ _ nha.symm, Source.upd_same]
    have hh2 : (upd (upd (upd env av (.data (.seq (kv :: vs)))) h' (.hnd m')) x (.data r)) h =
        .hnd m := by
      rw [Source.upd_other _ _ (ne_of_lt_le hhk hkx), Source.upd_other _ _ (ne_of_lt_le hhk hkh'),
        Source.upd_other _ _ (ne_of_lt_le hhk hav)]
      exact hh
    have hh'2 : (upd (upd (upd env av (.data (.seq (kv :: vs)))) h' (.hnd m')) x (.data r)) h' =
        .hnd m' := by
      rw [Source.upd_other _ _ nxh.symm, Source.upd_same]
    obtain ⟨s0, ty0, ty0', -, -, -, hkd⟩ := hrecv
    have hIk := hI2.key kl ⟨hakk, (ne_of_lt_le hfrk hav).symm⟩ hkd
      (fun v hv => by rw [hkl] at hv; cases hv; exact ⟨vs, hav2⟩)
    have hI3 := hIk.put1 hL hsg l (hrel m' _ hm' hh2 hav2 hh'2) (fun hh hhv => by
      have hmem : hh = h' ∨ hh = h ∨ hh = av := by
        cases hmr : mk.res <;> simp [instShape, hmr, Discipline.hvar] at hhv <;> exact hhv
      rcases hmem with rfl | rfl | rfl
      · exact ⟨Nat.lt_trans hx hkk, (ne_of_lt_le hfrk hkh').symm⟩
      · exact ⟨Nat.lt_of_lt_of_le hhk (Nat.le_of_lt (Nat.lt_of_le_of_lt hkx hkk)),
          fun he => absurd (he ▸ hI.ok.2 l0 _ hl0).2 (by simp)⟩
      · exact ⟨Nat.lt_trans hh' (Nat.lt_trans hx hkk), (ne_of_lt_le hfrk hav).symm⟩) h'
    obtain ⟨log, o, hk, hg⟩ := ih hI3 hrest
    refine ⟨?_, o, ?_, hg⟩
    rotate_left
    simp only [ITm.toTm]
    refine SEval.actOk (s' := ()) (d := .seq (kv :: vs)) ?_ ?_
    · rw [obs1 hI.fr, run_args]
      refine run_liftM_ok.2 ?_
      show ((sem c fuel).evals ph (ke :: rest) >>= fun vs => pure (Val.seq vs)) = _
      rw [show (sem c fuel).evals ph (ke :: rest) = .ok (kv :: vs) from hvs]; rfl
    · refine SEval.opOk (t := m) (t' := m') (r := r) (tr := log) ?_ ?_ ?_
      · rw [Source.upd_other _ _ (ne_of_lt_le hhk hav)]; exact hh
      · rw [obs1 (Source.upd_same _ _ _)]
        show ((hd (L.den c fuel)) Val (OpE.call (mk.iface, mk.op) [.index kv] vs)).Run m (.ok r m')
        rw [hd_callK himpl]
        exact (opAt_ok _).2 ⟨tr, t', hidx, hop, hm'⟩
      · refine SEval.actOk (s' := ()) ?_ hk
        simp only [id_eq]
        rw [obs2 hI2.fr (Source.upd_same _ _ _), run_put]
        exact Act.run_pure.2 rfl
  | @opI F k l a recv rest ks mk h h₀ av₀ av h' x kk t hsg hm himpl hrecv hclean hav hh' hx hkk _ ih =>
    intro real ph env hI s' hst
    have hS1 : FnsOK c.prog [L.cf0] S := L.single hsg H.ne ▸ H.fns
    have hloc1 : Loc [L.cf0] env F.sh real ph := L.single hsg H.ne ▸ hI.loc
    try simp only [L.single hsg H.ne] at *
    have hL := L.single hsg H.ne
    cases hst with
    | bind hv hcall hmem hrest =>
    rename_i vals succs s1
    obtain ⟨tr, m, m₀, kv, krest, vs, rfl, hh, hm₀, hav₀, hup, hidx, hvs⟩ :=
      opI_args (c := c) (fuel := fuel) hS1 hloc1 hrecv hclean (budget - 5) hv
    have hrun := actionProg_indep (s1 := tr) ((call_sem_ok hcall s1).1 hmem)
    obtain ⟨l0, hl0, hl0₀, hl0a⟩ := hrecv.hvar
    have hhk := (hI.ok.2 l0 h hl0).1
    have hh₀k := (hI.ok.2 l0 h₀ hl0₀).1
    have ha₀k := (hI.ok.2 l0 av₀ hl0a).1
    have hres : (L.den c fuel).res a = mk.res := by simp [Layout.den, hm]
    have key : ∃ r t', (opProg (L.den c fuel) a vs).Run tr (.ok r t') ∧
        ∀ m' env', updatePath [.index kv] m₀ t' = .ok m' → env' h₀ = .hnd m₀ →
          env' av₀ = .data (.seq (kv :: krest)) → env' h' = .hnd m' →
          RelV [L.cf0] env' (instShape mk.res h' h₀ av₀) s1
            ((if mk.res then Wrap.pair else Wrap.hnd).apply r) := by
      cases hmr : mk.res with
      | true =>
        obtain ⟨t', r, rfl⟩ := H.pair a tr vs _ _ (by rw [hres, hmr]) hrun
        exact ⟨r, t', (opProg_ok _).2 ⟨_, hrun, Or.inl ⟨by rw [hres, hmr], rfl⟩⟩,
          fun m' env' hu hm0 hav' he => ⟨t', r, P, m₀, kv, krest, m', rfl, rfl,
            hm0, hav', hu, he⟩⟩
      | false =>
        exact ⟨P, s1, (opProg_ok _).2 ⟨_, hrun, Or.inr ⟨by rw [hres, hmr], rfl, rfl⟩⟩,
          fun m' env' hu hm0 hav' he => ⟨m₀, kv, krest, m', hm0, hav', hu, he⟩⟩
    obtain ⟨r, t', hop, hrel⟩ := key
    obtain ⟨m', hm'⟩ := idxV_put hidx t'
    have hkh' : k ≤ h' := Nat.le_of_lt (Nat.lt_of_le_of_lt hav hh')
    have hkx : k ≤ x := Nat.le_of_lt (Nat.lt_of_le_of_lt hkh' hx)
    have nxh : x ≠ h' := Nat.ne_of_gt hx
    have hI2 : Inv L F kk real ph
        (upd (upd (upd env av (.data (.seq (kv :: vs)))) h' (.hnd m')) x (.data r)) :=
      (((hI.fresh hav _).fresh hkh' _).fresh hkx _).mono (Nat.le_of_lt (Nat.lt_of_le_of_lt hkx hkk))
    have hfrk := hI.ok.1
    have old : ∀ y, y < k → ∀ w,
        (upd (upd (upd env av (.data (.seq (kv :: vs)))) h' (.hnd m')) x (.data r)) y = w ↔
          env y = w := by
      intro y hy w
      rw [Source.upd_other _ _ (ne_of_lt_le hy hkx), Source.upd_other _ _ (ne_of_lt_le hy hkh'),
        Source.upd_other _ _ (ne_of_lt_le hy hav)]
    have hh'2 : (upd (upd (upd env av (.data (.seq (kv :: vs)))) h' (.hnd m')) x (.data r)) h' =
        .hnd m' := by
      rw [Source.upd_other _ _ nxh.symm, Source.upd_same]
    have hI3 := hI2.put1 hL hsg l (hrel m' _ (updK_updK hup hm') ((old _ hh₀k _).2 hm₀)
      ((old _ ha₀k _).2 hav₀) hh'2) (fun hh hhv => by
      have hmem : hh = h' ∨ hh = h₀ ∨ hh = av₀ := by
        cases hmr : mk.res <;> simp [instShape, hmr, Discipline.hvar] at hhv <;> exact hhv
      rcases hmem with rfl | rfl | rfl
      · exact ⟨Nat.lt_trans hx hkk, (ne_of_lt_le hfrk hkh').symm⟩
      · exact ⟨Nat.lt_of_lt_of_le hh₀k (Nat.le_of_lt (Nat.lt_of_le_of_lt hkx hkk)),
          fun he => absurd (he ▸ hI.ok.2 l0 _ hl0₀).2 (by simp)⟩
      · exact ⟨Nat.lt_of_lt_of_le ha₀k (Nat.le_of_lt (Nat.lt_of_le_of_lt hkx hkk)),
          fun he => absurd (he ▸ hI.ok.2 l0 _ hl0a).2 (by simp)⟩) h'
    obtain ⟨log, o, hk, hg⟩ := ih hI3 hrest
    refine ⟨?_, o, ?_, hg⟩
    rotate_left
    simp only [ITm.toTm]
    refine SEval.actOk (s' := ()) (d := .seq (kv :: vs)) ?_ ?_
    · rw [obs2 hI.fr hav₀, run_argsK]
      refine run_liftM_ok.2 ?_
      show ((sem c fuel).evals ph rest >>= fun vs => pure (Val.seq (kv :: vs))) = _
      rw [show (sem c fuel).evals ph rest = .ok vs from hvs]; rfl
    · refine SEval.opOk (t := m) (t' := m') (r := r) (tr := log) ?_ ?_ ?_
      · rw [Source.upd_other _ _ (ne_of_lt_le hhk hav)]; exact hh
      · rw [obs1 (Source.upd_same _ _ _)]
        show ((hd (L.den c fuel)) Val (OpE.call (mk.iface, mk.op) [.index kv] vs)).Run m (.ok r m')
        rw [hd_callK himpl]
        exact (opAt_ok _).2 ⟨tr, t', hidx, hop, hm'⟩
      · refine SEval.actOk (s' := ()) ?_ hk
        simp only [id_eq]
        rw [obs2 hI2.fr (Source.upd_same _ _ _), run_put]
        exact Act.run_pure.2 rfl
  | @call F k l a args s ks callee h av fr' h' x kb kk body t hargs hs hlv hclean hcal hct hav hfr hkb
      _ hh' hx hne hlt1 hlt2 _ ihb ihk =>
    intro real ph env hI s' hst
    obtain ⟨ty, rest, rfl⟩ := hargs
    cases hst with
    | bind hv hcall hmem hrest =>
    rename_i vals succs s1
    have hr : RelM _ ((sem c fuel).evals real (.mk (.local_ s) ty :: rest))
        ((sem c fuel).evals ph (.mk (.local_ s) ty :: rest)) :=
      call_args_rel (c := c) (fuel := fuel) H.fns hI.loc hs (by simpa using hclean) (budget - 3) ty
    rw [hv] at hr
    cases hp : (sem c fuel).evals ph (.mk (.local_ s) ty :: rest) with
    | error er => rw [hp] at hr; exact hr.elim
    | ok vp =>
      rw [hp] at hr
      obtain ⟨t0, T, fs, vs, he, hlt, rfl, rfl⟩ := hr
      have hact : c.prog.actions[a]? = some callee := by rw [H.prog]; exact hcal
      obtain ⟨har, hbody⟩ := (actionProg_ok hact).1 ((call_sem_ok hcall s1).1 hmem)
      have har' : Arity callee (.struct T fs :: vs) := har
      have hhk := (hI.ok.2 s h (by rw [hs]; simp [Discipline.hvar])).1
      have he2 : (upd (upd env av (.data (.seq (.struct T fs :: vs)))) fr'
          (.data (encEnv (Env.ofArgs (.struct T fs :: vs) callee.locals.length)))) h = .hnd t0 := by
        rw [Source.upd_other _ _ (ne_of_lt_le hhk (Nat.le_of_lt (Nat.lt_of_le_of_lt hav hfr))),
          Source.upd_other _ _ (ne_of_lt_le hhk hav)]
        exact he
      have hhkb : h < kb := Nat.lt_trans (Nat.lt_of_lt_of_le hhk hav) (Nat.lt_trans hfr hkb)
      have hIb : Inv L { fr := fr', sh := [(0, .st h)], live := h } kb _ _ _ :=
        ⟨rfl, ⟨hkb, fun l0 hh hl0 => by
          cases hvar_callee hl0
          exact ⟨hhkb, ne_of_lt_le hhk (Nat.le_of_lt (Nat.lt_of_le_of_lt hav hfr))⟩⟩,
          ofArgs_loc he2 hlt _, hndOK_callee _ _, Source.upd_same _ _ _,
          CurOK.start rfl hhkb (ne_of_lt_le hhk (Nat.le_of_lt (Nat.lt_of_le_of_lt hav hfr)))
            (Source.upd_other _ _ (ne_of_lt_le hhk (Nat.le_of_lt (Nat.lt_of_le_of_lt hav hfr))) ▸ he2)
            (hI.tupOf H.ne hlv he)⟩
      obtain ⟨log1, o1, hk1, T1, fs1, t1, rfl, hlt1', rfl, htup1⟩ := ihb hIb hbody
      have hI2 : Inv L F kk real ph
          (upd (upd (upd env av (.data (.seq (.struct T fs :: vs)))) h' (.hnd t1)) x
            (.data (.struct T1 fs1))) :=
        (((hI.fresh hav _).fresh hh' _).fresh hx _).mono
          (Nat.le_of_lt (Nat.lt_of_le_of_lt hx hlt2))
      have he3 : (upd (upd (upd env av (.data (.seq (.struct T fs :: vs)))) h' (.hnd t1)) x
            (.data (.struct T1 fs1))) h' = .hnd t1 := by
        rw [Source.upd_other _ _ hne, Source.upd_same]
      have hI3 := hI2.callPut l (T1 := T1) he3 hlt1' hlt1 (ne_of_lt_le hI.ok.1 hh').symm htup1
      obtain ⟨log2, o, hk2, hg⟩ := ihk hI3 hrest
      refine ⟨log1 ++ log2, o, ?_, hg⟩
      simp only [ITm.toTm]
      refine SEval.actOk (s' := ()) (d := .seq (.struct T fs :: vs)) ?_ ?_
      · rw [obs1 hI.fr, run_args]
        refine run_liftM_ok.2 ?_
        show ((sem c fuel).evals ph _ >>= fun vs => pure (Val.seq vs)) = _
        rw [hp]; rfl
      · refine SEval.bndOk (s' := ()) (d := .struct T1 fs1) (t' := t1) ?_ ?_
        · refine SEval.actOk (s' := ())
            (d := encEnv (Env.ofArgs (.struct T fs :: vs) callee.locals.length)) ?_ hk1
          rw [obs1 (Source.upd_same _ _ _), run_frame]
          exact run_liftM_ok.2 (frameOf_ok hact har')
        · refine SEval.actOk (s' := ()) ?_ hk2
          rw [obs2 hI2.fr (Source.upd_same _ _ _), run_put]
          exact Act.run_pure.2 rfl
  | @ctor F k l a ks h t hsg hct ha _ _ =>
    intro real ph env hI
    rw [hI.ct] at hct
    cases hct
  | @mctor F k l a args ks mk h cs rest t hm hmk hnew hct hb hl hnd _ _ =>
    intro real ph env hI
    rw [hI.ct] at hct
    cases hct
  | @myLoc F k e s h x hm he hs hl hx =>
    intro real ph env hI s' hst
    cases hst with
    | yield hev =>
    obtain ⟨ty, rfl⟩ := exprKind_eq he
    obtain ⟨xs, hxs, hlen, hsim⟩ := myLoc_sim (c := c) (fuel := fuel) (ty := ty) hm hI hs hl
    have hhx : h ≠ x := ne_of_lt_le (hI.ok.2 s h (by rw [hs]; simp [hvar])).1 hx
    exact yterm_fwd ob hI.fr hxs hhx (TupOK.of_multi hlen) hsim hev
  | @myUpd F k e s ty ups h₀ x cs done hm he hs hsi hu hd hx =>
    intro real ph env hI s' hst
    cases hst with
    | yield hev =>
    obtain ⟨ty', rfl⟩ := exprKind_eq he
    obtain ⟨xs, htl, hlen, hlk⟩ := hI.liveTup hm
    have hsim := myUpd_sim (fuel := fuel) (ty := ty) (ty' := ty') H.fns H.nodup hm hI.cur hI.loc htl hs hsi hu hd
    exact yterm_fwd ob hI.fr htl (ne_of_lt_le hlk hx) (TupOK.of_multi hlen) hsim hev
  | @myStruct F k e T fs fills x t hm he hT hct hfs hl hx hfl =>
    intro real ph env hI s' hst
    cases hst with
    | yield hev =>
    obtain ⟨ws, xs, zs, hp, hlv, hok, hg⟩ := myStruct_setup H.fns H.nodup hm hI he hfs hl hev
    obtain ⟨-, -, -, hlk⟩ := hI.liveTup hm
    have hxs : x < x + 1 := Nat.lt_succ_self x
    obtain ⟨log, hk⟩ := mfills_fwd ob hm hp hfl hI.fr
      (Nat.lt_of_lt_of_le hI.ok.1 (Nat.le_trans hx (Nat.le_succ x))) hxs
      (Nat.lt_of_lt_of_le hlk (Nat.le_trans hx (Nat.le_succ x))) (ne_of_lt_le hlk hx) hlv hok
    exact ⟨log, _, hk, hg⟩
  | @mop F k l a recv rest ks mk cc h how av h' x kk t hm hmk hnew himpl hr hclean hav hh' hx hkk _ ih =>
    intro real ph env hI s' hst
    cases hst with
    | bind hv hcall hmem hrest =>
    rename_i vals succs s1
    obtain ⟨tr, vs, d, xs, q, hcc, rfl, hargs, hcmd, hlv, hread, hq, hfin⟩ :=
      mop_core ob H.fns H.nodup hm hI hr hclean hv
    have hrun := actionProg_indep (s1 := tr) ((call_sem_ok hcall s1).1 hmem)
    have hres : (L.den c fuel).res a = mk.res := by simp [Layout.den, hmk]
    have key : ∃ r t', (opProg (L.den c fuel) a vs).Run tr (.ok r t') ∧
        s1 = if mk.res then .tuple [t', r] else t' := by
      cases hmr : mk.res with
      | true =>
        obtain ⟨t', r, rfl⟩ := H.pair a tr vs _ _ (by rw [hres, hmr]) hrun
        exact ⟨r, t', (opProg_ok _).2 ⟨_, hrun, Or.inl ⟨by rw [hres, hmr], rfl⟩⟩, rfl⟩
      | false =>
        exact ⟨P, s1, (opProg_ok _).2 ⟨_, hrun, Or.inr ⟨by rw [hres, hmr], rfl, rfl⟩⟩, rfl⟩
    obtain ⟨r, t', hop, hs1⟩ := key
    obtain ⟨mq, hmq⟩ := upd_exists hq hread t'
    have hI3 := hfin l mk.res av h' x kk t' r mq hav hh' hx hkk hmq
    rw [← hs1] at hI3
    obtain ⟨hI2, -, -, -⟩ := hI.opEnv hav hh' hx hkk d (.tuple (xs.set cc mq)) r
    obtain ⟨-, -, -, hlk⟩ := hI.liveTup hm
    obtain ⟨log, o, hk, hg⟩ := ih hI3 hrest
    refine ⟨?_, o, ?_, hg⟩
    rotate_left
    simp only [ITm.toTm]
    refine SEval.actOk (s' := ()) (d := d) ?_ ?_
    · rw [hargs]; exact run_liftM_ok.2 rfl
    · refine SEval.opOk (t := Val.tuple xs) (t' := Val.tuple (xs.set cc mq)) (r := r) (tr := log) ?_ ?_ ?_
      · rw [Source.upd_other _ _ (ne_of_lt_le hlk hav)]; exact hlv
      · rw [obs1 (Source.upd_same _ _ _), hcmd, hd_callP himpl]
        exact (opAt_comp _ hcc).2 ⟨tr, t', mq, hread, hop, hmq, rfl⟩
      · refine SEval.actOk (s' := ()) ?_ hk
        simp only [id_eq]
        rw [obs2 hI2.fr (Source.upd_same _ _ _), run_put]
        exact Act.run_pure.2 rfl

/-- **Runs are successors, unless the step can fail.** A run of a step's term, from a frame
under the invariant, is good for a successor of the step, or the step has a failing run. -/
theorem tr_bwd (H : Hyp L c fuel S) {s : Step} {t : ITm} (h : Tr L S F k s t) :
    ∀ {real ph : SpockIR.Env} {env : CEnv}, Inv L F k real ph env →
    ∀ {log : List (Event OpE)} {o : Out Unit Err (Val × Val)},
    SEval (hd (L.den c fuel)) ob (t.toTm (L.den c fuel)) env () log o →
    (∃ e, Steps (sem c fuel) real s (.error e)) ∨
      ∃ s', Good L o s' ∧ Steps (sem c fuel) real s (.ok s') := by
  induction h with
  | @rdIte F k cnd nm recv rest hv pre av x b st se t e hrc hrd hcl hav hx hb _ _ iht ihe =>
    intro real ph env hI log o hs
    cases hev : (sem c fuel).eval real cnd with
    | error er => exact Or.inl ⟨er, .iteErr (by rw [hev]; rfl)⟩
    | ok v =>
    obtain ⟨m, vs, hm, hvs, hrr⟩ := read_ok H hI hrc hrd hcl hev
    have hm1 : upd env av (.data (.seq vs)) hv = .hnd m := by
      rw [Source.upd_other _ _ (ne_of_lt_le (hrd.lt hI) hav)]; exact hm
    have hX : upd (upd env av (.data (.seq vs))) hv (.hnd m) = upd env av (.data (.seq vs)) := by
      rw [← hm1]; exact Source.upd_self _ _
    have hxk : k ≤ x := Nat.le_of_lt (Nat.lt_of_le_of_lt hav hx)
    have hIX : Inv L F k real ph (upd (upd env av (.data (.seq vs))) x (.data v)) :=
      (hI.fresh hav _).fresh hxk _
    simp only [ITm.toTm] at hs
    rcases seval_act_iff.1 hs with ⟨d, ha, hk⟩ | ⟨er, ha, -, rfl⟩
    rotate_left
    · rw [obs1 hI.fr, run_rargs] at ha
      have h0 := M.bind_pure_err (run_liftM_err.1 ha)
      change evalsF (budget - 2) c fuel ph rest = .error er at h0
      rw [hvs] at h0; cases h0
    rw [obs1 hI.fr, run_rargs] at ha
    obtain ⟨vs', hvs', hd0⟩ := M.bind_ok (run_liftM_ok.1 ha)
    change evalsF (budget - 2) c fuel ph rest = .ok vs' at hvs'
    rw [hvs] at hvs'; cases hvs'; cases hd0
    obtain ⟨t0, ht0, hrun⟩ := seval_op_inv hk
    rw [hm1] at ht0; cases ht0
    rcases hrun with ⟨r, t', tr', hop, hk2⟩ | ⟨er, t', hop, -⟩
    rotate_left
    · rw [obs1 (Source.upd_same _ _ _), opArgs_seq] at hop
      cases hd_read_inv _ hrr hop
    rw [obs1 (Source.upd_same _ _ _), opArgs_seq] at hop
    cases hd_read_inv _ hrr hop
    rw [hX] at hk2
    simp only [id_eq] at hk2
    rcases seval_act_iff.1 hk2 with ⟨d2, ha2, hk3⟩ | ⟨er, ha2, -, rfl⟩
    · rw [obs1 (Source.upd_same _ _ _), run_asBool] at ha2
      obtain ⟨bv, hbv, hd2⟩ := M.bind_ok (run_liftM_ok.1 ha2)
      cases hd2
      have hbv' : (do (← (sem c fuel).eval real cnd).asBool) = .ok bv := by
        rw [hev]; exact hbv
      have hI' : Inv L F (b + 1) real ph
          (upd (upd (upd env av (.data (.seq vs))) x (.data v)) b (.data (.bool bv))) :=
        (hIX.fresh (Nat.le_of_lt (Nat.lt_of_le_of_lt hxk hb)) _).mono
          (Nat.le_succ_of_le (Nat.le_of_lt (Nat.lt_of_le_of_lt hxk hb)))
      rcases seval_ite_inv hk3 with ⟨hp, he⟩ | ⟨hp, he⟩
      · rw [Source.upd_same] at hp
        have hbt : bv = true := hp
        subst hbt
        rcases iht hI' he with ⟨e', he'⟩ | ⟨s', hg, hst⟩
        · exact Or.inl ⟨e', .ite hbv' he'⟩
        · exact Or.inr ⟨s', hg, .ite hbv' hst⟩
      · rw [Source.upd_same] at hp
        have hbf : bv = false := hp
        subst hbf
        rcases ihe hI' he with ⟨e', he'⟩ | ⟨s', hg, hst⟩
        · exact Or.inl ⟨e', .ite hbv' he'⟩
        · exact Or.inr ⟨s', hg, .ite hbv' hst⟩
    · rw [obs1 (Source.upd_same _ _ _), run_asBool] at ha2
      have hbv := M.bind_pure_err (run_liftM_err.1 ha2)
      exact Or.inl ⟨er, .iteErr (by rw [hev]; exact hbv)⟩
  | @rdLet F k l v nm recv rest hv pre av x ks t hrc hrd hcl hav hx _ ih =>
    intro real ph env hI log o hs
    cases hev : (sem c fuel).eval real v with
    | error er => exact Or.inl ⟨er, .letErr hev⟩
    | ok y =>
    obtain ⟨m, vs, hm, hvs, hrr⟩ := read_ok H hI hrc hrd hcl hev
    have hm1 : upd env av (.data (.seq vs)) hv = .hnd m := by
      rw [Source.upd_other _ _ (ne_of_lt_le (hrd.lt hI) hav)]; exact hm
    have hX : upd (upd env av (.data (.seq vs))) hv (.hnd m) = upd env av (.data (.seq vs)) := by
      rw [← hm1]; exact Source.upd_self _ _
    have hxk : k ≤ x := Nat.le_of_lt (Nat.lt_of_le_of_lt hav hx)
    have hIX : Inv L F k real ph (upd (upd env av (.data (.seq vs))) x (.data y)) :=
      (hI.fresh hav _).fresh hxk _
    simp only [ITm.toTm] at hs
    rcases seval_act_iff.1 hs with ⟨d, ha, hk⟩ | ⟨er, ha, -, rfl⟩
    rotate_left
    · rw [obs1 hI.fr, run_rargs] at ha
      have h0 := M.bind_pure_err (run_liftM_err.1 ha)
      change evalsF (budget - 2) c fuel ph rest = .error er at h0
      rw [hvs] at h0; cases h0
    rw [obs1 hI.fr, run_rargs] at ha
    obtain ⟨vs', hvs', hd0⟩ := M.bind_ok (run_liftM_ok.1 ha)
    change evalsF (budget - 2) c fuel ph rest = .ok vs' at hvs'
    rw [hvs] at hvs'; cases hvs'; cases hd0
    obtain ⟨t0, ht0, hrun⟩ := seval_op_inv hk
    rw [hm1] at ht0; cases ht0
    rcases hrun with ⟨r, t', tr', hop, hk2⟩ | ⟨er, t', hop, -⟩
    rotate_left
    · rw [obs1 (Source.upd_same _ _ _), opArgs_seq] at hop
      cases hd_read_inv _ hrr hop
    rw [obs1 (Source.upd_same _ _ _), opArgs_seq] at hop
    cases hd_read_inv _ hrr hop
    rw [hX] at hk2
    simp only [id_eq] at hk2
    have hI' := (hIX.put l (shp := .data) (v := y) (w := y) rfl
      (fun hh hhv => by simp [Discipline.hvar] at hhv)).mono (Nat.le_succ_of_le hxk)
    rcases seval_act_iff.1 hk2 with ⟨d2, ha2, hk3⟩ | ⟨er, ha2, -, rfl⟩
    · rw [obs2 hIX.fr (Source.upd_same _ _ _), run_put] at ha2
      cases Act.run_pure.1 ha2
      rcases ih hI' hk3 with ⟨e', he'⟩ | ⟨s', hg, hst⟩
      · exact Or.inl ⟨e', .let_ hev he'⟩
      · exact Or.inr ⟨s', hg, .let_ hev hst⟩
    · rw [obs2 hIX.fr (Source.upd_same _ _ _), run_put] at ha2
      cases Act.run_pure.1 ha2
  | @keyed F k e0 t0 hsg hky =>
    intro real ph env hI log o hs
    have hS1 : FnsOK c.prog [L.cf0] S := L.single hsg H.ne ▸ H.fns
    have hloc1 : Loc [L.cf0] env F.sh real ph := L.single hsg H.ne ▸ hI.loc
    try simp only [L.single hsg H.ne] at *
    have hL := L.single hsg H.ne
    cases hky with
    | @upd b ke v ups kl hl h1 h0 av x c' he hke hv hsl hsk hy hx =>
      rw [hL] at hy
      obtain ⟨ty, rfl⟩ := exprKind_eq he
      simp only [ITm.toTm] at hs
      have hr : RelM (RelV [L.cf0] env (.st h0))
          (evalF (budget - 4 + 3) c fuel real (.mk (.update b ups) ty))
          (evalF (budget - 4 + 3) c fuel ph (.mk (.update b ups) ty)) :=
        yield_rel hS1 hy hloc1 (budget - 4) fuel
      have hhx : h1 ≠ x := ne_of_lt_le (hI.ok.2 hl h1 (by rw [hsl]; simp [Discipline.hvar])).1 hx
      rcases seval_act_iff.1 hs with ⟨d, ha, hk⟩ | ⟨er, ha, -, rfl⟩
      · rw [obs1 hI.fr, run_val] at ha
        have hp : evalF (budget - 4 + 3) c fuel ph (.mk (.update b ups) ty) = .ok d :=
          run_liftM_ok.1 ha
        rw [hp] at hr
        cases hre : evalF (budget - 4 + 3) c fuel real (.mk (.update b ups) ty) with
        | error er => rw [hre] at hr; exact hr.elim
        | ok cr =>
          rw [hre] at hr
          cases hst : upStep (budget - 4 + 1 + 1) c fuel real ([.field L.cf0, .index ke], v) cr with
          | error er =>
            refine Or.inl ⟨er, .yieldErr ?_⟩
            show evalF (budget - 4 + 3) c fuel real _ = _
            rw [evalF_updK, hre]; exact hst
          | ok s' =>
            have hrel := upStepK_ok hke hv hsl hsk hloc1 (budget - 4 + 1) fuel hr hst
            obtain ⟨t0, T, fs, he1, rfl, hlt, rfl⟩ := RelV.st_one.1 hrel
            obtain ⟨t1, hh, rfl⟩ := seval_ret_inv hk
            rw [Source.upd_other _ _ hhx, he1] at hh
            cases hh
            refine Or.inr ⟨_, (Good.one hL).2 ⟨T, fs, t0, ?_, hlt, rfl⟩, .yield ?_⟩
            · rw [Source.upd_same]; rfl
            · show evalF (budget - 4 + 3) c fuel real _ = _
              rw [evalF_updK, hre]; exact hst
      · rw [obs1 hI.fr, run_val] at ha
        have hp : evalF (budget - 4 + 3) c fuel ph (.mk (.update b ups) ty) = .error er :=
          run_liftM_err.1 ha
        rw [hp] at hr
        cases hre : evalF (budget - 4 + 3) c fuel real (.mk (.update b ups) ty) with
        | ok v => rw [hre] at hr; exact hr.elim
        | error er' =>
          refine Or.inl ⟨er', .yieldErr ?_⟩
          show evalF (budget - 4 + 3) c fuel real _ = _
          rw [evalF_updK, hre]; rfl
    | @fill cx body t fs ml hl d h m he hc hcx hb hne hdD hy hm =>
      rw [hL] at hy hdD
      obtain ⟨ty, rfl⟩ := exprKind_eq he
      obtain ⟨hsh, hclean⟩ := fill_form hc hb hy
      obtain ⟨tH, hH⟩ := hI.hd hl h hsh
      have hcx' := mapOf_fill hS1 hloc1 hcx hb hne hsh hdD hH (budget - 5) fuel
      have hr := struct_fill (t := tH) hS1 hloc1 he hc (budget - 4) fuel hcx' hclean
      cases hre : evalF (budget - 4 + 3) c fuel real (.mk (.struct t fs) ty) with
      | error er => exact Or.inl ⟨er, .yieldErr hre⟩
      | ok s' =>
        rw [hre] at hr
        cases hp : evalF (budget - 4 + 3) c fuel ph (.mk (.struct t fs) ty) with
        | error er => rw [hp] at hr; exact hr.elim
        | ok w =>
          rw [hp] at hr
          obtain ⟨ws, es, rfl, hlw, -, hpc, rfl⟩ := hr
          have hpc3 : evalF (budget - 4 + 3) c fuel ph cx = .ok (.map es) :=
            evalF_mono (h := by omega) (hr := hpc) (hb := fun ⟨_, _, h⟩ => by cases h)
          have hhk : h < k := (hI.ok.2 hl h (by rw [hsh]; simp [Discipline.hvar])).1
          have hfrk := hI.ok.1
          simp only [ITm.toTm] at hs
          rcases seval_act_iff.1 hs with ⟨d0, ha, hk⟩ | ⟨er, ha, -, rfl⟩
          · rw [obs1 hI.fr, run_val] at ha
            have hd0 : evalF (budget - 4 + 3) c fuel ph cx = .ok d0 := run_liftM_ok.1 ha
            rw [hpc3] at hd0
            cases hd0
            obtain ⟨t0', hh0, hcase⟩ := seval_op_inv hk
            rw [Source.upd_other _ _ (ne_of_lt_le hhk hm), hH] at hh0
            cases hh0
            rw [obs1 (Source.upd_same _ _ _)] at hcase
            rcases hcase with ⟨r, t', tr', hc2, hk2⟩ | ⟨e, t', hc2, rfl⟩
            · cases fill_run_inv _ es tH hc2
              have hfr : (upd (upd (upd env m (.data (.map es))) (m + 1) (.hnd (fillMap es tH)))
                  (m + 2) (.data (id P))) F.fr = .data (encEnv ph) := by
                rw [Source.upd_other _ _ (ne_of_lt_le hfrk (show k ≤ m + 2 by omega)),
                  Source.upd_other _ _ (ne_of_lt_le hfrk (show k ≤ m + 1 by omega)),
                  Source.upd_other _ _ (ne_of_lt_le hfrk hm)]
                exact hI.fr
              rcases seval_act_iff.1 hk2 with ⟨d3, ha3, hk3⟩ | ⟨er, ha3, -, rfl⟩
              · rw [obs1 hfr, run_val] at ha3
                have hd3 : evalF (budget - 4 + 3) c fuel ph (.mk (.struct t fs) ty) = .ok d3 :=
                  run_liftM_ok.1 ha3
                rw [hp] at hd3
                cases hd3
                obtain ⟨t1, hh, rfl⟩ := seval_ret_inv hk3
                rw [Source.upd_other _ _ (Nat.ne_of_lt (Nat.add_lt_add_left (by decide : 1 < 3) m)),
                  Source.upd_other _ _ (Nat.ne_of_lt (Nat.add_lt_add_left (by decide : 1 < 2) m)),
                  Source.upd_same] at hh
                cases hh
                refine Or.inr ⟨_, (Good.one hL).2 ⟨t, ws, fillMap es tH, ?_, hlw, rfl⟩, .yield hre⟩
                rw [Source.upd_same]; rfl
              · rw [obs1 hfr, run_val] at ha3
                have hd3 : evalF (budget - 4 + 3) c fuel ph (.mk (.struct t fs) ty) = .error er :=
                  run_liftM_err.1 ha3
                rw [hp] at hd3
                cases hd3
            · cases fill_run_inv _ es tH hc2
          · rw [obs1 hI.fr, run_val] at ha
            have hd0 : evalF (budget - 4 + 3) c fuel ph cx = .error er := run_liftM_err.1 ha
            rw [hpc3] at hd0
            cases hd0
  | @yield F k e h x hsg hy hx =>
    intro real ph env hI log o hs
    have hS1 : FnsOK c.prog [L.cf0] S := L.single hsg H.ne ▸ H.fns
    have hloc1 : Loc [L.cf0] env F.sh real ph := L.single hsg H.ne ▸ hI.loc
    try simp only [L.single hsg H.ne] at *
    have hL := L.single hsg H.ne
    simp only [ITm.toTm] at hs
    have hr : RelM (RelV [L.cf0] env (.st h)) ((sem c fuel).eval real e) ((sem c fuel).eval ph e) :=
      yield_rel hS1 hy hloc1 (budget - 4) fuel
    obtain ⟨l0, hl0⟩ := hy.hvar
    have hhx : h ≠ x := ne_of_lt_le (hI.ok.2 l0 h hl0).1 hx
    rcases seval_act_iff.1 hs with ⟨d, ha, hk⟩ | ⟨er, ha, -, rfl⟩
    · rw [obs1 hI.fr, run_val] at ha
      have hp : (sem c fuel).eval ph e = .ok d := run_liftM_ok.1 ha
      rw [hp] at hr
      cases hre : (sem c fuel).eval real e with
      | error er => rw [hre] at hr; exact hr.elim
      | ok v =>
        rw [hre] at hr
        obtain ⟨t0, T, fs, he, rfl, hlt, rfl⟩ := RelV.st_one.1 hr
        obtain ⟨t1, hh, rfl⟩ := seval_ret_inv hk
        rw [Source.upd_other _ _ hhx, he] at hh
        cases hh
        refine Or.inr ⟨_, (Good.one hL).2 ⟨T, fs, t0, ?_, hlt, rfl⟩, .yield hre⟩
        rw [Source.upd_same]
        rfl
    · rw [obs1 hI.fr, run_val] at ha
      have hp : (sem c fuel).eval ph e = .error er := run_liftM_err.1 ha
      rw [hp] at hr
      cases hre : (sem c fuel).eval real e with
      | ok v => rw [hre] at hr; exact hr.elim
      | error er' => exact Or.inl ⟨er', .yieldErr hre⟩
  | stop =>
    intro real ph env hI log o hs
    simp only [ITm.toTm] at hs
    rcases seval_act_iff.1 hs with ⟨d, ha, _⟩ | ⟨er, ha, _⟩
    · obtain ⟨i, hi, _⟩ := (run_choice _ _ _).1 ha; exact absurd hi (Nat.not_lt_zero _)
    · obtain ⟨i, hi, _⟩ := (run_choice _ _ _).1 ha; exact absurd hi (Nat.not_lt_zero _)
  | anyNil =>
    intro real ph env hI log o hs
    simp only [ITm.toTm] at hs
    rcases seval_act_iff.1 hs with ⟨d, ha, _⟩ | ⟨er, ha, _⟩
    · obtain ⟨i, hi, _⟩ := (run_choice _ _ _).1 ha; exact absurd hi (Nat.not_lt_zero _)
    · obtain ⟨i, hi, _⟩ := (run_choice _ _ _).1 ha; exact absurd hi (Nat.not_lt_zero _)
  | @let_ F k l v ks shp t hl _ ih =>
    intro real ph env hI log o hs
    simp only [ITm.toTm] at hs
    have hr : RelM (RelV L.cf env shp) ((sem c fuel).eval real v) ((sem c fuel).eval ph v) :=
      let_rel H.fns hl hI.loc (budget - 3) fuel
    rcases seval_act_iff.1 hs with ⟨d, ha, hk⟩ | ⟨er, ha, -, rfl⟩
    · rw [obs1 hI.fr, run_letE] at ha
      obtain ⟨y, hp, hd⟩ := M.bind_ok (run_liftM_ok.1 ha)
      cases hd
      have hp' : (sem c fuel).eval ph v = .ok y := hp
      rw [hp'] at hr
      cases hre : (sem c fuel).eval real v with
      | error _ => rw [hre] at hr; exact hr.elim
      | ok x =>
        rw [hre] at hr
        rcases ih (hI.put l hr (fun hh hhv => by
          obtain ⟨l0, hl0⟩ := hl.hvar hh hhv
          exact hI.ok.2 l0 hh hl0)) hk with ⟨e, he⟩ | ⟨s', hg, hst⟩
        · exact Or.inl ⟨e, .let_ hre he⟩
        · exact Or.inr ⟨s', hg, .let_ hre hst⟩
    · rw [obs1 hI.fr, run_letE] at ha
      have hp : (sem c fuel).eval ph v = .error er := M.bind_pure_err (run_liftM_err.1 ha)
      rw [hp] at hr
      cases hre : (sem c fuel).eval real v with
      | ok x => rw [hre] at hr; exact hr.elim
      | error er' => exact Or.inl ⟨er', .letErr hre⟩
  | @oneOf F k l d ks t hd _ ih =>
    intro real ph env hI log o hs
    simp only [ITm.toTm] at hs
    have heq : (sem c fuel).domain real d = (sem c fuel).domain ph d :=
      domainF_clean c L.cf S H.fns _ fuel hd hI.loc.agE
    cases hdm : (sem c fuel).domain ph d with
    | error er => exact Or.inl ⟨er, .oneOfErr (heq.trans hdm)⟩
    | ok xs =>
      rcases seval_act_iff.1 hs with ⟨d', ha, hk⟩ | ⟨er, ha, -, rfl⟩
      · rw [obs1 hI.fr] at ha
        obtain ⟨x, hx, hd'⟩ := (run_oneOf_ok _ ph l d hdm).1 ha
        cases hd'
        rcases ih (hI.put l (shp := .data) (v := x) (w := x) rfl (fun hh hhv => by cases hhv))
          hk with ⟨e, he⟩ | ⟨s', hg, hst⟩
        · exact Or.inl ⟨e, .oneOf (heq.trans hdm) hx he⟩
        · exact Or.inr ⟨s', hg, .oneOf (heq.trans hdm) hx hst⟩
      · rw [obs1 hI.fr] at ha
        obtain ⟨x, hx, hd'⟩ := (run_oneOf_ok _ ph l d hdm).1 ha
        cases hd'
  | @any F k cv bs ts hne hc hlen hts ih =>
    intro real ph env hI log o hs
    simp only [ITm.toTm] at hs
    rcases seval_act_iff.1 hs with ⟨d, ha, hk⟩ | ⟨er, ha, -, rfl⟩
    · obtain ⟨i, hi, hd⟩ := (run_choice _ _ _).1 ha
      cases hd
      have hit : i < ts.length := hlen ▸ hi
      have hI' : Inv L F (cv + 1) real ph (upd env cv (.data (.int (Int.ofNat i)))) :=
        (hI.fresh hc _).mono (Nat.le_succ_of_le hc)
      obtain ⟨t', ht', hk'⟩ := (seval_chain _ (i := i)
        (fun m => by rw [Source.upd_same]; exact idx_int m i) ts 0 (Nat.zero_le _)
        (by simpa using hit)).1 hk
      rw [Nat.sub_zero] at ht'
      rcases ih i bs[i] t' (List.getElem?_eq_getElem hi) ht' hI' hk' with ⟨e, he⟩ | ⟨s', hg, hst⟩
      · exact Or.inl ⟨e, .any (List.getElem_mem hi) he⟩
      · exact Or.inr ⟨s', hg, .any (List.getElem_mem hi) hst⟩
    · obtain ⟨i, hi, hd⟩ := (run_choice _ _ _).1 ha
      cases hd
  | @ite F k cnd b st se t e hc hb _ _ iht ihe =>
    intro real ph env hI log o hs
    simp only [ITm.toTm] at hs
    have heq : (sem c fuel).eval real cnd = (sem c fuel).eval ph cnd :=
      evalF_clean c L.cf S H.fns _ fuel hc hI.loc.agE
    rcases seval_act_iff.1 hs with ⟨d, ha, hk⟩ | ⟨er, ha, -, rfl⟩
    · rw [obs1 hI.fr, run_cond'] at ha
      obtain ⟨bv, hbv, hd⟩ := M.bind_ok (run_liftM_ok.1 ha)
      cases hd
      have hbv' : (do (← (sem c fuel).eval real cnd).asBool) = .ok bv := by
        rw [heq]; exact hbv
      have hI' : Inv L F (b + 1) real ph (upd env b (.data (.bool bv))) :=
        (hI.fresh hb _).mono (Nat.le_succ_of_le hb)
      rcases seval_ite_inv hk with ⟨hp, he⟩ | ⟨hp, he⟩
      · rw [Source.upd_same] at hp
        have hbt : bv = true := hp
        subst hbt
        rcases iht hI' he with ⟨e', he'⟩ | ⟨s', hg, hst⟩
        · exact Or.inl ⟨e', .ite hbv' he'⟩
        · exact Or.inr ⟨s', hg, .ite hbv' hst⟩
      · rw [Source.upd_same] at hp
        have hbf : bv = false := hp
        subst hbf
        rcases ihe hI' he with ⟨e', he'⟩ | ⟨s', hg, hst⟩
        · exact Or.inl ⟨e', .ite hbv' he'⟩
        · exact Or.inr ⟨s', hg, .ite hbv' hst⟩
    · rw [obs1 hI.fr, run_cond'] at ha
      have hbv := M.bind_pure_err (run_liftM_err.1 ha)
      exact Or.inl ⟨er, .iteErr (by rw [heq]; exact hbv)⟩
  | @match_ F k sc arms m ts hc hm hlen hbinds hts ih =>
    intro real ph env hI log o hs
    simp only [ITm.toTm] at hs
    have heq : (sem c fuel).eval real sc = (sem c fuel).eval ph sc :=
      evalF_clean c L.cf S H.fns _ fuel hc hI.loc.agE
    have harms := fun v => arms_rel (Q := Loc L.cf env F.sh) (B := fun l => F.sh.get l = .data)
      (fun l v r p hB hQ => hQ.put_data hB v) v arms 0 hbinds hI.loc
    rcases seval_act_iff.1 hs with ⟨d, ha, hk⟩ | ⟨er, ha, -, rfl⟩
    · rw [obs1 hI.fr, run_arms] at ha
      obtain ⟨v, hev, hidx⟩ := M.bind_ok (run_liftM_ok.1 ha)
      have hev' : (sem c fuel).eval real sc = .ok v := heq.trans hev
      rcases harms v with ⟨hnone, herr⟩ | ⟨i, p, b, r', p', hi, hf, hidx', hloc'⟩
      · rw [herr] at hidx; cases hidx
      · simp only [Nat.zero_add] at hidx'
        rw [hidx'] at hidx
        cases hidx
        have hil : i < arms.length := (List.getElem?_eq_some_iff.1 hi).1
        have hit : i < ts.length := hlen ▸ hil
        have hI1 : Inv L F (m + 1) real ph
            (upd env m (.data (.tuple [.int (i : Int), encEnv p']))) :=
          (hI.fresh hm _).mono (Nat.le_succ_of_le hm)
        have hI2 := hI1.rebind (hloc'.upd_env _ (hI.ok.fresh hm))
        obtain ⟨t', ht', hk'⟩ := (seval_chain _ (i := i)
          (fun j => by rw [Source.upd_same]; exact idx_tuple j i _) _ 0 (Nat.zero_le _)
          (by simpa using hit)).1 hk
        simp only [Nat.sub_zero, List.getElem?_map, List.getElem?_eq_getElem hit, Option.map_some,
          Option.some.injEq] at ht'
        subst ht'
        simp only [ITm.toTm] at hk'
        rcases seval_act_iff.1 hk' with ⟨d2, ha2, hk2⟩ | ⟨er, ha2, -, rfl⟩
        · rw [obs1 (Source.upd_same _ _ _)] at ha2
          cases Act.run_pure.1 ha2
          rcases ih i p b ts[i] hi (List.getElem?_eq_getElem hit) hI2 hk2 with
            ⟨e, he⟩ | ⟨s', hg, hst⟩
          · exact Or.inl ⟨e, .match_ hev' hf he⟩
          · exact Or.inr ⟨s', hg, .match_ hev' hf hst⟩
        · rw [obs1 (Source.upd_same _ _ _)] at ha2
          cases Act.run_pure.1 ha2
    · rw [obs1 hI.fr, run_arms] at ha
      have hm' := run_liftM_err.1 ha
      cases hev : (sem c fuel).eval ph sc with
      | error e' => exact Or.inl ⟨e', .matchErr (heq.trans hev)⟩
      | ok v =>
        rcases harms v with ⟨hnone, herr⟩ | ⟨i, p, b, r', p', hi, hf, hidx', hloc'⟩
        · exact Or.inl ⟨_, .matchNone (heq.trans hev) hnone⟩
        · have hm'' : ((sem c fuel).eval ph sc >>= fun v => armIdx v ph 0 (arms.map (·.1))) =
              .error er := hm'
          rw [hev] at hm''
          have : armIdx v ph 0 (arms.map (·.1)) = .error er := hm''
          rw [hidx'] at this
          cases this
  | @op F k l a recv rest ks mk h av h' x kk t hsg hm himpl hrecv hclean hav hh' hx hne hlt1 hlt2 _ ih =>
    intro real ph env hI log o hs
    have hS1 : FnsOK c.prog [L.cf0] S := L.single hsg H.ne ▸ H.fns
    have hloc1 : Loc [L.cf0] env F.sh real ph := L.single hsg H.ne ▸ hI.loc
    try simp only [L.single hsg H.ne] at *
    have hL := L.single hsg H.ne
    simp only [ITm.toTm] at hs
    obtain ⟨l0, hl0⟩ := hrecv.hvar
    have hhk := (hI.ok.2 l0 h hl0).1
    have hres : (L.den c fuel).res a = mk.res := by simp [Layout.den, hm]
    have hargs := op_args_bwd (c := c) (fuel := fuel) hS1 hloc1 hrecv hclean (budget - 4)
    rcases seval_act_iff.1 hs with ⟨d, ha, hk⟩ | ⟨er, ha, -, rfl⟩
    · rw [obs1 hI.fr, run_args] at ha
      obtain ⟨vs, hvs, hd⟩ := M.bind_ok (run_liftM_ok.1 ha)
      cases hd
      rcases hargs with ⟨e, he⟩ | ⟨tr, vs', hv, hh, hvs'⟩
      · exact Or.inl ⟨e, .bindArgsErr he⟩
      · have hvv : vs' = vs := by
          have := hvs'.symm.trans (show evalsF (budget - 4 + 3) c fuel ph rest = .ok vs from hvs)
          cases this; rfl
        subst hvv
        cases hcall : (sem c fuel).call a (tr :: vs') with
        | error e => exact Or.inl ⟨e, .bindCallErr hv hcall⟩
        | ok succs =>
          have hnoerr := call_sem_noerr hcall
          obtain ⟨t0, hh0, hcase⟩ := seval_op_inv hk
          rw [Source.upd_other _ _ (ne_of_lt_le hhk hav), hh] at hh0
          cases hh0
          rw [obs1 (Source.upd_same _ _ _)] at hcase
          rcases hcase with ⟨r, t', tr', hc, hk2⟩ | ⟨e, t', hc, rfl⟩
          · have hc : (opProg (L.den c fuel) a vs').Run tr (.ok r t') := by
              rw [← hd_call himpl]; exact hc
            obtain ⟨y, hy, hsplit⟩ := (opProg_ok (L.den c fuel)).1 hc
            have hmem : y ∈ succs := (call_sem_ok hcall y).2 (actionProg_indep hy)
            have hrel : ∀ env' : CEnv, env' h' = .hnd t' →
                RelV [L.cf0] env' (if mk.res then .pair h' else .hnd h') y
                  ((if mk.res then Wrap.pair else Wrap.hnd).apply r) := by
              intro env' he
              rw [hres] at hsplit
              rcases hsplit with ⟨hr1, rfl⟩ | ⟨hr1, rfl, rfl⟩
              · rw [hr1]; exact ⟨t', r, P, he, rfl, rfl⟩
              · rw [hr1]; exact he
            have hI2 : Inv L F kk real ph
                (upd (upd (upd env av (.data (.seq vs'))) h' (.hnd t')) x (.data r)) :=
              (((hI.fresh hav _).fresh hh' _).fresh hx _).mono
                (Nat.le_of_lt (Nat.lt_of_le_of_lt hx hlt2))
            have he2 : (upd (upd (upd env av (.data (.seq vs'))) h' (.hnd t')) x (.data r)) h' =
                .hnd t' := by
              rw [Source.upd_other _ _ hne, Source.upd_same]
            have hI3 := hI2.put1 hL hsg l (hrel _ he2) (fun hh hhv => by
              have : hh = h' := by
                cases hmr : mk.res <;> simp [hmr, Discipline.hvar] at hhv <;> exact hhv
              subst this
              exact ⟨hlt1, (ne_of_lt_le hI.ok.1 hh').symm⟩) h'
            simp only [id_eq] at hk2
            rcases seval_act_iff.1 hk2 with ⟨d3, ha3, hk3⟩ | ⟨er, ha3, -, rfl⟩
            · rw [obs2 hI2.fr (Source.upd_same _ _ _), run_put] at ha3
              cases Act.run_pure.1 ha3
              rcases ih hI3 hk3 with ⟨e, he⟩ | ⟨s', hg, hst⟩
              · exact Or.inl ⟨e, .bind hv hcall hmem he⟩
              · exact Or.inr ⟨s', hg, .bind hv hcall hmem hst⟩
            · rw [obs2 hI2.fr (Source.upd_same _ _ _), run_put] at ha3
              cases Act.run_pure.1 ha3
          · exfalso
            have hc : (opProg (L.den c fuel) a vs').Run tr (.err e t') := by
              rw [← hd_call himpl]; exact hc
            rcases opProg_err (L.den c fuel) hc with ⟨s', herr⟩ | ⟨y, hy, hres', hnp⟩
            · obtain ⟨s'', h''⟩ := actionProg_indep_err (s1 := default) herr
              exact hnoerr _ _ h''
            · exact hnp (H.pair _ _ _ _ _ hres' hy)
    · rw [obs1 hI.fr, run_args] at ha
      have hp := M.bind_pure_err (run_liftM_err.1 ha)
      rcases hargs with ⟨e, he⟩ | ⟨tr, vs', hv, hh, hvs'⟩
      · exact Or.inl ⟨e, .bindArgsErr he⟩
      · have := hvs'.symm.trans (show evalsF (budget - 4 + 3) c fuel ph rest = .error er from hp)
        cases this
  | @opK F k l a recv rest ks mk h av h' x kl ke kk t hsg hm himpl hrecv hclean hav hh' hx hkk _ ih =>
    intro real ph env hI log o hs
    have hS1 : FnsOK c.prog [L.cf0] S := L.single hsg H.ne ▸ H.fns
    have hloc1 : Loc [L.cf0] env F.sh real ph := L.single hsg H.ne ▸ hI.loc
    try simp only [L.single hsg H.ne] at *
    have hL := L.single hsg H.ne
    simp only [ITm.toTm] at hs
    obtain ⟨l0, hl0⟩ := hrecv.hvar
    have hhk := (hI.ok.2 l0 h hl0).1
    have hres : (L.den c fuel).res a = mk.res := by simp [Layout.den, hm]
    have hkh' : k ≤ h' := Nat.le_of_lt (Nat.lt_of_le_of_lt hav hh')
    have hkx : k ≤ x := Nat.le_of_lt (Nat.lt_of_le_of_lt hkh' hx)
    have nxa : x ≠ av := Nat.ne_of_gt (Nat.lt_trans hh' hx)
    have nha : h' ≠ av := Nat.ne_of_gt hh'
    have nxh : x ≠ h' := Nat.ne_of_gt hx
    have hakk : av < kk := Nat.lt_trans hh' (Nat.lt_trans hx hkk)
    have hfrk := hI.ok.1
    rcases seval_act_iff.1 hs with ⟨d, ha, hk⟩ | ⟨er, ha, -, rfl⟩
    · rw [obs1 hI.fr, run_args] at ha
      obtain ⟨ds, hds, hd⟩ := M.bind_ok (run_liftM_ok.1 ha)
      cases hd
      cases hv : (sem c fuel).evals real (recv :: rest) with
      | error e => exact Or.inl ⟨e, .bindArgsErr hv⟩
      | ok vals =>
      obtain ⟨tr, m, kv, vs, rfl, hh, hidx, hkl, hvs⟩ :=
        opK_args (c := c) (fuel := fuel) hS1 hloc1 hrecv hclean (budget - 5) hv
      have hdd : ds = kv :: vs := by
        have := hvs.symm.trans (show evalsF (budget - 5 + 4) c fuel ph (ke :: rest) = .ok ds from hds)
        cases this; rfl
      subst hdd
      cases hcall : (sem c fuel).call a (tr :: vs) with
      | error e => exact Or.inl ⟨e, .bindCallErr hv hcall⟩
      | ok succs =>
        have hnoerr := call_sem_noerr hcall
        obtain ⟨t0, hh0, hcase⟩ := seval_op_inv hk
        rw [Source.upd_other _ _ (ne_of_lt_le hhk hav), hh] at hh0
        cases hh0
        rw [obs1 (Source.upd_same _ _ _)] at hcase
        rcases hcase with ⟨r, m', tr', hc, hk2⟩ | ⟨e, t', hc, rfl⟩
        · have hc : (opAt (L.den c fuel) a [.index kv] vs).Run m (.ok r m') := by
            rw [← hd_callK himpl]; exact hc
          obtain ⟨tr1, t', hidx1, hc, hm'⟩ := (opAt_ok _).1 hc
          rw [hidx] at hidx1
          cases hidx1
          obtain ⟨y, hy, hsplit⟩ := (opProg_ok (L.den c fuel)).1 hc
          have hmem : y ∈ succs := (call_sem_ok hcall y).2 (actionProg_indep hy)
          have hrel : ∀ env' : CEnv, env' h = .hnd m → env' av = .data (.seq (kv :: vs)) →
              env' h' = .hnd m' →
              RelV [L.cf0] env' (instShape mk.res h' h av) y
                ((if mk.res then Wrap.pair else Wrap.hnd).apply r) := by
            intro env' hm0 hav' he
            rw [hres] at hsplit
            rcases hsplit with ⟨hr1, rfl⟩ | ⟨hr1, rfl, rfl⟩
            · simp only [instShape, hr1, ite_true]
              exact ⟨t', r, P, m, kv, vs, m', rfl, rfl, hm0, hav', hm', he⟩
            · simp only [instShape, hr1]
              exact ⟨m, kv, vs, m', hm0, hav', hm', he⟩
          have hI2 : Inv L F kk real ph
              (upd (upd (upd env av (.data (.seq (kv :: vs)))) h' (.hnd m')) x (.data r)) :=
            (((hI.fresh hav _).fresh hkh' _).fresh hkx _).mono
              (Nat.le_of_lt (Nat.lt_of_le_of_lt hkx hkk))
          have hav2 : (upd (upd (upd env av (.data (.seq (kv :: vs)))) h' (.hnd m')) x
              (.data r)) av = .data (.seq (kv :: vs)) := by
            rw [Source.upd_other _ _ nxa.symm, Source.upd_other _ _ nha.symm, Source.upd_same]
          have hh2 : (upd (upd (upd env av (.data (.seq (kv :: vs)))) h' (.hnd m')) x
              (.data r)) h = .hnd m := by
            rw [Source.upd_other _ _ (ne_of_lt_le hhk hkx),
              Source.upd_other _ _ (ne_of_lt_le hhk hkh'), Source.upd_other _ _ (ne_of_lt_le hhk hav)]
            exact hh
          have hh'2 : (upd (upd (upd env av (.data (.seq (kv :: vs)))) h' (.hnd m')) x
              (.data r)) h' = .hnd m' := by
            rw [Source.upd_other _ _ nxh.symm, Source.upd_same]
          obtain ⟨s0, ty0, ty0', -, -, -, hkd⟩ := hrecv
          have hIk := hI2.key kl ⟨hakk, (ne_of_lt_le hfrk hav).symm⟩ hkd
            (fun v hv => by rw [hkl] at hv; cases hv; exact ⟨vs, hav2⟩)
          have hI3 := hIk.put1 hL hsg l (hrel _ hh2 hav2 hh'2) (fun hh hhv => by
            have hmem : hh = h' ∨ hh = h ∨ hh = av := by
              cases hmr : mk.res <;> simp [instShape, hmr, Discipline.hvar] at hhv <;> exact hhv
            rcases hmem with rfl | rfl | rfl
            · exact ⟨Nat.lt_trans hx hkk, (ne_of_lt_le hfrk hkh').symm⟩
            · exact ⟨Nat.lt_of_lt_of_le hhk (Nat.le_of_lt (Nat.lt_of_le_of_lt hkx hkk)),
                fun he => absurd (he ▸ hI.ok.2 l0 _ hl0).2 (by simp)⟩
            · exact ⟨hakk, (ne_of_lt_le hfrk hav).symm⟩) h'
          simp only [id_eq] at hk2
          rcases seval_act_iff.1 hk2 with ⟨d3, ha3, hk3⟩ | ⟨er, ha3, -, rfl⟩
          · rw [obs2 hI2.fr (Source.upd_same _ _ _), run_put] at ha3
            cases Act.run_pure.1 ha3
            rcases ih hI3 hk3 with ⟨e, he⟩ | ⟨s', hg, hst⟩
            · exact Or.inl ⟨e, .bind hv hcall hmem he⟩
            · exact Or.inr ⟨s', hg, .bind hv hcall hmem hst⟩
          · rw [obs2 hI2.fr (Source.upd_same _ _ _), run_put] at ha3
            cases Act.run_pure.1 ha3
        · exfalso
          have hc : (opAt (L.den c fuel) a [.index kv] vs).Run m (.err e t') := by
            rw [← hd_callK himpl]; exact hc
          rcases opAt_err _ hc with hi | ⟨t1, s1, hi, hc⟩ | ⟨t1, r, t2, hi, -, hu⟩
          · rw [hidx] at hi; cases hi
          · rw [hidx] at hi
            cases hi
            rcases opProg_err (L.den c fuel) hc with ⟨s', herr⟩ | ⟨y, hy, hres', hnp⟩
            · obtain ⟨s'', h''⟩ := actionProg_indep_err (s1 := default) herr
              exact hnoerr _ _ h''
            · exact hnp (H.pair _ _ _ _ _ hres' hy)
          · obtain ⟨m', hm'⟩ := idxV_put hidx t2
            rw [hm'] at hu; cases hu
    · rw [obs1 hI.fr, run_args] at ha
      have hp := M.bind_pure_err (run_liftM_err.1 ha)
      cases hv : (sem c fuel).evals real (recv :: rest) with
      | error e => exact Or.inl ⟨e, .bindArgsErr hv⟩
      | ok vals =>
        obtain ⟨tr, m, kv, vs, rfl, hh, hidx, hkl, hvs⟩ :=
          opK_args (c := c) (fuel := fuel) hS1 hloc1 hrecv hclean (budget - 5) hv
        have := hvs.symm.trans
          (show evalsF (budget - 5 + 4) c fuel ph (ke :: rest) = .error er from hp)
        cases this
  | @opI F k l a recv rest ks mk h h₀ av₀ av h' x kk t hsg hm himpl hrecv hclean hav hh' hx hkk _ ih =>
    intro real ph env hI log o hs
    have hS1 : FnsOK c.prog [L.cf0] S := L.single hsg H.ne ▸ H.fns
    have hloc1 : Loc [L.cf0] env F.sh real ph := L.single hsg H.ne ▸ hI.loc
    try simp only [L.single hsg H.ne] at *
    have hL := L.single hsg H.ne
    simp only [ITm.toTm] at hs
    obtain ⟨l0, hl0, hl0₀, hl0a⟩ := hrecv.hvar
    have hhk := (hI.ok.2 l0 h hl0).1
    have hh₀k := (hI.ok.2 l0 h₀ hl0₀).1
    have ha₀k := (hI.ok.2 l0 av₀ hl0a).1
    have hres : (L.den c fuel).res a = mk.res := by simp [Layout.den, hm]
    have hkh' : k ≤ h' := Nat.le_of_lt (Nat.lt_of_le_of_lt hav hh')
    have hkx : k ≤ x := Nat.le_of_lt (Nat.lt_of_le_of_lt hkh' hx)
    have nxh : x ≠ h' := Nat.ne_of_gt hx
    have hfrk := hI.ok.1
    cases hv : (sem c fuel).evals real (recv :: rest) with
    | error e => exact Or.inl ⟨e, .bindArgsErr hv⟩
    | ok vals =>
    obtain ⟨tr, m, m₀, kv, krest, vs, rfl, hh, hm₀, hav₀, hup, hidx, hvs⟩ :=
      opI_args (c := c) (fuel := fuel) hS1 hloc1 hrecv hclean (budget - 5) hv
    rcases seval_act_iff.1 hs with ⟨d, ha, hk⟩ | ⟨er, ha, -, rfl⟩
    · rw [obs2 hI.fr hav₀, run_argsK] at ha
      obtain ⟨ds, hds, hd⟩ := M.bind_ok (run_liftM_ok.1 ha)
      cases hd
      have hdd : ds = vs := by
        have := hvs.symm.trans (show evalsF (budget - 5 + 4) c fuel ph rest = .ok ds from hds)
        cases this; rfl
      subst hdd
      cases hcall : (sem c fuel).call a (tr :: ds) with
      | error e => exact Or.inl ⟨e, .bindCallErr hv hcall⟩
      | ok succs =>
        have hnoerr := call_sem_noerr hcall
        obtain ⟨t0, hh0, hcase⟩ := seval_op_inv hk
        rw [Source.upd_other _ _ (ne_of_lt_le hhk hav), hh] at hh0
        cases hh0
        rw [obs1 (Source.upd_same _ _ _)] at hcase
        rcases hcase with ⟨r, m', tr', hc, hk2⟩ | ⟨e, t', hc, rfl⟩
        · have hc : (opAt (L.den c fuel) a [.index kv] ds).Run m (.ok r m') := by
            rw [← hd_callK himpl]; exact hc
          obtain ⟨tr1, t', hidx1, hc, hm'⟩ := (opAt_ok _).1 hc
          rw [hidx] at hidx1
          cases hidx1
          obtain ⟨y, hy, hsplit⟩ := (opProg_ok (L.den c fuel)).1 hc
          have hmem : y ∈ succs := (call_sem_ok hcall y).2 (actionProg_indep hy)
          have hrel : ∀ env' : CEnv, env' h₀ = .hnd m₀ → env' av₀ = .data (.seq (kv :: krest)) →
              env' h' = .hnd m' →
              RelV [L.cf0] env' (instShape mk.res h' h₀ av₀) y
                ((if mk.res then Wrap.pair else Wrap.hnd).apply r) := by
            intro env' hm0 hav' he
            have hu := updK_updK hup hm'
            rw [hres] at hsplit
            rcases hsplit with ⟨hr1, rfl⟩ | ⟨hr1, rfl, rfl⟩
            · simp only [instShape, hr1, ite_true]
              exact ⟨t', r, P, m₀, kv, krest, m', rfl, rfl, hm0, hav', hu, he⟩
            · simp only [instShape, hr1]
              exact ⟨m₀, kv, krest, m', hm0, hav', hu, he⟩
          have hI2 : Inv L F kk real ph
              (upd (upd (upd env av (.data (.seq (kv :: ds)))) h' (.hnd m')) x (.data r)) :=
            (((hI.fresh hav _).fresh hkh' _).fresh hkx _).mono
              (Nat.le_of_lt (Nat.lt_of_le_of_lt hkx hkk))
          have old : ∀ y, y < k → ∀ w,
              (upd (upd (upd env av (.data (.seq (kv :: ds)))) h' (.hnd m')) x (.data r)) y = w ↔
                env y = w := by
            intro y hy w
            rw [Source.upd_other _ _ (ne_of_lt_le hy hkx),
              Source.upd_other _ _ (ne_of_lt_le hy hkh'), Source.upd_other _ _ (ne_of_lt_le hy hav)]
          have hh'2 : (upd (upd (upd env av (.data (.seq (kv :: ds)))) h' (.hnd m')) x
              (.data r)) h' = .hnd m' := by
            rw [Source.upd_other _ _ nxh.symm, Source.upd_same]
          have hI3 := hI2.put1 hL hsg l (hrel _ ((old _ hh₀k _).2 hm₀) ((old _ ha₀k _).2 hav₀) hh'2)
            (fun hh hhv => by
            have hmem : hh = h' ∨ hh = h₀ ∨ hh = av₀ := by
              cases hmr : mk.res <;> simp [instShape, hmr, Discipline.hvar] at hhv <;> exact hhv
            rcases hmem with rfl | rfl | rfl
            · exact ⟨Nat.lt_trans hx hkk, (ne_of_lt_le hfrk hkh').symm⟩
            · exact ⟨Nat.lt_of_lt_of_le hh₀k (Nat.le_of_lt (Nat.lt_of_le_of_lt hkx hkk)),
                fun he => absurd (he ▸ hI.ok.2 l0 _ hl0₀).2 (by simp)⟩
            · exact ⟨Nat.lt_of_lt_of_le ha₀k (Nat.le_of_lt (Nat.lt_of_le_of_lt hkx hkk)),
                fun he => absurd (he ▸ hI.ok.2 l0 _ hl0a).2 (by simp)⟩) h'
          simp only [id_eq] at hk2
          rcases seval_act_iff.1 hk2 with ⟨d3, ha3, hk3⟩ | ⟨er, ha3, -, rfl⟩
          · rw [obs2 hI2.fr (Source.upd_same _ _ _), run_put] at ha3
            cases Act.run_pure.1 ha3
            rcases ih hI3 hk3 with ⟨e, he⟩ | ⟨s', hg, hst⟩
            · exact Or.inl ⟨e, .bind hv hcall hmem he⟩
            · exact Or.inr ⟨s', hg, .bind hv hcall hmem hst⟩
          · rw [obs2 hI2.fr (Source.upd_same _ _ _), run_put] at ha3
            cases Act.run_pure.1 ha3
        · exfalso
          have hc : (opAt (L.den c fuel) a [.index kv] ds).Run m (.err e t') := by
            rw [← hd_callK himpl]; exact hc
          rcases opAt_err _ hc with hi | ⟨t1, s1, hi, hc⟩ | ⟨t1, r, t2, hi, -, hu⟩
          · rw [hidx] at hi; cases hi
          · rw [hidx] at hi
            cases hi
            rcases opProg_err (L.den c fuel) hc with ⟨s', herr⟩ | ⟨y, hy, hres', hnp⟩
            · obtain ⟨s'', h''⟩ := actionProg_indep_err (s1 := default) herr
              exact hnoerr _ _ h''
            · exact hnp (H.pair _ _ _ _ _ hres' hy)
          · obtain ⟨m', hm'⟩ := idxV_put hidx t2
            rw [hm'] at hu; cases hu
    · rw [obs2 hI.fr hav₀, run_argsK] at ha
      have hp := M.bind_pure_err (run_liftM_err.1 ha)
      have := hvs.symm.trans (show evalsF (budget - 5 + 4) c fuel ph rest = .error er from hp)
      cases this
  | @call F k l a args s ks callee h av fr' h' x kb kk body t hargs hs hlv hclean hcal hct hav hfr hkb
      _ hh' hx hne hlt1 hlt2 _ ihb ihk =>
    intro real ph env hI log o hse
    obtain ⟨ty, rest, rfl⟩ := hargs
    simp only [ITm.toTm] at hse
    have hr : RelM _ ((sem c fuel).evals real (.mk (.local_ s) ty :: rest))
        ((sem c fuel).evals ph (.mk (.local_ s) ty :: rest)) :=
      call_args_rel (c := c) (fuel := fuel) H.fns hI.loc hs (by simpa using hclean) (budget - 3) ty
    have hact : c.prog.actions[a]? = some callee := by rw [H.prog]; exact hcal
    have hhk := (hI.ok.2 s h (by rw [hs]; simp [Discipline.hvar])).1
    rcases seval_act_iff.1 hse with ⟨d, ha, hk⟩ | ⟨er, ha, -, rfl⟩
    · rw [obs1 hI.fr, run_args] at ha
      obtain ⟨vp, hp, hd⟩ := M.bind_ok (run_liftM_ok.1 ha)
      cases hd
      have hp' : (sem c fuel).evals ph (.mk (.local_ s) ty :: rest) = .ok vp := hp
      rw [hp'] at hr
      cases hv : (sem c fuel).evals real (.mk (.local_ s) ty :: rest) with
      | error e => exact Or.inl ⟨e, .bindArgsErr hv⟩
      | ok vals =>
        rw [hv] at hr
        obtain ⟨t0, T, fs, vs, he, hlt, rfl, rfl⟩ := hr
        cases hcall : (sem c fuel).call a (.struct T (plugF L.cf fs t0) :: vs) with
        | error e => exact Or.inl ⟨e, .bindCallErr hv hcall⟩
        | ok succs =>
          have hnoerr := call_sem_noerr hcall
          have hne' : ¬ (¬ Arity callee (.struct T (plugF L.cf fs t0) :: vs) ∨
              ∃ e, Steps (sem c fuel)
                (Env.ofArgs (.struct T (plugF L.cf fs t0) :: vs) callee.locals.length) callee.body
                (.error e)) := fun hbad => by
            obtain ⟨e, s0, hrun⟩ := (actionProg_err hact (s0 := default)).2 hbad
            exact hnoerr e s0 hrun
          have har : Arity callee (.struct T (plugF L.cf fs t0) :: vs) :=
            Classical.not_not.1 fun hbad => hne' (Or.inl hbad)
          have hnoe : ∀ e, ¬ Steps (sem c fuel)
              (Env.ofArgs (.struct T (plugF L.cf fs t0) :: vs) callee.locals.length) callee.body
              (.error e) := fun e hbad => hne' (Or.inr ⟨e, hbad⟩)
          have har' : Arity callee (.struct T fs :: vs) := har
          have he2 : (upd (upd env av (.data (.seq (.struct T fs :: vs)))) fr'
              (.data (encEnv (Env.ofArgs (.struct T fs :: vs) callee.locals.length)))) h =
              .hnd t0 := by
            rw [Source.upd_other _ _ (ne_of_lt_le hhk (Nat.le_of_lt (Nat.lt_of_le_of_lt hav hfr))),
              Source.upd_other _ _ (ne_of_lt_le hhk hav)]
            exact he
          have hhkb : h < kb := Nat.lt_trans (Nat.lt_of_lt_of_le hhk hav) (Nat.lt_trans hfr hkb)
          have hIb : Inv L { fr := fr', sh := [(0, .st h)], live := h } kb _ _ _ :=
            ⟨rfl, ⟨hkb, fun l0 hh hl0 => by
              cases hvar_callee hl0
              exact ⟨hhkb, ne_of_lt_le hhk (Nat.le_of_lt (Nat.lt_of_le_of_lt hav hfr))⟩⟩,
              ofArgs_loc he2 hlt _, hndOK_callee _ _, Source.upd_same _ _ _,
              CurOK.start rfl hhkb (ne_of_lt_le hhk (Nat.le_of_lt (Nat.lt_of_le_of_lt hav hfr)))
                (Source.upd_other _ _ (ne_of_lt_le hhk (Nat.le_of_lt (Nat.lt_of_le_of_lt hav hfr))) ▸
                  he2) (hI.tupOf H.ne hlv he)⟩
          have hbody : ∀ {tr1 : List (Event OpE)} {o1 : Out Unit Err (Val × Val)},
              SEval (hd (L.den c fuel)) ob
                (.act fr' (ADesc.run (L.den c fuel) (.frame a)) [av] (body.toTm (L.den c fuel)))
                (upd env av (.data (.seq (.struct T fs :: vs)))) () tr1 o1 →
              ∃ T1 fs1 t1, o1 = .ok (.struct T1 fs1, t1) () ∧ fitsF L.cf fs1.length ∧
                .struct T1 (plugF L.cf fs1 t1) ∈ succs ∧ TupOK L.cf t1 := by
            intro tr1 o1 h1
            rcases seval_act_iff.1 h1 with ⟨d0, ha0, hk0⟩ | ⟨er, ha0, -, -⟩
            · rw [obs1 (Source.upd_same _ _ _), run_frame] at ha0
              have hfo := run_liftM_ok.1 ha0
              rw [show frameOf (L.den c fuel).c a (.struct T fs :: vs) = _ from
                frameOf_ok hact har'] at hfo
              cases hfo
              rcases ihb hIb hk0 with ⟨e, he'⟩ | ⟨s1, ⟨T1, fs1, t1, ho, hlt1', rfl, htu⟩, hst1⟩
              · exact (hnoe e he').elim
              · exact ⟨T1, fs1, t1, ho, hlt1',
                  (call_sem_ok hcall _).2 ((actionProg_ok hact).2 ⟨har, hst1⟩), htu⟩
            · rw [obs1 (Source.upd_same _ _ _), run_frame] at ha0
              have hfo := run_liftM_err.1 ha0
              rw [show frameOf (L.den c fuel).c a (.struct T fs :: vs) = _ from
                frameOf_ok hact har'] at hfo
              cases hfo
          rcases seval_bnd_inv hk with ⟨d1, t1, tr1, tr2, h1, h2⟩ | ⟨e, h1, rfl⟩
          · obtain ⟨T1, fs1, t1', ho, hlt1', hmem, htup1⟩ := hbody h1
            cases ho
            have hI2 : Inv L F kk real ph
                (upd (upd (upd env av (.data (.seq (.struct T fs :: vs)))) h' (.hnd t1)) x
                  (.data (.struct T1 fs1))) :=
              (((hI.fresh hav _).fresh hh' _).fresh hx _).mono
                (Nat.le_of_lt (Nat.lt_of_le_of_lt hx hlt2))
            have he3 : (upd (upd (upd env av (.data (.seq (.struct T fs :: vs)))) h' (.hnd t1)) x
                  (.data (.struct T1 fs1))) h' = .hnd t1 := by
              rw [Source.upd_other _ _ hne, Source.upd_same]
            have hI3 := hI2.callPut l (T1 := T1) he3 hlt1' hlt1 (ne_of_lt_le hI.ok.1 hh').symm
              htup1
            rcases seval_act_iff.1 h2 with ⟨d3, ha3, hk3⟩ | ⟨er, ha3, -, rfl⟩
            · rw [obs2 hI2.fr (Source.upd_same _ _ _), run_put] at ha3
              cases Act.run_pure.1 ha3
              rcases ihk hI3 hk3 with ⟨e, he'⟩ | ⟨s', hg, hst⟩
              · exact Or.inl ⟨e, .bind hv hcall hmem he'⟩
              · exact Or.inr ⟨s', hg, .bind hv hcall hmem hst⟩
            · rw [obs2 hI2.fr (Source.upd_same _ _ _), run_put] at ha3
              cases Act.run_pure.1 ha3
          · obtain ⟨T1, fs1, t1', ho, -, -, -⟩ := hbody h1
            cases ho
    · rw [obs1 hI.fr, run_args] at ha
      have hp : (sem c fuel).evals ph (.mk (.local_ s) ty :: rest) = .error er :=
        M.bind_pure_err (run_liftM_err.1 ha)
      rw [hp] at hr
      cases hv : (sem c fuel).evals real (.mk (.local_ s) ty :: rest) with
      | ok vals => rw [hv] at hr; exact hr.elim
      | error e => exact Or.inl ⟨e, .bindArgsErr hv⟩
  | @ctor F k l a ks h t hsg hct ha _ _ =>
    intro real ph env hI
    rw [hI.ct] at hct
    cases hct
  | @mctor F k l a args ks mk h cs rest t hm hmk hnew hct hb hl hnd _ _ =>
    intro real ph env hI
    rw [hI.ct] at hct
    cases hct
  | @myLoc F k e s h x hm he hs hl hx =>
    intro real ph env hI log o hs'
    obtain ⟨ty, rfl⟩ := exprKind_eq he
    obtain ⟨xs, hxs, hlen, hsim⟩ := myLoc_sim (c := c) (fuel := fuel) (ty := ty) hm hI hs hl
    have hhx : h ≠ x := ne_of_lt_le (hI.ok.2 s h (by rw [hs]; simp [hvar])).1 hx
    rcases yterm_bwd ob hI.fr hxs hhx (TupOK.of_multi hlen) hsim hs' with ⟨er, her⟩ | ⟨s', hg, hok⟩
    · exact Or.inl ⟨er, .yieldErr her⟩
    · exact Or.inr ⟨s', hg, .yield hok⟩
  | @myUpd F k e s ty ups h₀ x cs done hm he hs hsi hu hd hx =>
    intro real ph env hI log o hs'
    obtain ⟨ty', rfl⟩ := exprKind_eq he
    obtain ⟨xs, htl, hlen, hlk⟩ := hI.liveTup hm
    have hsim := myUpd_sim (fuel := fuel) (ty := ty) (ty' := ty') H.fns H.nodup hm hI.cur hI.loc htl hs hsi hu hd
    rcases yterm_bwd ob hI.fr htl (ne_of_lt_le hlk hx) (TupOK.of_multi hlen) hsim hs' with
      ⟨er, her⟩ | ⟨s', hg, hok⟩
    · exact Or.inl ⟨er, .yieldErr her⟩
    · exact Or.inr ⟨s', hg, .yield hok⟩
  | @myStruct F k e T fs fills x t hm he hT hct hfs hl hx hfl =>
    intro real ph env hI log o hs
    cases hev : (sem c fuel).eval real e with
    | error er => exact Or.inl ⟨er, .yieldErr hev⟩
    | ok s' =>
    obtain ⟨ws, xs, zs, hp, hlv, hok, hg⟩ := myStruct_setup H.fns H.nodup hm hI he hfs hl hev
    obtain ⟨-, -, -, hlk⟩ := hI.liveTup hm
    have ho := mfills_bwd ob hm hp hfl hI.fr
      (Nat.lt_of_lt_of_le hI.ok.1 (Nat.le_trans hx (Nat.le_succ x))) (Nat.lt_succ_self x)
      (Nat.lt_of_lt_of_le hlk (Nat.le_trans hx (Nat.le_succ x))) (ne_of_lt_le hlk hx) hlv hok hs
    subst ho
    exact Or.inr ⟨s', hg, .yield hev⟩
  | @mop F k l a recv rest ks mk cc h how av h' x kk t hm hmk hnew himpl hr hclean hav hh' hx hkk _ ih =>
    intro real ph env hI log o hs
    simp only [ITm.toTm] at hs
    have hres : (L.den c fuel).res a = mk.res := by simp [Layout.den, hmk]
    obtain ⟨-, -, -, hlk⟩ := hI.liveTup hm
    cases hv : (sem c fuel).evals real (recv :: rest) with
    | error e => exact Or.inl ⟨e, .bindArgsErr hv⟩
    | ok vals =>
    obtain ⟨tr, vs, d, xs, q, hcc, rfl, hargs, hcmd, hlv, hread, hq, hfin⟩ :=
      mop_core ob H.fns H.nodup hm hI hr hclean hv
    rcases seval_act_iff.1 hs with ⟨d', ha, hk⟩ | ⟨er, ha, -, rfl⟩
    · rw [hargs] at ha
      cases run_liftM_ok.1 ha
      cases hcall : (sem c fuel).call a (tr :: vs) with
      | error e => exact Or.inl ⟨e, .bindCallErr hv hcall⟩
      | ok succs =>
        have hnoerr := call_sem_noerr hcall
        obtain ⟨t0, hh0, hcase⟩ := seval_op_inv hk
        rw [Source.upd_other _ _ (ne_of_lt_le hlk hav), hlv] at hh0
        cases hh0
        rw [obs1 (Source.upd_same _ _ _), hcmd, hd_callP himpl] at hcase
        rcases hcase with ⟨r, m', tr', hc, hk2⟩ | ⟨e, t', hc, rfl⟩
        · obtain ⟨tr1, t', mq, hread1, hop, hmq, rfl⟩ := (opAt_comp _ hcc).1 hc
          rw [hread] at hread1
          cases hread1
          obtain ⟨y, hy, hsplit⟩ := (opProg_ok (L.den c fuel)).1 hop
          have hmem : y ∈ succs := (call_sem_ok hcall y).2 (actionProg_indep hy)
          have hs1 : y = if mk.res then .tuple [t', r] else t' := by
            rw [hres] at hsplit
            rcases hsplit with ⟨hr1, rfl⟩ | ⟨hr1, rfl, rfl⟩ <;> simp [hr1]
          have hI3 := hfin l mk.res av h' x kk t' r mq hav hh' hx hkk hmq
          rw [← hs1] at hI3
          obtain ⟨hI2, -, -, -⟩ := hI.opEnv hav hh' hx hkk d (.tuple (xs.set cc mq)) r
          simp only [id_eq] at hk2
          rcases seval_act_iff.1 hk2 with ⟨d3, ha3, hk3⟩ | ⟨er, ha3, -, rfl⟩
          · rw [obs2 hI2.fr (Source.upd_same _ _ _), run_put] at ha3
            cases Act.run_pure.1 ha3
            rcases ih hI3 hk3 with ⟨e, he⟩ | ⟨s', hg, hst⟩
            · exact Or.inl ⟨e, .bind hv hcall hmem he⟩
            · exact Or.inr ⟨s', hg, .bind hv hcall hmem hst⟩
          · rw [obs2 hI2.fr (Source.upd_same _ _ _), run_put] at ha3
            cases Act.run_pure.1 ha3
        · exfalso
          rcases opAt_comp_err _ hcc hc with hi | ⟨t1, s1, hi, hc⟩ | ⟨t1, r, t2, hi, -, hu⟩
          · rw [hread] at hi; cases hi
          · rw [hread] at hi
            cases hi
            rcases opProg_err (L.den c fuel) hc with ⟨s', herr⟩ | ⟨y, hy, hres', hnp⟩
            · obtain ⟨s'', h''⟩ := actionProg_indep_err (s1 := default) herr
              exact hnoerr _ _ h''
            · exact hnp (H.pair _ _ _ _ _ hres' hy)
          · rw [hread] at hi
            cases hi
            obtain ⟨mq, hmq⟩ := upd_exists hq hread t2
            rw [hmq] at hu; cases hu
    · rw [hargs] at ha
      cases run_liftM_err.1 ha

end Discipline
