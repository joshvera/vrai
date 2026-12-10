import Pipeline.Model
import Pipeline.FreeVars

/-!
# Actions with operations, and handler substitution into Typed TLA

Typed TLA's `Action` has no operation of an interface. `FAct` is `Action` with one more
constructor, `op n arg x k`: perform the operation `n` of the model's interface on the value
of `arg`, bind its result to `x`, go on with `k`. The handler's state is not a variable of an
`FAct`: an operation reads and writes it, and nothing else does.

`FAct.inline H` substitutes a handler `H` (one Typed TLA action per operation): the result is
an ordinary `Action` in which the handler's state is the variable `hV`, an operation is the
handler's action with every `ret e` replaced by what follows the operation (`graft`), and
`ret e` returns the pair of `e` and `hV`. `Pipeline/FxLink.lean` proves that this action means
what the `FAct` means under the handler in `formal/Composed`'s semantics of effects.

This file has the syntax, the substitution, and what a grafted action evaluates to
(`graft_mem`, `graft_err`), by the leaves of the action it is grafted on.
-/

namespace Pipeline

open TypedTLA

variable {cf : Cfg}

/-- An operation's name: interface and operation, `Net.send`. -/
abbrev OpName := String

/-- A Typed TLA action that may perform operations. -/
inductive FAct where
  | ret (e : Expr)
  | letAct (x : Var) (e : Expr) (a : FAct)
  | req (c : Expr) (a : FAct)
  | any (bs : List FAct)
  | oneOf (x : Var) (dom : Expr) (a : FAct)
  /-- Perform `n` on the value of `arg`; `x` is its result in `k`. -/
  | op (n : OpName) (arg : Expr) (x : Var) (k : FAct)
  deriving Repr

/-- Induction on an `FAct`, with every branch of an `any` in the hypothesis. -/
theorem FAct.ind {P : FAct → Prop} (ret : ∀ e, P (.ret e))
    (letAct : ∀ x e a, P a → P (.letAct x e a)) (req : ∀ c a, P a → P (.req c a))
    (any : ∀ bs, (∀ a ∈ bs, P a) → P (.any bs))
    (oneOf : ∀ x d a, P a → P (.oneOf x d a))
    (op : ∀ n arg x k, P k → P (.op n arg x k)) : ∀ a, P a :=
  go
where
  go : ∀ a, P a
    | .ret e => ret e
    | .letAct x e a => letAct x e a (go a)
    | .req c a => req c a (go a)
    | .any bs => any bs (gos bs)
    | .oneOf x d a => oneOf x d a (go a)
    | .op n arg x k => op n arg x k (go k)
  gos : ∀ bs : List FAct, ∀ a ∈ bs, P a
    | [] => fun _ h => nomatch h
    | b :: rest => fun a h => (List.mem_cons.1 h).elim (fun e => e ▸ go b) (gos rest a)

/-- The handler's state, in a substituted action. Not an identifier of a `.spock` file. -/
def hV : Var := "#h"
/-- An operation's argument, in the handler's action. -/
def aV : Var := "#a"
/-- What the handler's action returned: the pair of its next state and the result. -/
def rV : Var := "#r"

/-- A handler: per operation, an action over `hV` and `aV` that returns the pair of the
handler's next state and the operation's result. -/
abbrev Ops := List (OpName × Action)

/-- The action of `n`; an operation the handler does not have is never enabled. -/
def Ops.body (H : Ops) (n : OpName) : Action := (H.lookup n).getD (.any [])

mutual
/-- `a` with every `ret e` replaced by `k e`. -/
def graft (k : Expr → Action) : Action → Action
  | .ret e => k e
  | .letAct x e a => .letAct x e (graft k a)
  | .req c a => .req c (graft k a)
  | .any bs => .any (grafts k bs)
  | .oneOf x d a => .oneOf x d (graft k a)
def grafts (k : Expr → Action) : List Action → List Action
  | [] => []
  | a :: rest => graft k a :: grafts k rest
end

theorem grafts_eq (k : Expr → Action) : ∀ bs, grafts k bs = bs.map (graft k)
  | [] => rfl
  | _ :: rest => by simp only [grafts, List.map_cons, grafts_eq k rest]

/-- What follows an operation, at a `ret e` of the handler's action: the handler's state is
the first component of `e`, the result `x` the second, then `rest`. -/
def cont (x : Var) (rest : Action) (e : Expr) : Action :=
  .letAct rV e (.letAct hV (.fst (.var rV)) (.letAct x (.snd (.var rV)) rest))

mutual
/-- **Handler substitution.** -/
def FAct.inline (H : Ops) : FAct → Action
  | .ret e => .ret (.pair e (.var hV))
  | .letAct x e a => .letAct x e (a.inline H)
  | .req c a => .req c (a.inline H)
  | .any bs => .any (FAct.inlines H bs)
  | .oneOf x d a => .oneOf x d (a.inline H)
  | .op n arg x k => .letAct aV arg (graft (cont x (k.inline H)) (H.body n))
def FAct.inlines (H : Ops) : List FAct → List Action
  | [] => []
  | a :: rest => a.inline H :: FAct.inlines H rest
end

theorem FAct.inlines_eq (H : Ops) : ∀ bs, FAct.inlines H bs = bs.map (·.inline H)
  | [] => rfl
  | _ :: rest => by simp only [FAct.inlines, List.map_cons, FAct.inlines_eq H rest]

mutual
/-- An `FAct` without operations is an action. -/
def FAct.plain : FAct → Option Action
  | .ret e => some (.ret e)
  | .letAct x e a => (a.plain).map (.letAct x e)
  | .req c a => (a.plain).map (.req c)
  | .any bs => (FAct.plains bs).map .any
  | .oneOf x d a => (a.plain).map (.oneOf x d)
  | .op .. => none
def FAct.plains : List FAct → Option (List Action)
  | [] => some []
  | a :: rest => match a.plain, FAct.plains rest with
    | some a, some rest => some (a :: rest)
    | _, _ => none
end

/-! ## The leaves of an action -/

/-- A path through `a` from `ρ` reaches `ret e` in the environment `ρ'`. -/
inductive Leaf (cf : Cfg) : Action → ValEnv → ValEnv → Expr → Prop where
  | ret {ρ e} : Leaf cf (.ret e) ρ ρ e
  | letAct {ρ ρ' x e v a e'} : evalM cf .empty ρ e = .ok v → Leaf cf a (ρ.extend x v) ρ' e' →
      Leaf cf (.letAct x e a) ρ ρ' e'
  | req {ρ ρ' c a e'} : evalM cf .empty ρ c = .ok (.bool true) → Leaf cf a ρ ρ' e' → Leaf cf (.req c a) ρ ρ' e'
  | any {ρ ρ' bs a e'} : a ∈ bs → Leaf cf a ρ ρ' e' → Leaf cf (.any bs) ρ ρ' e'
  | oneOf {ρ ρ' x d xs v a e'} : evalM cf .empty ρ d = .ok (.set xs) → v ∈ xs →
      Leaf cf a (ρ.extend x v) ρ' e' → Leaf cf (.oneOf x d a) ρ ρ' e'

/-- A path through `a` from `ρ` errs before it reaches a `ret`. -/
inductive PErr (cf : Cfg) : Action → ValEnv → Prop where
  | letE {ρ x e a} : evalM cf .empty ρ e = .err → PErr cf (.letAct x e a) ρ
  | letAct {ρ x e v a} : evalM cf .empty ρ e = .ok v → PErr cf a (ρ.extend x v) → PErr cf (.letAct x e a) ρ
  | reqE {ρ c a} : (∀ b, evalM cf .empty ρ c ≠ .ok (.bool b)) → PErr cf (.req c a) ρ
  | req {ρ c a} : evalM cf .empty ρ c = .ok (.bool true) → PErr cf a ρ → PErr cf (.req c a) ρ
  | any {ρ bs a} : a ∈ bs → PErr cf a ρ → PErr cf (.any bs) ρ
  | oneOfE {ρ x d a} : (∀ xs, evalM cf .empty ρ d ≠ .ok (.set xs)) → PErr cf (.oneOf x d a) ρ
  | oneOf {ρ x d xs v a} : evalM cf .empty ρ d = .ok (.set xs) → v ∈ xs → PErr cf a (ρ.extend x v) →
      PErr cf (.oneOf x d a) ρ

mutual
/-- The variables an action binds. -/
def binders : Action → List Var
  | .ret _ => []
  | .letAct x _ a => x :: binders a
  | .req _ a => binders a
  | .any bs => bindersL bs
  | .oneOf x _ a => x :: binders a
def bindersL : List Action → List Var
  | [] => []
  | a :: rest => binders a ++ bindersL rest
end

theorem mem_bindersL {bs : List Action} {a : Action} (h : a ∈ bs) {x : Var} (hx : x ∈ binders a) :
    x ∈ bindersL bs := by
  induction bs with
  | nil => cases h
  | cons b rest ih =>
    simp only [bindersL, List.mem_append]
    rcases List.mem_cons.1 h with rfl | h
    · exact Or.inl hx
    · exact Or.inr (ih h)

/-- A leaf's environment differs from the start only at the action's binders. -/
theorem Leaf.agree {a : Action} {ρ ρ' : ValEnv} {e : Expr} (h : Leaf cf a ρ ρ' e) :
    ∀ y, y ∉ binders a → ρ' y = ρ y := by
  induction h with
  | ret => intros; rfl
  | letAct _ _ ih =>
    intro y hy
    simp only [binders, List.mem_cons, not_or] at hy
    rw [ih y hy.2]; simp [ValEnv.extend, hy.1]
  | req _ _ ih => intro y hy; exact ih y (by simpa [binders] using hy)
  | any hm _ ih => intro y hy; exact ih y fun hb => hy (by simpa [binders] using mem_bindersL hm hb)
  | oneOf _ _ _ ih =>
    intro y hy
    simp only [binders, List.mem_cons, not_or] at hy
    rw [ih y hy.2]; simp [ValEnv.extend, hy.1]

/-- **A successor of a grafted action** is a successor of `k e` at a leaf `e`. -/
theorem graft_mem (k : Expr → Action) (s : Val) : ∀ (a : Action) (ρ : ValEnv),
    s ∈ (evalActionM cf ρ (graft k a)).1 ↔ ∃ ρ' e, Leaf cf a ρ ρ' e ∧ s ∈ (evalActionM cf ρ' (k e)).1 := by
  intro a
  induction a using Action.ind with
  | ret e =>
    intro ρ
    simp only [graft]
    exact ⟨fun h => ⟨ρ, e, .ret, h⟩, fun ⟨_, _, hl, h⟩ => by cases hl; exact h⟩
  | letAct x e a ih =>
    intro ρ
    simp only [graft, evalActionM]
    cases he : evalM cf .empty ρ e with
    | err =>
      simp only [List.not_mem_nil, false_iff]
      rintro ⟨_, _, hl, -⟩; cases hl with | letAct h _ => rw [he] at h; cases h
    | ok v =>
      simp only [ih]
      constructor
      · rintro ⟨ρ', e', hl, h⟩; exact ⟨ρ', e', .letAct he hl, h⟩
      · rintro ⟨ρ', e', hl, h⟩
        cases hl with | letAct h1 hl => rw [he] at h1; cases h1; exact ⟨ρ', e', hl, h⟩
  | req c a ih =>
    intro ρ
    simp only [graft, evalActionM]
    constructor
    · intro h
      cases hc : evalM cf .empty ρ c with
      | err => rw [hc] at h; cases h
      | ok v =>
        rw [hc] at h
        cases v with
        | bool b =>
          cases b with
          | false => cases h
          | true => obtain ⟨ρ', e', hl, h⟩ := (ih ρ).1 h; exact ⟨ρ', e', .req hc hl, h⟩
        | _ => cases h
    · rintro ⟨ρ', e', hl, h⟩
      cases hl with | req hc hl => rw [hc]; exact (ih ρ).2 ⟨ρ', e', hl, h⟩
  | any bs ih =>
    intro ρ
    simp only [graft, grafts_eq, evalAction_any_mem, List.mem_map]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, h⟩
      obtain ⟨ρ', e', hl, h⟩ := (ih a ha ρ).1 h
      exact ⟨ρ', e', .any ha hl, h⟩
    · rintro ⟨ρ', e', hl, h⟩
      cases hl with | any ha hl => exact ⟨_, ⟨_, ha, rfl⟩, (ih _ ha ρ).2 ⟨ρ', e', hl, h⟩⟩
  | oneOf x d a ih =>
    intro ρ
    simp only [graft, evalActionM]
    constructor
    · intro h
      cases hd : evalM cf .empty ρ d with
      | err => rw [hd] at h; cases h
      | ok v =>
        rw [hd] at h
        cases v with
        | set xs =>
          obtain ⟨v, hv, h⟩ := evalOneOfList_mem.1 h
          obtain ⟨ρ', e', hl, h⟩ := (ih _).1 h
          exact ⟨ρ', e', .oneOf hd (mem_sortVals.1 hv) hl, h⟩
        | _ => cases h
    · rintro ⟨ρ', e', hl, h⟩
      cases hl with
      | oneOf hd hv hl =>
        rw [hd]
        exact evalOneOfList_mem.2 ⟨_, mem_sortVals.2 hv, (ih _).2 ⟨ρ', e', hl, h⟩⟩

/-- **A grafted action errs** where the action errs before a leaf, or `k e` errs at a leaf. -/
theorem graft_err (k : Expr → Action) : ∀ (a : Action) (ρ : ValEnv),
    (evalActionM cf ρ (graft k a)).2 = true ↔
      PErr cf a ρ ∨ ∃ ρ' e, Leaf cf a ρ ρ' e ∧ (evalActionM cf ρ' (k e)).2 = true := by
  intro a
  induction a using Action.ind with
  | ret e =>
    intro ρ
    simp only [graft]
    exact ⟨fun h => .inr ⟨ρ, e, .ret, h⟩, fun h => by
      rcases h with h | ⟨_, _, hl, h⟩
      · cases h
      · cases hl; exact h⟩
  | letAct x e a ih =>
    intro ρ
    simp only [graft, evalActionM]
    cases he : evalM cf .empty ρ e with
    | err => simp only [true_iff]; exact .inl (.letE he)
    | ok v =>
      simp only [ih]
      constructor
      · rintro (h | ⟨ρ', e', hl, h⟩)
        · exact .inl (.letAct he h)
        · exact .inr ⟨ρ', e', .letAct he hl, h⟩
      · rintro (h | ⟨ρ', e', hl, h⟩)
        · cases h with
          | letE h1 => rw [he] at h1; cases h1
          | letAct h1 h => rw [he] at h1; cases h1; exact .inl h
        · cases hl with | letAct h1 hl => rw [he] at h1; cases h1; exact .inr ⟨ρ', e', hl, h⟩
  | req c a ih =>
    intro ρ
    simp only [graft, evalActionM]
    cases hc : evalM cf .empty ρ c with
    | err => simp only [true_iff]; exact .inl (.reqE fun b h => by rw [hc] at h; cases h)
    | ok v =>
      have hne : (∀ b, v ≠ .bool b) → PErr cf (.req c a) ρ := fun h =>
        .reqE fun b h' => by rw [hc] at h'; cases h'; exact h b rfl
      cases v with
      | bool b =>
        cases b with
        | true =>
          simp only [ih]
          constructor
          · rintro (h | ⟨ρ', e', hl, h⟩)
            · exact .inl (.req hc h)
            · exact .inr ⟨ρ', e', .req hc hl, h⟩
          · rintro (h | ⟨ρ', e', hl, h⟩)
            · cases h with
              | reqE h1 => exact absurd hc (h1 true)
              | req _ h => exact .inl h
            · cases hl with | req _ hl => exact .inr ⟨ρ', e', hl, h⟩
        | false =>
          simp only [Bool.false_eq_true, false_iff]
          rintro (h | ⟨ρ', e', hl, h⟩)
          · cases h with
            | reqE h1 => exact absurd hc (h1 false)
            | req h1 _ => rw [hc] at h1; cases h1
          · cases hl with | req h1 _ => rw [hc] at h1; cases h1
      | _ => simp only [true_iff]; exact .inl (hne (by intro b h; cases h))
  | any bs ih =>
    intro ρ
    simp only [graft, grafts_eq, evalAction_any_err, List.mem_map]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, h⟩
      rcases (ih a ha ρ).1 h with h | ⟨ρ', e', hl, h⟩
      · exact .inl (.any ha h)
      · exact .inr ⟨ρ', e', .any ha hl, h⟩
    · rintro (h | ⟨ρ', e', hl, h⟩)
      · cases h with | any ha h => exact ⟨_, ⟨_, ha, rfl⟩, (ih _ ha ρ).2 (.inl h)⟩
      · cases hl with | any ha hl => exact ⟨_, ⟨_, ha, rfl⟩, (ih _ ha ρ).2 (.inr ⟨ρ', e', hl, h⟩)⟩
  | oneOf x d a ih =>
    intro ρ
    simp only [graft, evalActionM]
    cases hd : evalM cf .empty ρ d with
    | err => simp only [true_iff]; exact .inl (.oneOfE fun xs h => by rw [hd] at h; cases h)
    | ok v =>
      have hne : (∀ xs, v ≠ .set xs) → PErr cf (.oneOf x d a) ρ := fun h =>
        .oneOfE fun xs h' => by rw [hd] at h'; cases h'; exact h xs rfl
      cases v with
      | set xs =>
        simp only [evalOneOfList_err, ih]
        constructor
        · rintro ⟨v, hv, h | ⟨ρ', e', hl, h⟩⟩
          · exact .inl (.oneOf hd (mem_sortVals.1 hv) h)
          · exact .inr ⟨ρ', e', .oneOf hd (mem_sortVals.1 hv) hl, h⟩
        · rintro (h | ⟨ρ', e', hl, h⟩)
          · cases h with
            | oneOfE h1 => exact absurd hd (h1 xs)
            | oneOf h1 hv h =>
              rw [hd] at h1; cases h1
              exact ⟨_, mem_sortVals.2 hv, .inl h⟩
          · cases hl with
            | oneOf h1 hv hl =>
              rw [hd] at h1; cases h1
              exact ⟨_, mem_sortVals.2 hv, .inr ⟨ρ', e', hl, h⟩⟩
      | _ => simp only [true_iff]; exact .inl (hne (by intro b h; cases h))

theorem graft_ret : ∀ a : Action, graft .ret a = a := by
  intro a
  induction a using Action.ind with
  | ret e => rfl
  | letAct x e a ih => simp only [graft, ih]
  | req c a ih => simp only [graft, ih]
  | any bs ih =>
    simp only [graft, grafts_eq]
    congr 1
    conv => rhs; rw [← List.map_id bs]
    exact List.map_congr_left fun a ha => ih a ha
  | oneOf x d a ih => simp only [graft, ih]

/-- A successor of an action is the value of a leaf. -/
theorem evalAction_mem_leaf (a : Action) (ρ : ValEnv) (v : Val) :
    v ∈ (evalActionM cf ρ a).1 ↔ ∃ ρ' e, Leaf cf a ρ ρ' e ∧ evalM cf .empty ρ' e = .ok v := by
  have h := graft_mem (cf := cf) .ret v a ρ
  rw [graft_ret] at h
  rw [h]
  refine exists_congr fun ρ' => exists_congr fun e => and_congr_right fun _ => ?_
  simp only [evalActionM]
  cases evalM cf .empty ρ' e with
  | ok w => simp [eq_comm]
  | err => simp

/-- An action errs before a leaf, or at one. -/
theorem evalAction_err_leaf (a : Action) (ρ : ValEnv) :
    (evalActionM cf ρ a).2 = true ↔ PErr cf a ρ ∨ ∃ ρ' e, Leaf cf a ρ ρ' e ∧ evalM cf .empty ρ' e = .err := by
  have h := graft_err (cf := cf) .ret a ρ
  rw [graft_ret] at h
  rw [h]
  refine or_congr_right (exists_congr fun ρ' => exists_congr fun e => and_congr_right fun _ => ?_)
  simp only [evalActionM]
  cases evalM cf .empty ρ' e <;> simp

end Pipeline
