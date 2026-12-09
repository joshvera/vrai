import TypedTLA.Actions

/-!
# Free variables of Typed TLA expressions and actions

`eval ρ e` reads `ρ` at the free variables of `e` only (`eval_congr`), and `evalAction ρ a` at
those of `a` (`evalAction_congr`). Handler substitution (`Pipeline/Fx.lean`) needs both: a
handler's operation means the same wherever it is inlined, and what follows an operation does
not read the names the operation's body binds.
-/

namespace Pipeline

open TypedTLA

/-- The free variables of an expression, with repetitions. -/
def free : Expr → List Var
  | .var x => [x]
  | .boolLit _ | .intLit _ | .bvLit .. | .atomLit _ | .setEmpty | .mapEmpty | .seqEmpty => []
  | .not e | .bvNot e | .fst e | .snd e | .inl e | .inr e | .mapDom e | .head e | .tail e
  | .seqLen e => free e
  | .and a b | .or a b | .imp a b | .eq a b | .add a b | .sub a b | .mul a b | .div a b
  | .mod a b | .lt a b | .le a b | .bvArith _ _ a b | .bvDivRem _ a b | .bvBitwise _ a b
  | .bvCmp _ a b | .pair a b | .setInsert a b | .rangeSet a b | .mem a b | .setUnion a b
  | .setInter a b | .setDiff a b | .mapIdx a b | .seqAppend a b | .seqIdx a b => free a ++ free b
  | .ite a b c | .mapUpdate a b c => free a ++ (free b ++ free c)
  | .letIn x a b | .forallIn x a b | .existsIn x a b | .mapOf x a b | .choose x a b =>
    free a ++ (free b).filter (· ≠ x)
  | .matchSum s x l y r => free s ++ ((free l).filter (· ≠ x) ++ (free r).filter (· ≠ y))
  | .comp x d p b => free d ++ ((free p).filter (· ≠ x) ++ (free b).filter (· ≠ x))

theorem agree_extend {ρ ρ' : ValEnv} {fv : List Var} {x : Var}
    (h : ∀ y ∈ fv.filter (· ≠ x), ρ y = ρ' y) (v : Val) :
    ∀ y ∈ fv, ρ.extend x v y = ρ'.extend x v y := by
  intro y hy
  unfold ValEnv.extend
  by_cases hx : y = x
  · simp [hx]
  · simp only [hx, ite_false]
    exact h y (List.mem_filter.2 ⟨hy, by simpa using hx⟩)

/-- **Coincidence**: environments that agree on the free variables give the same value. -/
theorem eval_congr : ∀ (e : Expr) {ρ ρ' : ValEnv}, (∀ x ∈ free e, ρ x = ρ' x) →
    eval ρ e = eval ρ' e := by
  intro e
  induction e with
  | var x => intro ρ ρ' h; simp only [eval, h x (by simp [free])]
  | boolLit | intLit | bvLit | atomLit | setEmpty | mapEmpty | seqEmpty => intros; rfl
  | not e ih | bvNot e ih | fst e ih | snd e ih | inl e ih | inr e ih | mapDom e ih | head e ih
  | tail e ih | seqLen e ih =>
    intro ρ ρ' h; simp only [eval, ih h]
  | and a b iha ihb | or a b iha ihb | imp a b iha ihb | eq a b iha ihb | add a b iha ihb
  | sub a b iha ihb | mul a b iha ihb | div a b iha ihb | mod a b iha ihb | lt a b iha ihb
  | le a b iha ihb | bvArith _ _ a b iha ihb | bvDivRem _ a b iha ihb | bvBitwise _ a b iha ihb
  | bvCmp _ a b iha ihb | pair a b iha ihb | setInsert a b iha ihb | rangeSet a b iha ihb
  | mem a b iha ihb | setUnion a b iha ihb | setInter a b iha ihb | setDiff a b iha ihb
  | mapIdx a b iha ihb | seqAppend a b iha ihb | seqIdx a b iha ihb =>
    intro ρ ρ' h
    simp only [free, List.mem_append] at h
    simp only [eval, iha fun x hx => h x (Or.inl hx), ihb fun x hx => h x (Or.inr hx)]
  | ite a b c iha ihb ihc | mapUpdate a b c iha ihb ihc =>
    intro ρ ρ' h
    simp only [free, List.mem_append] at h
    simp only [eval, iha fun x hx => h x (Or.inl hx), ihb fun x hx => h x (Or.inr (Or.inl hx)),
      ihc fun x hx => h x (Or.inr (Or.inr hx))]
  | letIn x a b iha ihb | forallIn x a b iha ihb | existsIn x a b iha ihb | mapOf x a b iha ihb
  | choose x a b iha ihb =>
    intro ρ ρ' h
    simp only [free, List.mem_append] at h
    have hb : ∀ v, eval (ρ.extend x v) b = eval (ρ'.extend x v) b :=
      fun v => ihb (agree_extend (fun y hy => h y (Or.inr hy)) v)
    simp only [eval, iha fun x hx => h x (Or.inl hx), hb]
  | matchSum s x l y r ihs ihl ihr =>
    intro ρ ρ' h
    simp only [free, List.mem_append] at h
    have hl : ∀ v, eval (ρ.extend x v) l = eval (ρ'.extend x v) l :=
      fun v => ihl (agree_extend (fun z hz => h z (Or.inr (Or.inl hz))) v)
    have hr : ∀ v, eval (ρ.extend y v) r = eval (ρ'.extend y v) r :=
      fun v => ihr (agree_extend (fun z hz => h z (Or.inr (Or.inr hz))) v)
    simp only [eval, ihs fun x hx => h x (Or.inl hx), hl, hr]
  | comp x d p b ihd ihp ihb =>
    intro ρ ρ' h
    simp only [free, List.mem_append] at h
    have hp : ∀ v, eval (ρ.extend x v) p = eval (ρ'.extend x v) p :=
      fun v => ihp (agree_extend (fun z hz => h z (Or.inr (Or.inl hz))) v)
    have hb : ∀ v, eval (ρ.extend x v) b = eval (ρ'.extend x v) b :=
      fun v => ihb (agree_extend (fun z hz => h z (Or.inr (Or.inr hz))) v)
    simp only [eval, ihd fun x hx => h x (Or.inl hx), hp, hb]

/-! ## Actions -/

/-- Induction on an action, with every branch of an `any` in the hypothesis. -/
theorem Action.ind {P : Action → Prop} (ret : ∀ e, P (.ret e))
    (letAct : ∀ x e a, P a → P (.letAct x e a)) (req : ∀ c a, P a → P (.req c a))
    (any : ∀ bs, (∀ a ∈ bs, P a) → P (.any bs))
    (oneOf : ∀ x d a, P a → P (.oneOf x d a)) : ∀ a, P a :=
  go
where
  go : ∀ a, P a
    | .ret e => ret e
    | .letAct x e a => letAct x e a (go a)
    | .req c a => req c a (go a)
    | .any bs => any bs (gos bs)
    | .oneOf x d a => oneOf x d a (go a)
  gos : ∀ bs : List Action, ∀ a ∈ bs, P a
    | [] => fun _ h => nomatch h
    | b :: rest => fun a h => (List.mem_cons.1 h).elim (fun e => e ▸ go b) (gos rest a)

theorem evalAction_any_mem {ρ : ValEnv} {bs : List Action} {s : Val} :
    s ∈ (evalAction ρ (.any bs)).1 ↔ ∃ a ∈ bs, s ∈ (evalAction ρ a).1 := by
  induction bs with
  | nil => simp [evalAction]
  | cons b rest ih => simp [evalAction, ih]

theorem evalAction_any_err {ρ : ValEnv} {bs : List Action} :
    (evalAction ρ (.any bs)).2 = true ↔ ∃ a ∈ bs, (evalAction ρ a).2 = true := by
  induction bs with
  | nil => simp [evalAction]
  | cons b rest ih => simp [evalAction, ih]

theorem evalOneOfList_err {f : Val → List Val × Bool} {xs : List Val} :
    (evalAction.evalOneOfList f xs).2 = true ↔ ∃ v ∈ xs, (f v).2 = true := by
  induction xs with
  | nil => simp [evalAction.evalOneOfList]
  | cons v vs ih => simp [evalAction.evalOneOfList, ih]

mutual
/-- The free variables of an action. -/
def freeA : Action → List Var
  | .ret e => free e
  | .letAct x e a => free e ++ (freeA a).filter (· ≠ x)
  | .req c a => free c ++ freeA a
  | .any bs => freeAs bs
  | .oneOf x d a => free d ++ (freeA a).filter (· ≠ x)
def freeAs : List Action → List Var
  | [] => []
  | a :: rest => freeA a ++ freeAs rest
end

theorem mem_freeAs {bs : List Action} {a : Action} (h : a ∈ bs) {x : Var} (hx : x ∈ freeA a) :
    x ∈ freeAs bs := by
  induction bs with
  | nil => cases h
  | cons b rest ih =>
    simp only [freeAs, List.mem_append]
    rcases List.mem_cons.1 h with rfl | h
    · exact Or.inl hx
    · exact Or.inr (ih h)

/-- **Coincidence for actions.** -/
theorem evalAction_congr : ∀ (a : Action) {ρ ρ' : ValEnv}, (∀ x ∈ freeA a, ρ x = ρ' x) →
    evalAction ρ a = evalAction ρ' a := by
  intro a
  induction a using Action.ind with
  | ret e => intro ρ ρ' h; simp only [evalAction, eval_congr e h]
  | letAct x e a ih =>
    intro ρ ρ' h
    simp only [freeA, List.mem_append] at h
    have ha : ∀ v, evalAction (ρ.extend x v) a = evalAction (ρ'.extend x v) a :=
      fun v => ih (agree_extend (fun y hy => h y (Or.inr hy)) v)
    simp only [evalAction, eval_congr e fun x hx => h x (Or.inl hx), ha]
  | req c a ih =>
    intro ρ ρ' h
    simp only [freeA, List.mem_append] at h
    simp only [evalAction, eval_congr c fun x hx => h x (Or.inl hx), ih fun x hx => h x (Or.inr hx)]
  | any bs ih =>
    intro ρ ρ' h
    simp only [freeA] at h
    induction bs with
    | nil => simp only [evalAction]
    | cons b rest ihr =>
      simp only [evalAction]
      rw [ih b List.mem_cons_self fun x hx => h x (mem_freeAs List.mem_cons_self hx),
        ihr (fun a ha => ih a (List.mem_cons_of_mem _ ha))
          (fun x hx => h x (by simp only [freeAs, List.mem_append]; exact Or.inr hx))]
  | oneOf x d a ih =>
    intro ρ ρ' h
    simp only [freeA, List.mem_append] at h
    have ha : (fun v => evalAction (ρ.extend x v) a) = fun v => evalAction (ρ'.extend x v) a :=
      funext fun v => ih (agree_extend (fun y hy => h y (Or.inr hy)) v)
    simp only [evalAction, eval_congr d fun x hx => h x (Or.inl hx), ha]

end Pipeline
