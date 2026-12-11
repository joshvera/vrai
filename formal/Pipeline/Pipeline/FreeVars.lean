import TypedTLA.Mode

/-!
# Free variables of Typed TLA expressions and actions

`evalM c δ ρ e` reads `ρ` at the free variables of `e` only (`eval_congr`), and
`evalActionM c ρ a` at those of `a` (`evalAction_congr`), under every mode `c` (M9): at the
default mode these are `eval` and `evalAction` (`evalM_default`, `evalActionM_default`). Handler substitution (`Pipeline/Fx.lean`) needs both: a
handler's operation means the same wherever it is inlined, and what follows an operation does
not read the names the operation's body binds.
-/

namespace Pipeline

open TypedTLA

/-- The free variables of an expression, with repetitions. -/
def free : Expr → List Var
  | .var x => [x]
  | .boolLit _ | .intLit _ | .bvLit .. | .atomLit _ | .setEmpty | .mapEmpty | .seqEmpty => []
  | .not e | .bvNot e | .bvCast _ _ e | .bvToInt e | .fst e | .snd e | .inl e | .inr e | .mapDom e | .head e | .tail e
  | .seqLen e | .seqSingle e | .call _ e | .setCard e | .bigUnion e | .powerset e => free e
  | .and a b | .or a b | .imp a b | .eq a b | .add a b | .sub a b | .mul a b | .div a b
  | .mod a b | .lt a b | .le a b | .bvArith _ _ a b | .bvDivRem _ a b | .bvBitwise _ a b
  | .bvCmp _ a b | .pair a b | .setInsert a b | .rangeSet a b | .mem a b | .setUnion a b
  | .setInter a b | .setDiff a b | .mapIdx a b | .seqAppend a b | .seqIdx a b
  | .setMaps a b => free a ++ free b
  | .ite a b c | .mapUpdate a b c | .seqSlice a b c => free a ++ (free b ++ free c)
  | .letIn x a b | .forallIn x a b | .existsIn x a b | .mapOf x a b | .choose x a b =>
    free a ++ (free b).filter (· ≠ x)
  | .matchSum s x l y r => free s ++ ((free l).filter (· ≠ x) ++ (free r).filter (· ≠ y))
  | .comp x d p b => free d ++ ((free p).filter (· ≠ x) ++ (free b).filter (· ≠ x))
  | .letRec _ x body e => (free body).filter (· ≠ x) ++ free e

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
theorem eval_congr {c : Cfg} : ∀ (e : Expr) {δ : FnEnv} {ρ ρ' : ValEnv},
    (∀ x ∈ free e, ρ x = ρ' x) → evalM c δ ρ e = evalM c δ ρ' e := by
  intro e
  induction e with
  | var x => intro δ ρ ρ' h; simp only [evalM, h x (by simp [free])]
  | boolLit | intLit | bvLit | atomLit | setEmpty | mapEmpty | seqEmpty => intros; rfl
  | not e ih | bvNot e ih | bvCast _ _ e ih | bvToInt e ih | fst e ih | snd e ih | inl e ih | inr e ih | mapDom e ih | head e ih
  | tail e ih | seqLen e ih | seqSingle e ih | call _ e ih | setCard e ih | bigUnion e ih
  | powerset e ih =>
    intro δ ρ ρ' h; simp only [evalM, ih (δ := δ) h]
  | letRec f x body e ihb ihe =>
    intro δ ρ ρ' h
    simp only [free, List.mem_append] at h
    have hb : (fun (g : Val → EvalRes) v => evalM c (δ.extend f g) (ρ.extend x v) body) =
        fun g v => evalM c (δ.extend f g) (ρ'.extend x v) body :=
      funext fun g => funext fun v => ihb (agree_extend (fun y hy => h y (Or.inl hy)) v)
    simp only [evalM, hb]
    exact ihe fun y hy => h y (Or.inr hy)
  | and a b iha ihb | or a b iha ihb | imp a b iha ihb | eq a b iha ihb | add a b iha ihb
  | sub a b iha ihb | mul a b iha ihb | div a b iha ihb | mod a b iha ihb | lt a b iha ihb
  | le a b iha ihb | bvArith _ _ a b iha ihb | bvDivRem _ a b iha ihb | bvBitwise _ a b iha ihb
  | bvCmp _ a b iha ihb | pair a b iha ihb | setInsert a b iha ihb | rangeSet a b iha ihb
  | mem a b iha ihb | setUnion a b iha ihb | setInter a b iha ihb | setDiff a b iha ihb
  | mapIdx a b iha ihb | seqAppend a b iha ihb | seqIdx a b iha ihb | setMaps a b iha ihb =>
    intro δ ρ ρ' h
    simp only [free, List.mem_append] at h
    simp only [evalM, iha (δ := δ) fun x hx => h x (Or.inl hx), ihb (δ := δ) fun x hx => h x (Or.inr hx)]
  | ite a b c iha ihb ihc | mapUpdate a b c iha ihb ihc | seqSlice a b c iha ihb ihc =>
    intro δ ρ ρ' h
    simp only [free, List.mem_append] at h
    simp only [evalM, iha (δ := δ) fun x hx => h x (Or.inl hx), ihb (δ := δ) fun x hx => h x (Or.inr (Or.inl hx)),
      ihc (δ := δ) fun x hx => h x (Or.inr (Or.inr hx))]
  | letIn x a b iha ihb | forallIn x a b iha ihb | existsIn x a b iha ihb | mapOf x a b iha ihb
  | choose x a b iha ihb =>
    intro δ ρ ρ' h
    simp only [free, List.mem_append] at h
    have hb : ∀ v, evalM c δ (ρ.extend x v) b = evalM c δ (ρ'.extend x v) b :=
      fun v => ihb (δ := δ) (agree_extend (fun y hy => h y (Or.inr hy)) v)
    simp only [evalM, iha (δ := δ) fun x hx => h x (Or.inl hx), hb]
  | matchSum s x l y r ihs ihl ihr =>
    intro δ ρ ρ' h
    simp only [free, List.mem_append] at h
    have hl : ∀ v, evalM c δ (ρ.extend x v) l = evalM c δ (ρ'.extend x v) l :=
      fun v => ihl (δ := δ) (agree_extend (fun z hz => h z (Or.inr (Or.inl hz))) v)
    have hr : ∀ v, evalM c δ (ρ.extend y v) r = evalM c δ (ρ'.extend y v) r :=
      fun v => ihr (δ := δ) (agree_extend (fun z hz => h z (Or.inr (Or.inr hz))) v)
    simp only [evalM, ihs (δ := δ) fun x hx => h x (Or.inl hx), hl, hr]
  | comp x d p b ihd ihp ihb =>
    intro δ ρ ρ' h
    simp only [free, List.mem_append] at h
    have hp : ∀ v, evalM c δ (ρ.extend x v) p = evalM c δ (ρ'.extend x v) p :=
      fun v => ihp (δ := δ) (agree_extend (fun z hz => h z (Or.inr (Or.inl hz))) v)
    have hb : ∀ v, evalM c δ (ρ.extend x v) b = evalM c δ (ρ'.extend x v) b :=
      fun v => ihb (δ := δ) (agree_extend (fun z hz => h z (Or.inr (Or.inr hz))) v)
    simp only [evalM, ihd (δ := δ) fun x hx => h x (Or.inl hx), hp, hb]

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

/-- `evalActionM` on `any`, branch by branch, as `evalAction` reads it. -/
theorem evalActionM_any_nil {c : Cfg} {ρ : ValEnv} : evalActionM c ρ (.any []) = ([], false) := by
  simp [evalActionM, evalActionsM]

theorem evalActionM_any_cons {c : Cfg} {ρ : ValEnv} {a : Action} {rest : List Action} :
    evalActionM c ρ (.any (a :: rest)) =
      ((evalActionM c ρ a).1 ++ (evalActionM c ρ (.any rest)).1,
       (evalActionM c ρ a).2 || (evalActionM c ρ (.any rest)).2) := by
  simp [evalActionM, evalActionsM]

theorem evalAction_any_mem {c : Cfg} {ρ : ValEnv} {bs : List Action} {s : Val} :
    s ∈ (evalActionM c ρ (.any bs)).1 ↔ ∃ a ∈ bs, s ∈ (evalActionM c ρ a).1 := by
  induction bs with
  | nil => simp [evalActionM_any_nil]
  | cons b rest ih => simp [evalActionM_any_cons, ih]

theorem evalAction_any_err {c : Cfg} {ρ : ValEnv} {bs : List Action} :
    (evalActionM c ρ (.any bs)).2 = true ↔ ∃ a ∈ bs, (evalActionM c ρ a).2 = true := by
  induction bs with
  | nil => simp [evalActionM_any_nil]
  | cons b rest ih => simp [evalActionM_any_cons, ih]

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
theorem evalAction_congr {c : Cfg} : ∀ (a : Action) {ρ ρ' : ValEnv},
    (∀ x ∈ freeA a, ρ x = ρ' x) → evalActionM c ρ a = evalActionM c ρ' a := by
  intro a
  induction a using Action.ind with
  | ret e => intro ρ ρ' h; simp only [evalActionM, eval_congr e h]
  | letAct x e a ih =>
    intro ρ ρ' h
    simp only [freeA, List.mem_append] at h
    have ha : ∀ v, evalActionM c (ρ.extend x v) a = evalActionM c (ρ'.extend x v) a :=
      fun v => ih (agree_extend (fun y hy => h y (Or.inr hy)) v)
    simp only [evalActionM, eval_congr e fun x hx => h x (Or.inl hx), ha]
  | req c a ih =>
    intro ρ ρ' h
    simp only [freeA, List.mem_append] at h
    simp only [evalActionM, eval_congr c fun x hx => h x (Or.inl hx), ih fun x hx => h x (Or.inr hx)]
  | any bs ih =>
    intro ρ ρ' h
    simp only [freeA] at h
    induction bs with
    | nil => simp only [evalActionM_any_nil]
    | cons b rest ihr =>
      simp only [evalActionM_any_cons]
      rw [ih b List.mem_cons_self fun x hx => h x (mem_freeAs List.mem_cons_self hx),
        ihr (fun a ha => ih a (List.mem_cons_of_mem _ ha))
          (fun x hx => h x (by simp only [freeAs, List.mem_append]; exact Or.inr hx))]
  | oneOf x d a ih =>
    intro ρ ρ' h
    simp only [freeA, List.mem_append] at h
    have ha : (fun v => evalActionM c (ρ.extend x v) a) = fun v => evalActionM c (ρ'.extend x v) a :=
      funext fun v => ih (agree_extend (fun y hy => h y (Or.inr hy)) v)
    simp only [evalActionM, eval_congr d fun x hx => h x (Or.inl hx), ha]

end Pipeline
