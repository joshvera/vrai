import Pipeline.Lowering.AEq
import Pipeline.SymEval

/-!
# Right-hand aliases (F0020, #249)

A right alias can leave two names for one left variable. Substitute on the right
before using the existing single-target comparison. Only data variables are
renamed. Function names live in a separate environment.
-/

namespace Pipeline.Lowering.Alias

open TypedTLA

/-- Override a simultaneous renaming at the binder that shadows the old entry. -/
def bind (σ : Var → Var) (x y : Var) : Var → Var :=
  fun u => if u = x then y else σ u

/-- Keep the binder unless it would capture the image of another free variable.
In that case choose a string longer than every such image. -/
def binder (σ : Var → Var) (x : Var) (fv : List Var) : Var :=
  let names := (fv.filter (· ≠ x)).map σ
  if x ∈ names then
    String.ofList (List.replicate ((0 :: names.map String.length).max (by simp) + 1) '_')
  else x

theorem agreeUnder (σ : Var → Var) (x : Var) (fv : List Var) (ρ : ValEnv) (v : Val) :
    ∀ u ∈ fv, ValEnv.extend (ρ ∘ σ) x v u =
      ρ.extend (binder σ x fv) v (bind σ x (binder σ x fv) u) := by
  intro u hu
  by_cases hx : u = x
  · simp [hx, bind, ValEnv.extend]
  have hm : σ u ∈ (fv.filter (· ≠ x)).map σ :=
    List.mem_map_of_mem (List.mem_filter.mpr ⟨hu, by simpa using hx⟩)
  have ne : σ u ≠ binder σ x fv := by
    unfold binder
    dsimp only
    split
    · intro he
      have hle := List.le_max_of_mem (List.mem_cons_of_mem 0
        (List.mem_map_of_mem (f := String.length) hm))
      have he' := congrArg String.length he
      rw [String.length_ofList, List.length_replicate] at he'
      omega
    · next h => exact fun he => h (he ▸ hm)
  simp [bind, ValEnv.extend, hx, ne]

/-- Capture-avoiding renaming, including each expression binder's own scope. -/
def renameE (σ : Var → Var) : Expr → Expr
  | .var x => .var (σ x)
  | .not a => .not (renameE σ a)
  | .and a b => .and (renameE σ a) (renameE σ b)
  | .or a b => .or (renameE σ a) (renameE σ b)
  | .imp a b => .imp (renameE σ a) (renameE σ b)
  | .ite a b d => .ite (renameE σ a) (renameE σ b) (renameE σ d)
  | .eq a b => .eq (renameE σ a) (renameE σ b)
  | .add a b => .add (renameE σ a) (renameE σ b)
  | .sub a b => .sub (renameE σ a) (renameE σ b)
  | .mul a b => .mul (renameE σ a) (renameE σ b)
  | .div a b => .div (renameE σ a) (renameE σ b)
  | .mod a b => .mod (renameE σ a) (renameE σ b)
  | .lt a b => .lt (renameE σ a) (renameE σ b)
  | .le a b => .le (renameE σ a) (renameE σ b)
  | .bvArith m op a b => .bvArith m op (renameE σ a) (renameE σ b)
  | .bvDivRem r a b => .bvDivRem r (renameE σ a) (renameE σ b)
  | .bvBitwise op a b => .bvBitwise op (renameE σ a) (renameE σ b)
  | .bvNot a => .bvNot (renameE σ a)
  | .bvCmp t a b => .bvCmp t (renameE σ a) (renameE σ b)
  | .bvCast s w a => .bvCast s w (renameE σ a)
  | .bvToInt a => .bvToInt (renameE σ a)
  | .letIn x d b =>
    let y := binder σ x (free b)
    .letIn y (renameE σ d) (renameE (bind σ x y) b)
  | .pair a b => .pair (renameE σ a) (renameE σ b)
  | .fst a => .fst (renameE σ a)
  | .snd a => .snd (renameE σ a)
  | .inl a => .inl (renameE σ a)
  | .inr a => .inr (renameE σ a)
  | .matchSum s x l y r =>
    let u := binder σ x (free l)
    let v := binder σ y (free r)
    .matchSum (renameE σ s) u (renameE (bind σ x u) l) v (renameE (bind σ y v) r)
  | .setInsert a b => .setInsert (renameE σ a) (renameE σ b)
  | .rangeSet a b => .rangeSet (renameE σ a) (renameE σ b)
  | .mem a b => .mem (renameE σ a) (renameE σ b)
  | .setUnion a b => .setUnion (renameE σ a) (renameE σ b)
  | .setInter a b => .setInter (renameE σ a) (renameE σ b)
  | .setDiff a b => .setDiff (renameE σ a) (renameE σ b)
  | .setCard a => .setCard (renameE σ a)
  | .bigUnion a => .bigUnion (renameE σ a)
  | .powerset a => .powerset (renameE σ a)
  | .setMaps a b => .setMaps (renameE σ a) (renameE σ b)
  | .mapIdx a b => .mapIdx (renameE σ a) (renameE σ b)
  | .mapUpdate a b d => .mapUpdate (renameE σ a) (renameE σ b) (renameE σ d)
  | .mapDom a => .mapDom (renameE σ a)
  | .seqSingle a => .seqSingle (renameE σ a)
  | .head a => .head (renameE σ a)
  | .tail a => .tail (renameE σ a)
  | .seqAppend a b => .seqAppend (renameE σ a) (renameE σ b)
  | .seqLen a => .seqLen (renameE σ a)
  | .seqIdx a b => .seqIdx (renameE σ a) (renameE σ b)
  | .seqSlice a b d => .seqSlice (renameE σ a) (renameE σ b) (renameE σ d)
  | .forallIn x d b =>
    let y := binder σ x (free b)
    .forallIn y (renameE σ d) (renameE (bind σ x y) b)
  | .existsIn x d b =>
    let y := binder σ x (free b)
    .existsIn y (renameE σ d) (renameE (bind σ x y) b)
  | .comp x d p b =>
    let y := binder σ x (free p ++ free b)
    .comp y (renameE σ d) (renameE (bind σ x y) p) (renameE (bind σ x y) b)
  | .mapOf x d b =>
    let y := binder σ x (free b)
    .mapOf y (renameE σ d) (renameE (bind σ x y) b)
  | .choose x d b =>
    let y := binder σ x (free b)
    .choose y (renameE σ d) (renameE (bind σ x y) b)
  | .call f a => .call f (renameE σ a)
  | .letRec f x b e =>
    let y := binder σ x (free b)
    .letRec f y (renameE (bind σ x y) b) (renameE σ e)
  | .boolLit b => .boolLit b
  | .intLit n => .intLit n
  | .atomLit a => .atomLit a
  | .bvLit s w v => .bvLit s w v
  | .setEmpty => .setEmpty
  | .seqEmpty => .seqEmpty
  | .mapEmpty => .mapEmpty

theorem eval_renameE (c : Cfg) (e : Expr) (σ : Var → Var) (δ : FnEnv) (ρ : ValEnv) :
    evalM c δ ρ (renameE σ e) = evalM c δ (ρ ∘ σ) e := by
  have under (b : Expr) (x : Var) (fv : List Var) (sub : ∀ u ∈ free b, u ∈ fv)
      (ih : ∀ σ δ ρ, evalM c δ ρ (renameE σ b) = evalM c δ (ρ ∘ σ) b)
      (σ : Var → Var) (δ : FnEnv) (ρ : ValEnv) (v : Val) :
      evalM c δ (ρ.extend (binder σ x fv) v) (renameE (bind σ x (binder σ x fv)) b) =
        evalM c δ (ValEnv.extend (ρ ∘ σ) x v) b := by
    rw [ih]
    exact eval_congr b fun u hu => (agreeUnder σ x fv ρ v u (sub u hu)).symm
  induction e generalizing σ δ ρ with
  | letIn x a b iha ihb | forallIn x a b iha ihb | existsIn x a b iha ihb
  | mapOf x a b iha ihb | choose x a b iha ihb =>
    simp only [renameE, evalM, iha, under b x (free b) (fun _ h => h) ihb σ δ ρ]
  | matchSum s x l y r ihs ihl ihr =>
    simp only [renameE, evalM, ihs, under l x (free l) (fun _ h => h) ihl σ δ ρ,
      under r y (free r) (fun _ h => h) ihr σ δ ρ]
  | comp x d p b ihd ihp ihb =>
    simp only [renameE, evalM, ihd,
      under p x (free p ++ free b) (fun _ h => List.mem_append_left _ h) ihp σ δ ρ,
      under b x (free p ++ free b) (fun _ h => List.mem_append_right _ h) ihb σ δ ρ]
  | letRec f x b e ihb ihe =>
    have hb := under b x (free b) (fun _ h => h) ihb σ
    simp only [renameE, evalM, hb, ihe]
  | _ => simp only [renameE, evalM, Function.comp_apply, *]

def renameA (σ : Var → Var) : Action → Action
  | .ret e => .ret (renameE σ e)
  | .req p a => .req (renameE σ p) (renameA σ a)
  | .any bs => .any (bs.map (renameA σ))
  | .letAct x e a =>
    let y := binder σ x (freeA a)
    .letAct y (renameE σ e) (renameA (bind σ x y) a)
  | .oneOf x d a =>
    let y := binder σ x (freeA a)
    .oneOf y (renameE σ d) (renameA (bind σ x y) a)

theorem eval_renameA (c : Cfg) (a : Action) (σ : Var → Var) (ρ : ValEnv) :
    evalActionM c ρ (renameA σ a) = evalActionM c (ρ ∘ σ) a := by
  induction a using Pipeline.Action.ind generalizing σ ρ with
  | ret e => simp only [renameA, evalActionM, eval_renameE]
  | req p a ih => simp only [renameA, evalActionM, eval_renameE, ih]
  | any bs ih =>
    simp only [renameA]
    induction bs with
    | nil => rfl
    | cons b bs rest =>
      simp only [List.map_cons, evalActionM_any_cons, ih b List.mem_cons_self,
        rest (fun a ha => ih a (List.mem_cons_of_mem _ ha))]
  | letAct x e a ih | oneOf x e a ih =>
    let y := binder σ x (freeA a)
    have hb : ∀ v, evalActionM c (ρ.extend y v) (renameA (bind σ x y) a) =
        evalActionM c (ValEnv.extend (ρ ∘ σ) x v) a := by
      intro v
      rw [ih]
      exact evalAction_congr a fun u hu => (agreeUnder σ x (freeA a) ρ v u hu).symm
    unfold y at hb
    simp only [renameA, evalActionM, eval_renameE]
    simp only [hb]

/-- Substitute z for free occurrences of x, renaming intervening binders as needed. -/
def substA (x z : Var) (a : Action) : Action := renameA (bind id x z) a

/-- #249. Equality of the ordered candidate list (including repetitions) and error bit.
Even a dead binding must evaluate its source. -/
theorem evalActionM_alias (c : Cfg) (ρ : ValEnv) (x z : Var) (a : Action) {v : Val}
    (hz : ρ z = some v) :
    evalActionM c ρ (.letAct x (.var z) a) = evalActionM c ρ (substA x z a) := by
  rw [SymEval.evalActionM_letAct, substA, eval_renameA]
  have h : ρ ∘ bind id x z = ρ.extend x v := by
    funext u
    by_cases hu : u = x <;> simp [bind, ValEnv.extend, hu, hz]
  simp only [evalM, hz, SymEval.bindA, h]

/-- The body is reached only after the binding succeeds. -/
private theorem extend (D : List Var) (ρ : ValEnv) (h : ∀ z ∈ D, ρ z ≠ none) (x : Var) (v : Val) :
    ∀ z ∈ x :: D, ρ.extend x v z ≠ none := by
  intro z hz
  by_cases hx : z = x
  · simp [ValEnv.extend, hx]
  · simpa [ValEnv.extend, hx] using h z ((List.mem_cons.mp hz).resolve_left hx)

/-- A tuple pattern inside an inlined helper introduces a pure let instead of
an action binding. Only simplify the leading let chain, in its own scope. -/
def bindExpr (D : List Var) (x : Var) (e b : Expr) : Expr :=
  match e with
  | .var z => if z ∈ D then renameE (bind id x z) b else .letIn x e b
  | _ => .letIn x e b

def eliminateLets (D : List Var) : Expr → Expr
  | .letIn x e b => bindExpr D x e (eliminateLets (x :: D) b)
  | e => e

theorem eval_eliminateLets (c : Cfg) (δ : FnEnv) (e : Expr) (D : List Var) (ρ : ValEnv)
    (hD : ∀ z ∈ D, ρ z ≠ none) :
    evalM c δ ρ (eliminateLets D e) = evalM c δ ρ e := by
  induction e generalizing D ρ with
  | letIn x e b _ ih =>
    rw [eliminateLets]
    have keep : evalM c δ ρ (.letIn x e (eliminateLets (x :: D) b)) =
        evalM c δ ρ (.letIn x e b) := by
      simp only [evalM]
      split
      · exact ih _ _ (extend D ρ hD x _)
      · rfl
    rw [← keep]
    unfold bindExpr
    split
    · next z _ =>
      split
      · next hz =>
        obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 (hD z hz)
        have he : ρ ∘ bind id x z = ρ.extend x v := by
          funext u
          by_cases hu : u = x <;> simp [bind, ValEnv.extend, hu, hv]
        simp only [eval_renameE, he, evalM, hv]
      · rfl
    · rfl
  | _ => rfl

/-- A missing source is an error even when the body never reads x. -/
def bindRight (D : List Var) (x : Var) (e : Expr) (a : Action) : Action :=
  match e with
  | .var z => if z ∈ D then substA x z a else .letAct x e a
  | _ => .letAct x e a

mutual
/-- Work inside out, so the body is normalized in its original scope.
The extended scope is reached only after the binding succeeds. -/
def eliminate (D : List Var) : Action → Action
  | .ret e => .ret (eliminateLets D e)
  | .letAct x e a => bindRight D x (eliminateLets D e) (eliminate (x :: D) a)
  | .req p a => .req (eliminateLets D p) (eliminate D a)
  | .oneOf x d a => .oneOf x (eliminateLets D d) (eliminate (x :: D) a)
  | .any bs => .any (eliminateList D bs)

/-- Recurse structurally through choices so kernel reduction can also decide
negative comparisons, which must evaluate the normalizer. -/
def eliminateList (D : List Var) : List Action → List Action
  | [] => []
  | a :: as => eliminate D a :: eliminateList D as
end

private theorem eliminateList_eq_map (D : List Var) (bs : List Action) :
    eliminateList D bs = bs.map (eliminate D) := by
  induction bs with
  | nil => rfl
  | cons a as ih => simp only [eliminateList, List.map_cons, ih]

theorem eval_eliminate (c : Cfg) (a : Action) (D : List Var) (ρ : ValEnv)
    (hD : ∀ z ∈ D, ρ z ≠ none) :
    evalActionM c ρ (eliminate D a) = evalActionM c ρ a := by
  induction a using Pipeline.Action.ind generalizing D ρ with
  | ret e => simp only [eliminate, evalActionM, eval_eliminateLets c _ e D ρ hD]
  | req p a ih => simp only [eliminate, evalActionM, eval_eliminateLets c _ p D ρ hD, ih D ρ hD]
  | any bs ih =>
    simp only [eliminate, eliminateList_eq_map]
    induction bs with
    | nil => rfl
    | cons b bs rest =>
      simp only [List.map_cons, evalActionM_any_cons, ih b List.mem_cons_self D ρ hD,
        rest (fun a ha => ih a (List.mem_cons_of_mem _ ha))]
  | oneOf x d a ih =>
    simp only [eliminate, evalActionM, eval_eliminateLets c _ d D ρ hD]
    split <;> try rfl
    exact oneOf_congr (fun v => ih _ _ (extend D ρ hD x v)) _
  | letAct x e a ih =>
    rw [eliminate]
    have keep : evalActionM c ρ (.letAct x (eliminateLets D e) (eliminate (x :: D) a)) =
        evalActionM c ρ (.letAct x e a) := by
      simp only [evalActionM, eval_eliminateLets c _ e D ρ hD]
      split
      · exact ih _ _ (extend D ρ hD x _)
      · rfl
    rw [← keep]
    generalize eliminateLets D e = rhs
    unfold bindRight
    split
    · next z =>
      split
      · next hz =>
        obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 (hD z hz)
        exact (evalActionM_alias _ _ _ _ _ hv).symm
      · rfl
    · rfl

/-- Extension of aeqA at the root of a comparison.
Keep an existing match, including when the left side needs the paired binder. -/
def aeqRight (c : Cfg) (D : List Var) (a b : Action) : Bool :=
  aeqA c D [] a b || aeqA c D [] a (eliminate D b)

theorem aeqRight_sound {c : Cfg} {D : List Var} {a b : Action} {ρ : ValEnv}
    (h : aeqRight c D a b = true) (hD : ∀ z ∈ D, ρ z ≠ none) :
    evalActionM c ρ a = evalActionM c ρ b := by
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact aeqA_sound _ _ h (agree_nil _ hD)
  · exact (aeqA_sound _ _ h (agree_nil _ hD)).trans (eval_eliminate c b D ρ hD)

-- Spock 0.18 projects directly from a tuple local. The translator first binds a
-- temporary, in an action (mc_reachability) or a pure helper (stale_shrink).
#guard aeqRight {} ["self"] (.oneOf "s" (.var "self") (.ret (.fst (.var "s"))))
  (.oneOf "s" (.var "self") (.letAct "t" (.var "s") (.ret (.fst (.var "t")))))
#guard aeqRight {} ["self"]
  (.ret (.letIn "view" (.pair (.var "self") (.intLit 0)) (.fst (.var "view"))))
  (.ret (.letIn "view" (.pair (.var "self") (.intLit 0))
    (.letIn "t" (.var "view") (.fst (.var "t")))))

-- Neither a dead read of an undefined variable nor capture is harmless.
#guard !aeqRight {} [] (.ret (.boolLit true))
  (.letAct "t" (.var "missing") (.ret (.boolLit true)))
#guard !aeqRight {} [] (.ret (.boolLit true))
  (.ret (.letIn "t" (.var "missing") (.boolLit true)))
#guard !aeqRight {} ["self"] (.ret (.letIn "x" (.intLit 7) (.var "x")))
  (.ret (.letIn "t" (.var "self") (.letIn "self" (.intLit 7) (.var "t"))))

end Pipeline.Lowering.Alias
