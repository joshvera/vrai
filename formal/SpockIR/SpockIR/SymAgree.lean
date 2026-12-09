import SpockIR.SymEval
import SpockIR.Mono

/-!
# The evaluator under a symmetry agrees with the plain one

`evalS` refuses more than `evalF` and otherwise answers the same: `Ag r r'` says that `r`
refuses (an error that is not `undefined`) or `r = r'`. `agAt` proves it for expressions,
domains, quantifiers, combinations and action outcomes at every budget, by the congruence
tactic `ag_step` and one lemma per loop (`ag_quantLoop`, `ag_chooseLoop`, `ag_combosLoop`,
`ag_mapLoop`): a loop that `evalS` runs to its end without an error is the loop that `evalF`
stops early.

* `evalS_ok`, `evalsS_ok`, `domainS_ok`, `quantS_ok`: a value under a symmetry is the plain
  evaluator's value.
* `evalS_undefined`: so is an `undefined` error, which `Defined` reads.
* `runActionS_ok`, `successorsS_ok`, `initStatesS_ok`, `predicateS_ok`: the successors, in the
  plain evaluator's order, the initial states and the predicates.
-/

namespace SpockIR

open Composed

/-- A refusal: an error other than `undefined`. `Defined` passes it on. -/
def Err.refusal : Err → Prop
  | .undefined _ => False
  | _ => True

/-- A result that is a refusal. -/
def Refused {α : Type} (r : M α) : Prop := ∃ e, e.refusal ∧ r = .error e

/-- `r'` is `r`, unless `r` refuses. -/
def Ag {α : Type} (r r' : M α) : Prop := Refused r ∨ r = r'

theorem Ag.refl {α : Type} (r : M α) : Ag r r := Or.inr rfl

theorem Ag.refuse {α : Type} {e : Err} (r' : M α) (h : e.refusal) : Ag (.error e) r' :=
  Or.inl ⟨e, h, rfl⟩

theorem Ag.unsup {α : Type} (m : String) (r' : M α) : Ag (unsup m) r' :=
  Or.inl ⟨.unsupported m, trivial, rfl⟩

theorem Ag.ofSymErr {α : Type} (r' : M α) : Ag (throw symErr) r' :=
  Or.inl ⟨symErr, trivial, rfl⟩

theorem Ag.ok {α : Type} {r r' : M α} (h : Ag r r') {a : α} (e : r = .ok a) : r' = .ok a := by
  rcases h with ⟨_, _, h⟩ | rfl
  · rw [h] at e; cases e
  · exact e

theorem Ag.bind {α β : Type} {m m' : M α} {k k' : α → M β} (h : Ag m m')
    (hk : ∀ a, Ag (k a) (k' a)) : Ag (m >>= k) (m' >>= k') := by
  rcases h with ⟨e, he, rfl⟩ | rfl
  · exact Or.inl ⟨e, he, rfl⟩
  · cases m with
    | error e => exact Or.inr rfl
    | ok a => exact hk a

theorem Ag.check {r r' : M Val} (h : Ag r r') : Ag (r >>= okVal) r' := by
  rcases h with ⟨e, he, rfl⟩ | rfl
  · exact Or.inl ⟨e, he, rfl⟩
  · cases r with
    | error e => exact Or.inr rfl
    | ok a =>
      show Ag (okVal a) _
      unfold okVal
      split
      · exact Ag.refl _
      · exact Ag.unsup _ _

theorem Ag.guard {α : Type} {b : Bool} {m : String} {k : Unit → M α} {r' : M α}
    (h : Ag (k ()) r') : Ag (need b m >>= k) r' := by
  unfold SpockIR.need
  split
  · exact h
  · exact Ag.unsup _ _

theorem Ag.forIn {α β : Type} {f g : α → β → M (ForInStep β)}
    (h : ∀ a b, Ag (f a b) (g a b)) (l : List α) (b : β) : Ag (forIn l b f) (forIn l b g) := by
  induction l generalizing b with
  | nil => exact Or.inr rfl
  | cons a l ih =>
    rw [List.forIn_cons, List.forIn_cons]
    refine Ag.bind (h a b) fun r => ?_
    cases r with
    | done b => exact Or.inr rfl
    | yield b => exact ih b

theorem Ag.mapM {α β : Type} {f g : α → M β} (h : ∀ a, Ag (f a) (g a)) (l : List α) :
    Ag (l.mapM f) (l.mapM g) := by
  induction l with
  | nil => exact Or.inr rfl
  | cons a l ih =>
    rw [List.mapM_cons, List.mapM_cons]
    exact Ag.bind (h a) fun _ => Ag.bind ih fun _ => Ag.refl _

/-- A function that passes refusals on keeps agreement (`Defined`). -/
theorem Ag.app {α β : Type} {m m' : M α} (f : M α → M β)
    (hf : ∀ e, Err.refusal e → f (.error e) = .error e) (h : Ag m m') : Ag (f m) (f m') := by
  rcases h with ⟨e, he, rfl⟩ | rfl
  · exact Or.inl ⟨e, he, hf e he⟩
  · exact Ag.refl _

theorem Ag.unsup_bind {α β : Type} (m : String) (k : α → M β) (r' : M β) :
    Ag (SpockIR.unsup m >>= k) r' := Or.inl ⟨.unsupported m, trivial, rfl⟩

/-! ### The operators -/

/-- An operator that refuses more: unfold it, and compare branch by branch. -/
macro "ag_leaf" : tactic => `(tactic| repeat' (first
  | (with_reducible exact Ag.refl _)
  | (exact Ag.unsup _ _)
  | (exact Ag.check (Ag.refl _))
  | split
  | (exact Ag.refl _)))

theorem ag_indexS (bv kv : Val) : Ag (indexS bv kv) (indexVals bv kv) := by
  unfold indexS; ag_leaf

theorem ag_binaryS (op : BinOp) (x y : Val) : Ag (binaryS op x y) (binaryVals op x y) := by
  unfold binaryS; ag_leaf

theorem ag_builtinS (P : TypeId → Bool) (b : Builtin) (vs : List Val) :
    Ag (builtinS P b vs) (builtinVals b vs) := by
  unfold builtinS; split
  · ag_leaf
  · cases builtinVals b vs with
    | error e => exact Ag.refl _
    | ok r =>
      show Ag (if _ then _ else _) _
      ag_leaf

theorem ag_setLitS (vs : List Val) : Ag (setLitS vs) (pure (Val.mkSet vs)) := by
  unfold setLitS; ag_leaf

theorem ag_updateS (pv : List PathV) (cur new : Val) :
    Ag (updateS pv cur new) (updatePath pv cur new) := by
  unfold updateS; ag_leaf

theorem ag_fixedVals (P : TypeId → Bool) (m : M (List Val)) : Ag (fixedVals P m) m := by
  unfold fixedVals
  cases m with
  | error e => exact Ag.refl _
  | ok xs =>
    show Ag (if _ then _ else _) _
    ag_leaf

theorem ag_typeValsW (c : Ctx) (n : Nat) (t : TyId) : Ag (typeValsW c n t) (typeVals c n t) := by
  unfold typeValsW
  conv => rhs; rw [← bind_pure (typeVals c n t)]
  refine Ag.bind (Ag.refl _) fun xs => ?_
  repeat' (first | (exact ag_fixedVals _ _) | (with_reducible exact Ag.refl _) | split)

theorem ag_typeValsS (c : Ctx) (n : Nat) (t : TyId) : Ag (typeValsS c n t) (typeVals c n t) := by
  unfold typeValsS
  repeat' (first | (exact ag_typeValsW _ _ _) | (with_reducible exact Ag.refl _) | split)

/-- One congruence step on a goal `Ag x y`. -/
macro "ag_step" : tactic => `(tactic| first
  | (with_reducible exact Ag.refl _)
  | (exact Ag.unsup _ _)
  | (exact Ag.unsup_bind _ _ _)
  | (exact ag_indexS _ _)
  | (exact ag_binaryS _ _ _)
  | (exact ag_builtinS _ _ _)
  | (exact ag_setLitS _)
  | (exact ag_updateS _ _ _)
  | (apply Ag.check)
  | (apply Ag.guard)
  | (apply Ag.bind)
  | (apply Ag.forIn)
  | (apply Ag.mapM)
  | (intro _)
  | (apply_assumption; done)
  | (exact Ag.refl _)
  | split)

/-! ### Loops -/

theorem Ag.bind_map {α β γ : Type} {m : M α} {m' : M β} {p : α → β} {k : α → M γ}
    {k' : β → M γ} (h : Ag (m >>= fun a => pure (p a)) m') (hk : ∀ a, Ag (k a) (k' (p a))) :
    Ag (m >>= k) (m' >>= k') := by
  cases m with
  | error e =>
    rcases h with ⟨e', he, h⟩ | rfl
    · cases h; exact Or.inl ⟨e, he, rfl⟩
    · exact Or.inr rfl
  | ok a =>
    rcases h with ⟨e', he, h⟩ | rfl
    · cases h
    · exact hk a

theorem allS_spec {α β : Type} (f : α → M β) : ∀ xs : List α,
    (∃ ys, allS f xs = .ok ys ∧ All₂ (fun x y => f x = .ok y) xs ys) ∨
      allS f xs = throw symErr
  | [] => Or.inl ⟨[], rfl, .nil⟩
  | x :: xs => by
    unfold allS
    cases hf : f x with
    | error e => exact Or.inr rfl
    | ok y =>
      rcases allS_spec f xs with ⟨ys, h, h2⟩ | h
      · rw [h]; exact Or.inl ⟨y :: ys, rfl, .cons hf h2⟩
      · rw [h]; exact Or.inr rfl

theorem Ag.allS_bind {α β γ : Type} {f g : α → M β} {xs : List α} (h : ∀ x, Ag (f x) (g x))
    {k : List β → M γ} {r' : M γ}
    (hk : ∀ ys, All₂ (fun x y => g x = .ok y) xs ys → Ag (k ys) r') :
    Ag (allS f xs >>= k) r' := by
  rcases allS_spec f xs with ⟨ys, e, h2⟩ | e
  · rw [e]
    exact hk ys (h2.imp fun {x y} hxy => (h x).ok hxy)
  · rw [e]; exact Or.inl ⟨symErr, trivial, rfl⟩

theorem forIn_quant {α : Type} (g : α → M Bool) (ex : Bool) : ∀ {xs : List α} {rs : List Bool},
    All₂ (fun x r => g x = .ok r) xs rs →
    forIn xs ((none : Option Bool), ()) (fun x _ => do
        let r ← g x
        if (r == ex) = true then pure (ForInStep.done (some ex, ()))
        else pure (ForInStep.yield (none, ())))
      = (.ok (if rs.any (· == ex) then some ex else none, ()) : M (Option Bool × Unit))
  | [], [], _ => rfl
  | x :: xs, r :: rs, h => by
    cases h with
    | cons h1 h2 =>
      rw [List.forIn_cons, h1]
      by_cases hr : (r == ex) = true
      · simp [hr, bind, Except.bind, pure, Except.pure]
      · simp only [hr, bind, Except.bind, pure, Except.pure, List.any_cons, Bool.false_eq_true,
          ↓reduceIte, Bool.false_or]
        exact forIn_quant g ex h2

theorem quant_result (ex : Bool) (rs : List Bool) :
    (match (if rs.any (· == ex) then some ex else none) with
      | some r => r
      | none => !ex) = (if ex then rs.any id else rs.all id) := by
  cases ex
  · induction rs with
    | nil => rfl
    | cons r rs ih => cases r <;> simp_all
  · induction rs with
    | nil => rfl
    | cons r rs ih => cases r <;> simp_all

theorem ag_quantLoop {α : Type} {g g' : α → M Bool} (h : ∀ x, Ag (g x) (g' x)) (ex : Bool)
    (xs : List α) :
    Ag (allS g xs >>= fun rs => pure (if ex then rs.any id else rs.all id))
      (do
        let s ← forIn xs ((none : Option Bool), ()) (fun x _ => do
          let r ← g' x
          if (r == ex) = true then pure (ForInStep.done (some ex, ()))
          else pure (ForInStep.yield (none, ())))
        match s.fst with
          | some r => pure r
          | none => pure !ex) := by
  refine Ag.allS_bind h fun rs hrs => ?_
  rw [forIn_quant g' ex hrs, ← quant_result ex rs]
  refine Or.inr ?_
  show _ = (match (if rs.any (· == ex) then some ex else none) with
    | some r => pure r
    | none => pure !ex)
  split <;> rfl

theorem forIn_append {α β : Type} (g : α → M (List β)) : ∀ {xs : List α} {parts : List (List β)}
    (init : List β), All₂ (fun x r => g x = .ok r) xs parts →
    forIn xs init (fun x s => do
        let r ← g x
        pure (ForInStep.yield (s ++ r))) = (.ok (init ++ parts.flatten) : M (List β))
  | [], [], init, _ => by simp [pure, Except.pure]
  | x :: xs, r :: rs, init, h => by
    cases h with
    | cons h1 h2 =>
      rw [List.forIn_cons, h1]
      exact (forIn_append g (init ++ r) h2).trans (by simp)

theorem ag_combosLoop {α β : Type} {g g' : α → M (List β)} (h : ∀ x, Ag (g x) (g' x))
    (xs : List α) :
    Ag (allS g xs >>= fun parts => pure parts.flatten)
      (forIn xs [] (fun x s => do
          let r ← g' x
          pure (ForInStep.yield (s ++ r))) >>= fun s => pure s) := by
  refine Ag.allS_bind h fun parts hp => ?_
  rw [forIn_append g' [] hp]
  exact Or.inr rfl

theorem forIn_put (g : Val → M Val) : ∀ {xs : List Val} {es : List (Val × Val)}
    (init : List (Val × Val)),
    All₂ (fun x e => (g x >>= fun v => pure (x, v)) = .ok e) xs es →
    forIn xs init (fun x s => do
        let v ← g x
        pure (ForInStep.yield (Val.put x v s)))
      = (.ok (es.foldl (fun acc e => Val.put e.1 e.2 acc) init) : M (List (Val × Val)))
  | [], [], init, _ => rfl
  | x :: xs, e :: es, init, h => by
    cases h with
    | cons h1 h2 =>
      rw [List.forIn_cons]
      cases hg : g x with
      | error err => rw [hg] at h1; cases h1
      | ok v =>
        rw [hg] at h1
        cases h1
        simp only [bind, Except.bind, pure, Except.pure, List.foldl_cons]
        exact forIn_put g _ h2

theorem ag_mapLoop {g g' : Val → M Val} (h : ∀ x, Ag (g x) (g' x)) (xs : List Val) :
    Ag (allS (fun x => do let v ← g x; pure (x, v)) xs >>= fun es => pure (Val.map (mkMap es)))
      (do
        let s ← forIn xs [] (fun x s => do
          let v ← g' x
          pure (ForInStep.yield (Val.put x v s)))
        pure (Val.map s)) := by
  refine Ag.allS_bind (g := fun x => do let v ← g' x; pure (x, v))
    (fun x => Ag.bind (h x) fun _ => Ag.refl _) fun es hes => ?_
  rw [forIn_put g' [] hes]
  exact Or.inr rfl

theorem findM_spec (g : Val → M Bool) : ∀ {xs : List Val} {ms : List (Val × Bool)},
    All₂ (fun x m => (g x >>= fun b => pure (x, b)) = .ok m) xs ms →
    xs.findM? g = .ok (((ms.filter (·.2)).map (·.1)).head?)
  | [], [], _ => rfl
  | x :: xs, m :: ms, h => by
    cases h with
    | cons h1 h2 =>
      simp only [List.findM?]
      cases hg : g x with
      | error err => rw [hg] at h1; cases h1
      | ok b =>
        rw [hg] at h1
        cases h1
        cases b
        · simp only [bind, Except.bind, List.filter_cons, Bool.false_eq_true, ↓reduceIte]
          exact findM_spec g h2
        · simp [bind, Except.bind, pure, Except.pure]

theorem ag_chooseLoop {e e' : Val → M Val} (h : ∀ x, Ag (e x) (e' x)) (ord : Bool)
    (xs : List Val) :
    Ag (allS (fun x => do let v ← e x; let b ← v.asBool; pure (x, b)) xs >>= fun ms =>
        chooseS ord ((ms.filter (·.2)).map (·.1)))
      (do
        let found ← xs.findM? (fun x => do let v ← e' x; v.asBool)
        match found with
          | some v => pure v
          | none => undef "`choose` found no element") := by
  refine Ag.allS_bind (g := fun x => do let v ← e' x; let b ← v.asBool; pure (x, b))
    (fun x => Ag.bind (h x) fun _ => Ag.refl _) fun ms hms => ?_
  have hms' : All₂ (fun x m =>
      ((do let v ← e' x; v.asBool) >>= fun b => pure (x, b)) = .ok m) xs ms :=
    hms.imp fun {x m} hxm => by
      rw [← hxm]
      cases e' x <;> rfl
  rw [findM_spec _ hms']
  unfold chooseS
  split
  · rename_i he; rw [he]; exact Ag.refl _
  · rename_i he; rw [he]; exact Ag.refl _
  · rename_i x rest _ he
    rw [he]
    split
    · exact Ag.refl _
    · exact Ag.unsup _ _

theorem ag_setOfS (vals : List Val) :
    Ag (setOfS vals)
      (if (Val.normSet vals).length > maxElements then throw (Err.limit "a set past its size")
        else pure (Val.set (Val.normSet vals))) := by
  unfold setOfS; ag_leaf

/-! The sum. -/

theorem sum_min_le : ∀ ns : List Int, (ns.map (min · 0)).sum ≤ 0
  | [] => by simp
  | n :: ns => by have := sum_min_le ns; simp only [List.map_cons, List.sum_cons]; omega

theorem sum_max_ge : ∀ ns : List Int, 0 ≤ (ns.map (max · 0)).sum
  | [] => by simp
  | n :: ns => by have := sum_max_ge ns; simp only [List.map_cons, List.sum_cons]; omega

theorem forIn_sum : ∀ (vals : List Val) (s : Int), vals.all Val.isInt = true →
    i64min ≤ s + ((vals.map Val.toInt).map (min · 0)).sum →
    s + ((vals.map Val.toInt).map (max · 0)).sum ≤ i64max →
    forIn vals s (fun x s => do
        let n ← x.asInt
        let _ ← chk (s + n)
        pure (ForInStep.yield (s + n))) = (.ok (s + (vals.map Val.toInt).sum) : M Int)
  | [], s, _, _, _ => by simp [pure, Except.pure]
  | v :: vals, s, hall, hlo, hhi => by
    simp only [List.all_cons, Bool.and_eq_true] at hall
    cases v <;> simp only [Val.isInt, Bool.false_eq_true, false_and] at hall
    rename_i n
    simp only [List.map_cons, List.sum_cons, Val.toInt] at hlo hhi ⊢
    have h1 := sum_min_le (vals.map Val.toInt)
    have h2 := sum_max_ge (vals.map Val.toInt)
    have hchk : chk (s + n) = pure (.int (s + n)) := by
      unfold chk
      rw [ite_eq_right_iff.2]
      simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
    rw [List.forIn_cons]
    simp only [pure_bind, hchk, show (Val.int n).asInt = pure n from rfl]
    rw [forIn_sum vals (s + n) hall.2 (by omega) (by omega)]
    congr 1; omega

theorem ag_sumS (vals : List Val) :
    Ag (sumS vals)
      (do
        let s ← forIn vals (0 : Int) (fun x s => do
          let n ← x.asInt
          let _ ← chk (s + n)
          pure (ForInStep.yield (s + n)))
        pure (Val.int s)) := by
  unfold sumS
  split
  · rename_i hall
    dsimp only
    split
    · exact Ag.unsup _ _
    · rename_i hb
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Int.not_lt] at hb
      rw [forIn_sum vals 0 hall (by omega) (by omega)]
      simp only [Int.zero_add]
      exact Or.inr rfl
  · exact Ag.unsup _ _

/-! ### Outcomes -/

/-- `ys` is `xs`, unless an outcome of `xs` failed. -/
def OAg (xs ys : Outs) : Prop := xs = ys ∨ okOuts xs = none

theorem okOuts_none_of_mem : ∀ {xs : Outs} {o : Option (Out Val Err Unit)}, o ∈ xs →
    (∀ s, o ≠ some (.ok () s)) → okOuts xs = none
  | [], _, h, _ => by simp at h
  | x :: xs, o, h, ho => by
    rcases List.mem_cons.1 h with e | h
    · subst e
      match o, ho with
      | none, _ => rfl
      | some (.err _ _), _ => rfl
      | some (.ok () s), ho => exact absurd rfl (ho s)
    · have ih := okOuts_none_of_mem h ho
      match x with
      | none => rfl
      | some (.err _ _) => rfl
      | some (.ok () s) => simp only [okOuts, ih, Option.map_none]

theorem okOuts_none_iff {xs : Outs} :
    okOuts xs = none ↔ ∃ o ∈ xs, ∀ s, o ≠ some (.ok () s) := by
  refine ⟨?_, fun ⟨o, h, ho⟩ => okOuts_none_of_mem h ho⟩
  induction xs with
  | nil => intro h; cases h
  | cons x xs ih =>
    intro h
    match x, h with
    | none, _ => exact ⟨none, List.mem_cons_self .., fun s => by simp⟩
    | some (.err e s'), _ => exact ⟨_, List.mem_cons_self .., fun s => by simp⟩
    | some (.ok () s), h =>
      simp only [okOuts, Option.map_eq_none_iff] at h
      obtain ⟨o, ho, h2⟩ := ih h
      exact ⟨o, List.mem_cons_of_mem _ ho, h2⟩

theorem okOuts_some : ∀ {xs : Outs} {ss : List Val}, okOuts xs = some ss →
    collect xs = .ok ss ∧ firstOk xs = .ok (!ss.isEmpty)
  | [], ss, h => by cases h; exact ⟨rfl, rfl⟩
  | none :: _, _, h => by cases h
  | some (.err _ _) :: _, _, h => by cases h
  | some (.ok () s) :: rest, ss, h => by
    simp only [okOuts, Option.map_eq_some_iff] at h
    obtain ⟨ss', h, rfl⟩ := h
    refine ⟨?_, rfl⟩
    simp only [collect, (okOuts_some h).1]
    rfl

theorem OAg.flatMap {γ : Type} {f g : γ → Outs} {l : List γ} (h : ∀ o ∈ l, OAg (f o) (g o)) :
    OAg (l.flatMap f) (l.flatMap g) := by
  by_cases hn : ∃ o ∈ l, okOuts (f o) = none
  · obtain ⟨o, ho, hn⟩ := hn
    obtain ⟨x, hx, hx2⟩ := okOuts_none_iff.1 hn
    exact Or.inr (okOuts_none_iff.2 ⟨x, List.mem_flatMap.2 ⟨o, ho, hx⟩, hx2⟩)
  · have he : ∀ o ∈ l, f o = g o := fun o ho =>
      (h o ho).resolve_right fun e => hn ⟨o, ho, e⟩
    clear h hn
    induction l with
    | nil => exact Or.inl rfl
    | cons a l ih =>
      rcases ih fun o ho => he o (List.mem_cons_of_mem _ ho) with e | e
      · exact Or.inl (by rw [List.flatMap_cons, List.flatMap_cons, e, he a (List.mem_cons_self ..)])
      · obtain ⟨x, hx, hx2⟩ := okOuts_none_iff.1 e
        exact Or.inr (okOuts_none_iff.2 ⟨x, by simp [hx], hx2⟩)

theorem OAg.collect {xs ys : Outs} (h : OAg xs ys) : Ag (collectS xs) (collect ys) := by
  unfold collectS
  cases e : okOuts xs with
  | none => exact Or.inl ⟨symErr, trivial, rfl⟩
  | some ss =>
    rcases h with rfl | h
    · exact Or.inr (okOuts_some e).1.symm
    · rw [h] at e; cases e

theorem ag_enabled {xs ys : Outs} (h : OAg xs ys) :
    Ag (collectS xs >>= fun ss => pure (Val.bool (!ss.isEmpty)))
      (firstOk ys >>= fun b => pure (Val.bool b)) := by
  unfold collectS
  cases e : okOuts xs with
  | none => exact Or.inl ⟨symErr, trivial, rfl⟩
  | some ss =>
    rcases h with rfl | h
    · rw [(okOuts_some e).2]; exact Or.inr rfl
    · rw [h] at e; cases e

/-! ### Programs -/

/-- Agreement of outcome lists, on programs, from every state. -/
def PAg (p q : Prog) : Prop := ∀ s, OAg (Act.eval 0 p s) (Act.eval 0 q s)

theorem PAg.refl (p : Prog) : PAg p p := fun _ => Or.inl rfl

theorem PAg.lift {α : Type} {m m' : M α} {k k' : α → Prog} (hm : Ag m m')
    (h : ∀ a, PAg (k a) (k' a)) : PAg (Prog.lift m k) (Prog.lift m' k') := by
  rcases hm with ⟨e, _, rfl⟩ | rfl
  · exact fun s => Or.inr rfl
  · cases m with
    | error e => exact PAg.refl _
    | ok a => exact h a

theorem PAg.oneOf {α : Type} {xs : List α} {k k' : α → Prog} (h : ∀ a, PAg (k a) (k' a)) :
    PAg (Prog.oneOf xs k) (Prog.oneOf xs k') := by
  intro s
  show OAg ((Act.eval 0 (Act.pick (.list xs)) s).flatMap (Act.evalK fun a s' => Act.eval 0 (k a) s'))
    ((Act.eval 0 (Act.pick (.list xs)) s).flatMap (Act.evalK fun a s' => Act.eval 0 (k' a) s'))
  refine OAg.flatMap fun o _ => ?_
  match o with
  | none => exact Or.inl rfl
  | some (.err _ _) => exact Or.inl rfl
  | some (.ok a s') => exact h a s'

theorem PAg.or {p p' q q' : Prog} (hp : PAg p p') (hq : PAg q q') :
    PAg (Prog.or p q) (Prog.or p' q') :=
  PAg.oneOf fun b => by cases b <;> assumption

/-- A meaning of expressions and calls that agrees with another. -/
structure SemAg (S S' : Sem) : Prop where
  eval : ∀ env e, Ag (S.eval env e) (S'.eval env e)
  evals : ∀ env es, Ag (S.evals env es) (S'.evals env es)
  domain : ∀ env d, Ag (S.domain env d) (S'.domain env d)
  call : ∀ a vals, Ag (S.call a vals) (S'.call a vals)

mutual
theorem stepD_ag {S S' : Sem} (h : SemAg S S') :
    ∀ (env : Env) (st : Step), PAg (stepD S env st) (stepD S' env st)
  | _, .yield _ => PAg.lift (h.eval _ _) fun _ => PAg.refl _
  | _, .stop => PAg.refl _
  | _, .let_ _ _ k => PAg.lift (h.eval _ _) fun _ => stepD_ag h _ k
  | _, .oneOf _ _ k => PAg.lift (h.domain _ _) fun _ => PAg.oneOf fun _ => stepD_ag h _ k
  | env, .any bs => anyD_ag h env bs
  | env, .ite _ t f => PAg.lift (Ag.bind (h.eval _ _) fun _ => Ag.refl _) fun b => by
      cases b
      · exact stepD_ag h env f
      · exact stepD_ag h env t
  | env, .match_ _ arms => PAg.lift (h.eval _ _) fun v => armsD_ag h env v arms
  | _, .bind _ _ _ k => PAg.lift (h.evals _ _) fun _ => PAg.lift (h.call _ _) fun _ =>
      PAg.oneOf fun _ => stepD_ag h _ k
  | _, .random _ _ _ => PAg.lift (h.domain _ _) fun _ =>
      PAg.lift (Ag.mapM (fun _ => h.eval _ _) _) fun _ => PAg.refl _

theorem anyD_ag {S S' : Sem} (h : SemAg S S') (env : Env) :
    ∀ bs : List Step, PAg (anyD S env bs) (anyD S' env bs)
  | [] => PAg.refl _
  | b :: bs => PAg.or (stepD_ag h env b) (anyD_ag h env bs)

theorem armsD_ag {S S' : Sem} (h : SemAg S S') (env : Env) (v : Val) :
    ∀ arms : List (Pattern × Step), PAg (armsD S env v arms) (armsD S' env v arms)
  | [] => PAg.refl _
  | (p, k) :: arms => by
    show PAg (match matchPat p v env with
      | some env' => stepD S env' k
      | none => armsD S env v arms)
      (match matchPat p v env with
      | some env' => stepD S' env' k
      | none => armsD S' env v arms)
    split
    · exact stepD_ag h _ k
    · exact armsD_ag h env v arms
end

theorem actionD_ag {S S' : Sem} (h : SemAg S S') (c : Ctx) (a : ActionId) (args : List Val) :
    PAg (actionD S c a args) (actionD S' c a args) := by
  unfold actionD
  split
  · exact PAg.refl _
  · split
    · exact PAg.refl _
    · exact stepD_ag h _ _

/-! ### One budget step -/

/-- Everything under a symmetry at budget `n` agrees with the plain evaluator at `n`. -/
structure AgAt (n : Nat) : Prop where
  eval : ∀ c fuel env e, Ag (evalS n c fuel env e) (evalF n c fuel env e)
  evals : ∀ c fuel env es, Ag (evalsS n c fuel env es) (evalsF n c fuel env es)
  domain : ∀ c fuel env d,
    Ag (domainS n c fuel env d >>= fun dom => pure dom.xs) (domainF n c fuel env d)
  quant : ∀ c fuel env ex bs body,
    Ag (quantS n c fuel env ex bs body) (quantF n c fuel env ex bs body)
  combos : ∀ c fuel env ord bs f f', (∀ env, Ag (f env) (f' env)) →
    Ag (combosS n c fuel env ord bs f) (combosF n c fuel env bs f')
  outs : ∀ c fuel a args, OAg (outsS n c fuel a args) (outsF n c fuel a args)

theorem semS_ag {n : Nat} (ih : AgAt n) (c : Ctx) (fuel : Nat) :
    SemAg (semS n c fuel) (semAt n c fuel) :=
  ⟨ih.eval c fuel, ih.evals c fuel, ih.domain c fuel, fun a vals => (ih.outs c fuel a vals).collect⟩

theorem agAt_zero : AgAt 0 := by
  refine ⟨fun _ _ _ _ => ?_, fun _ _ _ _ => ?_, fun _ _ _ _ => ?_, fun _ _ _ _ _ _ => ?_,
    fun _ _ _ _ _ _ _ _ => ?_, fun _ _ _ _ => ?_⟩
  · rw [evalS, evalF]; exact Ag.refl _
  · rw [evalsS, evalsF]; exact Ag.refl _
  · rw [domainS, domainF]; exact Ag.refl _
  · rw [quantS, quantF]; exact Ag.refl _
  · rw [combosS, combosF]; exact Ag.refl _
  · rw [outsS, outsF]; exact Or.inl rfl

theorem agAt_succ {n : Nat} (ih : AgAt n) : AgAt (n + 1) := by
  have ihE := ih.eval
  have ihEs := ih.evals
  have ihD := ih.domain
  have ihQ := ih.quant
  have ihC := ih.combos
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c fuel env e
    cases e with
    | mk kind info =>
      have e1 := evalS.eq_def (n + 1) c fuel env (.mk kind info)
      have e2 := evalF.eq_def (n + 1) c fuel env (.mk kind info)
      dsimp only at e1 e2
      rw [e1, e2]
      clear e1 e2
      split
      all_goals (try dsimp only)
      case h_14 =>
        rename_i op a b h1 h2 h3
        cases op <;> first
          | exact absurd rfl h1
          | exact absurd rfl h2
          | exact absurd rfl h3
          | (dsimp only; repeat' ag_step)
      case h_15 =>
        apply Ag.check
        exact Ag.app (fun r : M Val => match r with
            | .ok v => pure v
            | .error (.undefined _) => pure (.bool false)
            | .error e => throw e)
            (fun e he => by cases e <;> first | rfl | exact he.elim) (ihE _ _ _ _)
      case h_16 => exact Ag.unsup_bind _ _ _
      case h_18 =>
        rename_i b args h1 h2 h3
        cases b <;> first
          | exact absurd rfl h2
          | exact (h3 _ rfl).elim
          | (dsimp only; repeat' ag_step)
      case h_19 =>
        apply Ag.check
        rename_i f args
        cases c.prog.fns[f]? with
        | none => exact Ag.unsup _ _
        | some fn => dsimp only; repeat' ag_step
      case h_21 =>
        apply Ag.check
        rename_i s arms
        refine Ag.bind (ihE _ _ _ _) fun v => Ag.guard ?_
        cases findArm v env arms with
        | none => exact Ag.refl _
        | some p => exact ihE _ _ _ _
      case h_31 =>
        apply Ag.check
        refine Ag.bind_map (ihD _ _ _ _) fun dom => ?_
        exact ag_chooseLoop (fun x => ihE _ _ _ _) dom.ord dom.xs
      case h_32 =>
        apply Ag.check
        rename_i bs filter v
        refine Ag.bind (ihC _ _ _ _ _ _ _ fun env' => ?_) fun vals => ag_setOfS vals
        cases filter <;> (dsimp only; repeat' ag_step)
      case h_33 =>
        apply Ag.check
        rename_i bs filter v
        refine Ag.bind (ihC _ _ _ _ _ _ _ fun env' => ?_) fun vals => Ag.refl _
        cases filter <;> (dsimp only; repeat' ag_step)
      case h_34 =>
        apply Ag.check
        exact Ag.bind (ihC _ _ _ _ _ _ _ fun env' => Ag.bind (ihE _ _ _ _) fun _ => Ag.refl _)
          fun vals => ag_sumS vals
      case h_35 =>
        apply Ag.check
        refine Ag.bind_map (ihD _ _ _ _) fun dom => Ag.guard ?_
        exact ag_mapLoop (fun x => ihE _ _ _ _) dom.xs
      case h_36 =>
        apply Ag.check
        exact Ag.bind (ihEs _ _ _ _) fun vals => ag_enabled (ih.outs _ _ _ _)
      all_goals (repeat' ag_step)
  · intro c fuel env es
    rw [evalsS, evalsF]
    repeat' ag_step
  · intro c fuel env d
    cases d with
    | set e =>
      rw [domainS, domainF, bind_assoc]
      refine Ag.bind (ihE _ _ _ _) fun v => ?_
      cases v <;> exact Ag.refl _
    | type t =>
      rw [domainS, domainF]
      rcases ag_typeValsS c (n + 1) t with ⟨e, he, h⟩ | h
      · rw [h]; exact Or.inl ⟨e, he, rfl⟩
      · rw [h]; cases typeVals c (n + 1) t <;> exact Ag.refl _
    | seq e =>
      rw [domainS, domainF, bind_assoc]
      refine Ag.bind (ihE _ _ _ _) fun v => ?_
      cases v <;> exact Ag.refl _
  · intro c fuel env ex bs body
    cases bs with
    | nil => rw [quantS, quantF]; repeat' ag_step
    | cons b rest =>
      obtain ⟨l, d⟩ := b
      rw [quantS, quantF]
      refine Ag.bind_map (ihD _ _ _ _) fun dom => ?_
      rcases ag_quantLoop (g := fun x => quantS n c fuel (env.put l x) ex rest body)
        (g' := fun x => quantF n c fuel (env.put l x) ex rest body) (fun x => ihQ _ _ _ _ _ _)
        ex dom.xs with h | h
      · exact Or.inl h
      · refine Or.inr (h.trans (bind_congr fun s => ?_))
        obtain ⟨o, u⟩ := s
        cases o <;> rfl
  · intro c fuel env ord bs f f' hf
    cases bs with
    | nil => rw [combosS, combosF]; exact hf env
    | cons b rest =>
      obtain ⟨l, d⟩ := b
      rw [combosS, combosF]
      refine Ag.bind_map (ihD _ _ _ _) fun dom => Ag.guard ?_
      exact ag_combosLoop (g := fun x => combosS n c fuel (env.put l x) ord rest f)
        (g' := fun x => combosF n c fuel (env.put l x) rest f') (fun x => ihC _ _ _ _ _ _ _ hf) dom.xs
  · intro c fuel a args
    rw [outsS_succ, outsF_succ]
    split
    · exact actionD_ag (semS_ag ih c fuel) c a args default
    · exact Or.inr rfl

theorem agAt : ∀ n, AgAt n
  | 0 => agAt_zero
  | n + 1 => agAt_succ (agAt n)

/-! ### Agreement -/

section agree

variable {n : Nat} {c : Ctx} {fuel : Nat} {env : Env}

/-- **Agreement.** A value of the evaluator under a symmetry is the plain evaluator's value. -/
theorem evalS_ok {e : Expr} {v : Val} (h : evalS n c fuel env e = .ok v) :
    evalF n c fuel env e = .ok v := ((agAt n).eval c fuel env e).ok h

/-- An `undefined` under a symmetry is the plain evaluator's `undefined`: `Defined` reads the
same answer in both. -/
theorem evalS_undefined {e : Expr} {m : String} (h : evalS n c fuel env e = .error (.undefined m)) :
    evalF n c fuel env e = .error (.undefined m) := by
  rcases (agAt n).eval c fuel env e with ⟨e', he, h'⟩ | h'
  · rw [h] at h'; cases h'; exact he.elim
  · rw [← h', h]

theorem evalsS_ok {es : List Expr} {vs : List Val} (h : evalsS n c fuel env es = .ok vs) :
    evalsF n c fuel env es = .ok vs := ((agAt n).evals c fuel env es).ok h

theorem domainS_ok {d : Domain} {dom : Dom} (h : domainS n c fuel env d = .ok dom) :
    domainF n c fuel env d = .ok dom.xs :=
  ((agAt n).domain c fuel env d).ok (by rw [h]; rfl)

theorem quantS_ok {ex : Bool} {bs : List (LocalId × Domain)} {body : Expr} {b : Bool}
    (h : quantS n c fuel env ex bs body = .ok b) : quantF n c fuel env ex bs body = .ok b :=
  ((agAt n).quant c fuel env ex bs body).ok h

end agree

theorem runAction_eq_outsF (c : Ctx) (fuel : Nat) (a : ActionId) (args : List Val) :
    runAction c fuel a args = collect (outsF budget c fuel a args) := by
  have hb : budget = (budget - 1) + 1 := by decide
  rw [hb, outsF_succ]; rfl

/-- **Agreement, for actions.** The successors found under a symmetry are the plain
evaluator's, in its order. -/
theorem runActionS_ok {c : Ctx} {fuel : Nat} {a : ActionId} {args l : List Val}
    (h : runActionS c fuel a args = .ok l) : runAction c fuel a args = .ok l := by
  rw [runAction_eq_outsF]
  exact ((agAt budget).outs c fuel a args).collect.ok h

theorem initStatesS_ok {c : Ctx} {l : List Val} (h : c.initStatesS = .ok l) :
    c.initStates = .ok l := runActionS_ok h

theorem successorsS_ok {c : Ctx} {s : Val} {l : List Val} (h : c.successorsS s = .ok l) :
    c.successors s = .ok l := runActionS_ok h

theorem predicateS_ok {c : Ctx} {f : FnId} {s : Val} {b : Bool} (h : c.predicateS f s = .ok b) :
    c.predicate f s = .ok b := by
  unfold Ctx.predicateS at h
  unfold Ctx.predicate
  cases hf : c.prog.fns[f]? with
  | none => rw [hf] at h; cases h
  | some fn =>
    rw [hf] at h
    dsimp only at h ⊢
    cases he : evalS budget c maxDepth ((Env.new fn.locals.length).put 0 s) fn.body with
    | error e => rw [he] at h; cases h
    | ok v =>
      rw [he] at h
      have := evalS_ok he
      unfold eval
      rw [this]
      exact h

end SpockIR
