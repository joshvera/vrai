import Lia.Basic
import Lia.Trie
import Lia.Asg

/-!
# Certificate checker

A certificate lists branch-and-bound atoms (a trie keyed by variables `P.n ..`) and steps over
the problem's Tseitin clauses. A hint names a derived clause (`db id`), clause `j` of the gate
defining `v` (`gate v j`: `¬v ∨ argⱼ` for `j < arity`, `v ∨ ¬arg₀ ∨ …` for `j = arity`), or root
`i`'s unit clause.

* `rup id lits hints`: `lits` follows by unit propagation over `hints`, in order;
* `theory id lits mults`: the constraints of the literals' negations, with multipliers `mults`,
  sum to `0 ≤ K` with `K < 0` (Farkas).

`check_sound` proves that a certificate the checker accepts refutes the problem.
-/

namespace Lia

/-- Fuel for trie keys: keys below `2 ^ 64`. -/
def F : Nat := 64

def negLit (l : Nat) : Nat := if l % 2 = 1 then l - 1 else l + 1

def clauseVal (σ : Nat → Bool) (c : List Nat) : Bool := c.any (litVal σ)

inductive Hint where
  | db (id : Nat)
  | gate (v j : Nat)
  | root (i : Nat)

def gateClause (P : Problem) (v j : Nat) : Option (List Nat) :=
  if v < P.n then
    match P.defs.get v with
    | some (.and args) =>
      if j < args.length then
        match args[j]? with
        | some a => if a / 2 < P.n then some [2 * v + 1, a] else none
        | none => none
      else if j = args.length ∧ args.all (fun a => decide (a / 2 < P.n)) then
        some ((2 * v) :: args.map negLit)
      else none
    | _ => none
  else none

def fetch (P : Problem) (db : Trie (List Nat)) : Hint → Option (List Nat)
  | .db id => db.get id
  | .gate v j => gateClause P v j
  | .root i =>
    match P.roots.get i with
    | some r => if r / 2 < P.n then some [r] else none
    | none => none

def atomAt (P : Problem) (extra : Trie Atom) (v : Nat) : Option Atom :=
  if v < P.n then
    match P.defs.get v with
    | some (.atom a) => some a
    | _ => none
  else extra.get v

/-- The constraint `lin ≤ k` of the negation of clause literal `l` on atom `a`. -/
def constr (a : Atom) (l : Nat) : List (Nat × Int) × Int :=
  if l % 2 = 1 then (a.lin, a.k) else (a.lin.map (fun e => (e.1, -e.2)), -a.k - 1)

def scale (m : Int) (lin : List (Nat × Int)) : List (Nat × Int) :=
  lin.map (fun e => (e.1, m * e.2))

/-- Merges `(v, c)` into a linear form, adding coefficients of equal variables. Linear on
forms sorted by variable (as the solver writes them); correct on any form. -/
def addTerm (v : Nat) (c : Int) (rest : List (Nat × Int) → List (Nat × Int)) (xs : List (Nat × Int)) :
    List (Nat × Int) → List (Nat × Int)
  | [] => (v, c) :: xs
  | (w, e) :: ys =>
    if v < w then (v, c) :: rest ((w, e) :: ys)
    else if w < v then (w, e) :: addTerm v c rest xs ys
    else (v, c + e) :: rest ys

/-- The sum of two linear forms. -/
def addLin : List (Nat × Int) → List (Nat × Int) → List (Nat × Int)
  | [], ys => ys
  | (v, c) :: xs, ys => addTerm v c (addLin xs) xs ys

def farkasGo (atm : Nat → Option Atom) : List Nat → List Nat → Option (List (Nat × Int) × Int)
  | [], [] => some ([], 0)
  | l :: ls, m :: ms =>
    match atm (l / 2), farkasGo atm ls ms with
    | some a, some (L, K) => some (addLin (scale (m : Int) (constr a l).1) L, (m : Int) * (constr a l).2 + K)
    | _, _ => none
  | _, _ => none

def farkasOk (atm : Nat → Option Atom) (lits mults : List Nat) : Bool :=
  match farkasGo atm lits mults with
  | some (L, K) => L.all (fun e => e.2 == 0) && decide (K < 0)
  | none => false

/-- A literal's value under a partial assignment of variables. -/
def litStat (A : Asg) (l : Nat) : Option Bool :=
  match A.get (l / 2) with
  | some b => some (if l % 2 = 1 then !b else b)
  | none => none

inductive US where
  | none
  | one (l : Nat)
  | bad

def unitScan (A : Asg) : List Nat → US → US
  | [], s => s
  | l :: ls, s =>
    match litStat A l with
    | some true => .bad
    | some false => unitScan A ls s
    | none =>
      match s with
      | .none => unitScan A ls (.one l)
      | _ => .bad

def falsify (A : Asg) : List Nat → Asg
  | [] => A
  | l :: ls => falsify (A.set (l / 2) (l % 2 == 1)) ls

def rupGo (fe : Hint → Option (List Nat)) : List Hint → Asg → Bool
  | [], _ => false
  | h :: hs, A =>
    match fe h with
    | none => false
    | some c =>
      match unitScan A c .none with
      | .none => true
      | .one l => rupGo fe hs (A.set (l / 2) (l % 2 == 0))
      | .bad => false

def rupOk (fe : Hint → Option (List Nat)) (c : List Nat) (hints : List Hint) : Bool :=
  rupGo fe hints (falsify .empty c)

inductive Step where
  | rup (id : Nat) (lits : List Nat) (hints : List Hint)
  | theory (id : Nat) (lits mults : List Nat)

def run (P : Problem) (extra : Trie Atom) : List Step → Trie (List Nat) → Bool
  | [], _ => false
  | .rup id lits hints :: ss, db =>
    rupOk (fetch P db) lits hints &&
      (lits.isEmpty || run P extra ss (db.insert F id lits))
  | .theory id lits mults :: ss, db =>
    farkasOk (atomAt P extra) lits mults && run P extra ss (db.insert F id lits)

def check (P : Problem) (extra : Trie Atom) (steps : List Step) : Bool :=
  run P extra steps .nil

/-! ## Soundness -/

theorem litVal_negLit (σ : Nat → Bool) (l : Nat) : litVal σ (negLit l) = !litVal σ l := by
  unfold litVal negLit
  by_cases h : l % 2 = 1
  · have h1 : (l - 1) % 2 = 0 := by omega
    have h2 : (l - 1) / 2 = l / 2 := by omega
    simp [h, h1, h2]
  · have h1 : (l + 1) % 2 = 1 := by omega
    have h2 : (l + 1) / 2 = l / 2 := by omega
    simp [h, h1, h2]

theorem litVal_pos (σ : Nat → Bool) (i : Nat) : litVal σ (2 * i) = σ i := by
  unfold litVal
  have h1 : (2 * i) % 2 = 0 := by omega
  have h2 : (2 * i) / 2 = i := by omega
  simp [h1, h2]

theorem litVal_neg (σ : Nat → Bool) (i : Nat) : litVal σ (2 * i + 1) = !σ i := by
  unfold litVal
  have h1 : (2 * i + 1) % 2 = 1 := by omega
  have h2 : (2 * i + 1) / 2 = i := by omega
  simp [h1, h2]

/-- σ extended with the certificate's branch atoms. -/
def ext (n : Nat) (σ : Nat → Bool) (x : Nat → Int) (extra : Trie Atom) (v : Nat) : Bool :=
  if v < n then σ v else
    match extra.get v with
    | some a => decide (linVal x a.lin ≤ a.k)
    | none => false

theorem litVal_ext {n σ x extra l} (h : l / 2 < n) : litVal (ext n σ x extra) l = litVal σ l := by
  simp [litVal, ext, h]

def DBOk (τ : Nat → Bool) (db : Trie (List Nat)) : Prop :=
  ∀ i c, db.get i = some c → clauseVal τ c = true

def AOk (τ : Nat → Bool) (A : Asg) : Prop :=
  ∀ v b, A.get v = some b → τ v = b

theorem clauseVal_eq_true {τ c} : clauseVal τ c = true ↔ ∃ l ∈ c, litVal τ l = true := by
  simp [clauseVal]

theorem all_litVal_ext {n σ x extra} : ∀ {args : List Nat}, (∀ a ∈ args, a / 2 < n) →
    args.all (litVal (ext n σ x extra)) = args.all (litVal σ)
  | [], _ => rfl
  | a :: as, h => by
    simp only [List.all_cons]
    rw [litVal_ext (h a (by simp)), all_litVal_ext (fun b hb => h b (by simp [hb]))]

theorem atomAt_ok {P : Problem} {x σ extra} (hm : Models P x σ) {v a}
    (h : atomAt P extra v = some a) : ext P.n σ x extra v = decide (linVal x a.lin ≤ a.k) := by
  unfold atomAt at h
  by_cases hv : v < P.n
  · simp only [hv, ite_true] at h
    split at h
    · rename_i a' hd
      simp only [Option.some.injEq] at h; subst h
      have := hm.1 v _ hd
      simp only [DefOk] at this
      simp [ext, hv, this]
    · simp at h
  · simp only [hv, ite_false] at h
    simp [ext, hv, h]

theorem gateClause_ok {P : Problem} {x σ extra} (hm : Models P x σ) {v j c}
    (h : gateClause P v j = some c) : clauseVal (ext P.n σ x extra) c = true := by
  unfold gateClause at h
  by_cases hv : v < P.n
  · simp only [hv, ite_true] at h
    split at h
    · rename_i args hd
      have hdef := hm.1 v _ hd
      simp only [DefOk] at hdef
      have hσv : ext P.n σ x extra v = σ v := by simp [ext, hv]
      split at h
      · split at h
        · rename_i a ha
          split at h
          · rename_i hlt
            simp only [Option.some.injEq] at h; subst h
            have hmem : a ∈ args := List.mem_of_getElem? ha
            simp only [clauseVal, List.any_cons, List.any_nil, Bool.or_false, litVal_neg, hσv,
              litVal_ext hlt]
            cases hs : σ v
            · simp
            · rw [hs] at hdef
              simp [(List.all_eq_true.mp hdef.symm) a hmem]
          · simp at h
        · simp at h
      · split at h
        · rename_i hc
          simp only [Option.some.injEq] at h; subst h
          have hall : ∀ a ∈ args, a / 2 < P.n := by
            have := hc.2; simp only [List.all_eq_true, decide_eq_true_eq] at this; exact this
          simp only [clauseVal, List.any_cons, litVal_pos, hσv]
          cases hs : σ v
          · rw [hs] at hdef
            have h' := hdef.symm
            rw [List.all_eq_false] at h'
            obtain ⟨a, ha, hf⟩ := h'
            simp only [Bool.false_or, List.any_map, List.any_eq_true, Function.comp_apply]
            refine ⟨a, ha, ?_⟩
            rw [litVal_negLit, litVal_ext (hall a ha)]
            simpa using hf
          · simp
        · simp at h
    · simp at h
  · simp [hv] at h

theorem fetch_ok {P : Problem} {x σ extra db} (hm : Models P x σ) (hdb : DBOk (ext P.n σ x extra) db)
    {h c} (hf : fetch P db h = some c) : clauseVal (ext P.n σ x extra) c = true := by
  cases h with
  | db id => exact hdb _ _ hf
  | gate v j => exact gateClause_ok hm hf
  | root i =>
    simp only [fetch] at hf
    split at hf
    · rename_i r hri
      split at hf
      · rename_i hr
        simp only [Option.some.injEq] at hf; subst hf
        simp only [clauseVal, List.any_cons, List.any_nil, Bool.or_false]
        rw [litVal_ext hr]; exact hm.2 i r hri
      · simp at hf
    · simp at hf

/-! ### Farkas -/

theorem linVal_append (x : Nat → Int) (a b : List (Nat × Int)) :
    linVal x (a ++ b) = linVal x a + linVal x b := by
  induction a with
  | nil => simp [linVal]
  | cons e r ih => obtain ⟨v, c⟩ := e; simp [linVal, ih, Int.add_assoc]

theorem linVal_scale (x : Nat → Int) (m : Int) (a : List (Nat × Int)) :
    linVal x (scale m a) = m * linVal x a := by
  induction a with
  | nil => simp [scale, linVal]
  | cons e r ih =>
    obtain ⟨v, c⟩ := e
    simp only [scale, List.map_cons] at ih ⊢
    simp only [linVal, ih, Int.mul_add, Int.mul_assoc]

theorem linVal_neg (x : Nat → Int) (a : List (Nat × Int)) :
    linVal x (a.map (fun e => (e.1, -e.2))) = -linVal x a := by
  induction a with
  | nil => simp [linVal]
  | cons e r ih =>
    obtain ⟨v, c⟩ := e
    simp only [List.map_cons, linVal, ih, Int.neg_add, Int.neg_mul]

theorem linVal_addLin (x : Nat → Int) :
    ∀ (a b : List (Nat × Int)), linVal x (addLin a b) = linVal x a + linVal x b
  | [], b => by simp [addLin, linVal]
  | (v, c) :: xs, b => by
    have ih := linVal_addLin x xs
    simp only [addLin, linVal]
    induction b with
    | nil => simp [addTerm, linVal]
    | cons e ys ihb =>
      obtain ⟨w, e⟩ := e
      simp only [addTerm]
      split
      · simp only [linVal, ih]; omega
      · split
        · simp only [linVal, ihb]; omega
        · have : v = w := by omega
          subst this
          simp only [linVal, ih]; rw [Int.add_mul]; omega

theorem linVal_zero (x : Nat → Int) :
    ∀ (L : List (Nat × Int)), (∀ e ∈ L, e.2 = 0) → linVal x L = 0
  | [], _ => rfl
  | (v, c) :: r, h => by
    have hc : c = 0 := h (v, c) (by simp)
    simp only [linVal, hc, Int.zero_mul, Int.zero_add]
    exact linVal_zero x r (fun e he => h e (by simp [he]))

theorem constr_holds {x τ} {a : Atom} {l : Nat} (ha : τ (l / 2) = decide (linVal x a.lin ≤ a.k))
    (hl : litVal τ l = false) : linVal x (constr a l).1 ≤ (constr a l).2 := by
  unfold constr
  unfold litVal at hl
  by_cases h : l % 2 = 1
  · simp only [h, ite_true, Bool.not_eq_false'] at hl ⊢
    rw [hl] at ha
    simpa using ha.symm
  · simp only [h, ite_false] at hl ⊢
    rw [hl] at ha
    have : ¬ linVal x a.lin ≤ a.k := by simpa using ha.symm
    rw [linVal_neg]
    omega

theorem farkasGo_holds {x τ} {atm : Nat → Option Atom}
    (hat : ∀ v a, atm v = some a → τ v = decide (linVal x a.lin ≤ a.k)) :
    ∀ (ls ms : List Nat) (L : List (Nat × Int)) (K : Int), farkasGo atm ls ms = some (L, K) →
    (∀ l ∈ ls, litVal τ l = false) → linVal x L ≤ K
  | [], [], L, K, h, _ => by simp [farkasGo] at h; obtain ⟨rfl, rfl⟩ := h; simp [linVal]
  | [], _ :: _, _, _, h, _ => by simp [farkasGo] at h
  | _ :: _, [], _, _, h, _ => by simp [farkasGo] at h
  | l :: ls, m :: ms, L, K, h, hf => by
    simp only [farkasGo] at h
    split at h
    · rename_i a L' K' ha hrest
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have ih := farkasGo_holds hat ls ms L' K' hrest (fun l' h' => hf l' (by simp [h']))
      have hc := constr_holds (hat _ _ ha) (hf l (by simp))
      rw [linVal_addLin, linVal_scale]
      have hm : (0 : Int) ≤ (m : Int) := Int.natCast_nonneg m
      have := Int.mul_le_mul_of_nonneg_left hc hm
      omega
    · simp at h

theorem farkasOk_sound {x τ} {atm : Nat → Option Atom}
    (hat : ∀ v a, atm v = some a → τ v = decide (linVal x a.lin ≤ a.k)) {ls ms : List Nat}
    (h : farkasOk atm ls ms = true) : clauseVal τ ls = true := by
  unfold farkasOk at h
  split at h
  · rename_i L K hg
    simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    cases hcv : clauseVal τ ls with
    | true => rfl
    | false =>
    have hc : ¬ clauseVal τ ls = true := by simp [hcv]
    exfalso
    have hf : ∀ l ∈ ls, litVal τ l = false := by
      intro l hl
      cases hv : litVal τ l
      · rfl
      · exact absurd (clauseVal_eq_true.mpr ⟨l, hl, hv⟩) hc
    have h1 := farkasGo_holds hat ls ms L K hg hf
    have h2 := linVal_zero x L h.1
    omega
  · simp at h

/-! ### Unit propagation -/

theorem litStat_sound {τ A l b} (hA : AOk τ A) (h : litStat A l = some b) : litVal τ l = b := by
  unfold litStat at h
  split at h
  · rename_i b' hb
    simp only [Option.some.injEq] at h
    have := hA _ _ hb
    unfold litVal; rw [this]; exact h
  · simp at h

theorem unitScan_none {τ A} (hA : AOk τ A) : ∀ (c : List Nat) (s : US),
    unitScan A c s = .none → s = .none ∧ ∀ l ∈ c, litVal τ l = false
  | [], s, h => by simp [unitScan] at h; subst h; simp
  | l :: ls, s, h => by
    simp only [unitScan] at h
    split at h
    · simp at h
    · rename_i hs
      obtain ⟨h1, h2⟩ := unitScan_none hA ls s h
      refine ⟨h1, ?_⟩
      intro l' hl'
      simp only [List.mem_cons] at hl'
      rcases hl' with rfl | hl'
      · exact litStat_sound hA hs
      · exact h2 l' hl'
    · split at h
      · have := (unitScan_none hA ls _ h).1; simp at this
      · simp at h

theorem unitScan_one {τ A} (hA : AOk τ A) : ∀ (c : List Nat) (s : US) (u : Nat),
    unitScan A c s = .one u → (s = .one u ∨ (s = .none ∧ u ∈ c)) ∧
      ∀ l ∈ c, l = u ∨ litVal τ l = false
  | [], s, u, h => by simp [unitScan] at h; subst h; simp
  | l :: ls, s, u, h => by
    simp only [unitScan] at h
    split at h
    · simp at h
    · rename_i hs
      obtain ⟨h1, h2⟩ := unitScan_one hA ls s u h
      refine ⟨by rcases h1 with h1 | ⟨h1, h3⟩ <;> simp_all, ?_⟩
      intro l' hl'
      simp only [List.mem_cons] at hl'
      rcases hl' with rfl | hl'
      · exact .inr (litStat_sound hA hs)
      · exact h2 l' hl'
    · rename_i hs
      split at h
      · obtain ⟨h1, h2⟩ := unitScan_one hA ls _ u h
        have hlu : l = u := by
          rcases h1 with h1 | ⟨h1, _⟩
          · simpa using h1
          · simp at h1
        refine ⟨.inr ⟨rfl, by simp [hlu]⟩, ?_⟩
        intro l' hl'
        simp only [List.mem_cons] at hl'
        rcases hl' with rfl | hl'
        · exact .inl hlu
        · exact h2 l' hl'
      · simp at h

theorem aOk_insert {τ A v b} (hA : AOk τ A) (hb : τ v = b) : AOk τ (A.set v b) := by
  intro w c h
  rcases Asg.get_set h with ⟨rfl, rfl⟩ | h
  · exact hb
  · exact hA w c h

theorem rupGo_sound {τ} {fe : Hint → Option (List Nat)}
    (hfe : ∀ h c, fe h = some c → clauseVal τ c = true) :
    ∀ (hs : List Hint) (A : Asg), AOk τ A → rupGo fe hs A = true → False
  | [], _, _, h => by simp [rupGo] at h
  | h :: hs, A, hA, hr => by
    simp only [rupGo] at hr
    split at hr
    · simp at hr
    · rename_i c hc
      have hcv := hfe _ _ hc
      split at hr
      · rename_i hu
        obtain ⟨_, hall⟩ := unitScan_none hA c .none hu
        obtain ⟨l, hl, hv⟩ := clauseVal_eq_true.mp hcv
        rw [hall l hl] at hv; simp at hv
      · rename_i u hu
        obtain ⟨_, hall⟩ := unitScan_one hA c .none u hu
        apply rupGo_sound hfe hs _ _ hr
        apply aOk_insert hA
        obtain ⟨l, hl, hv⟩ := clauseVal_eq_true.mp hcv
        rcases hall l hl with rfl | hf
        · unfold litVal at hv
          by_cases hm : l % 2 = 1
          · simp only [hm, ite_true, Bool.not_eq_true'] at hv
            have : (l % 2 == 0) = false := by simp; omega
            rw [this, hv]
          · simp only [hm, ite_false] at hv
            have : (l % 2 == 0) = true := by simp; omega
            rw [this, hv]
        · rw [hf] at hv; simp at hv
      · simp at hr

theorem falsify_ok {τ} : ∀ (c : List Nat) (A : Asg), AOk τ A →
    (∀ l ∈ c, litVal τ l = false) → AOk τ (falsify A c)
  | [], A, hA, _ => hA
  | l :: ls, A, hA, hf => by
    simp only [falsify]
    apply falsify_ok ls _ _ (fun l' h => hf l' (by simp [h]))
    apply aOk_insert hA
    have hv := hf l (by simp)
    unfold litVal at hv
    by_cases hm : l % 2 = 1
    · simp only [hm, ite_true, Bool.not_eq_false'] at hv
      simp [hm, hv]
    · simp only [hm, ite_false] at hv
      have : (l % 2 == 1) = false := by simp; omega
      rw [this, hv]

theorem rupOk_sound {τ} {fe : Hint → Option (List Nat)}
    (hfe : ∀ h c, fe h = some c → clauseVal τ c = true) {c : List Nat} {hints : List Hint}
    (h : rupOk fe c hints = true) : clauseVal τ c = true := by
  cases hcv : clauseVal τ c with
  | true => rfl
  | false =>
  have hc : ¬ clauseVal τ c = true := by simp [hcv]
  exfalso
  have hf : ∀ l ∈ c, litVal τ l = false := by
    intro l hl
    cases hv : litVal τ l
    · rfl
    · exact absurd (clauseVal_eq_true.mpr ⟨l, hl, hv⟩) hc
  have hA : AOk τ (falsify .empty c) := by
    apply falsify_ok c _ _ hf
    intro v b h; simp [Asg.get_empty] at h
  exact rupGo_sound hfe hints _ hA h

theorem dbOk_insert {τ db i c} (hdb : DBOk τ db) (hc : clauseVal τ c = true) :
    DBOk τ (db.insert F i c) := by
  intro j d h
  rcases Trie.get_insert _ _ _ _ _ _ h with ⟨_, rfl⟩ | h
  · exact hc
  · exact hdb j d h

theorem run_sound {P : Problem} {x σ extra} (hm : Models P x σ) :
    ∀ (ss : List Step) (db : Trie (List Nat)), DBOk (ext P.n σ x extra) db →
      run P extra ss db = true → False
  | [], _, _, h => by simp [run] at h
  | .rup id lits hints :: ss, db, hdb, h => by
    simp only [run, Bool.and_eq_true, Bool.or_eq_true, List.isEmpty_iff] at h
    have hc := rupOk_sound (fun _ _ hf => fetch_ok hm hdb hf) h.1
    rcases h.2 with he | hr
    · subst he; simp [clauseVal] at hc
    · exact run_sound hm ss _ (dbOk_insert hdb hc) hr
  | .theory id lits mults :: ss, db, hdb, h => by
    simp only [run, Bool.and_eq_true] at h
    have hc := farkasOk_sound (fun _ _ ha => atomAt_ok hm ha) h.1
    exact run_sound hm ss _ (dbOk_insert hdb hc) h.2

theorem check_sound {P : Problem} {extra : Trie Atom} {steps : List Step}
    (h : check P extra steps = true) : ∀ x σ, ¬ Models P x σ := by
  intro x σ hm
  apply run_sound hm steps .nil _ h
  intro i c h; simp [Trie.get_nil] at h

end Lia
