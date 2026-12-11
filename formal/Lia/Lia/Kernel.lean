import Lia.Check

/-!
# Kernel-speed checker

`check` written on raw recursors (`List.rec`, `Trie.rec`, `Nat.rec`, `Bool.rec`) instead of
structural recursion, which the kernel evaluates through `brecOn` several times slower. Each
function is proved equal to its counterpart in `Lia.Check`, so `checkK_eq` transfers
`check_sound`. These definitions are for `decide +kernel` only; they have no compiled code.
-/

namespace Lia

noncomputable section

/-- `if a = b then x else y` on `Nat`, by the kernel's `Nat.beq`. -/
def ifEq {α} (a b : Nat) (x y : α) : α := Bool.rec y x (Nat.beq a b)

/-- `if a < b then x else y` on `Nat`, by the kernel's `Nat.blt`. -/
def ifLt {α} (a b : Nat) (x y : α) : α := Bool.rec y x (Nat.blt a b)

def ifB {α} (b : Bool) (x y : α) : α := Bool.rec y x b

theorem ifEq_eq {α} (a b : Nat) (x y : α) : ifEq a b x y = if a = b then x else y := by
  unfold ifEq
  cases hb : Nat.beq a b
  · simp [Nat.ne_of_beq_eq_false hb]
  · simp [Nat.eq_of_beq_eq_true hb]

theorem ifLt_eq {α} (a b : Nat) (x y : α) : ifLt a b x y = if a < b then x else y := by
  unfold ifLt
  cases hb : Nat.blt a b
  · have : ¬ a < b := fun h => by simp [Nat.blt_eq.mpr h] at hb
    simp [this]
  · simp [Nat.blt_eq.mp hb]

theorem ifB_eq {α} (b : Bool) (x y : α) : ifB b x y = if b then x else y := by
  cases b <;> rfl

def Trie.getK {α} (t : Trie α) : Nat → Option α :=
  Trie.rec (motive := fun _ => Nat → Option α) (fun _ => none)
    (fun v _ _ gl gr k => Nat.casesOn (motive := fun _ => Option α) k v
      (fun k => ifEq (Nat.mod k 2) 0 (gl (Nat.div k 2)) (gr (Nat.div k 2)))) t

theorem Trie.getK_eq {α} (t : Trie α) (k : Nat) : t.getK k = t.get k := by
  induction t generalizing k with
  | nil => cases k <;> rfl
  | node v l r ihl ihr =>
    cases k with
    | zero => rfl
    | succ k =>
      show ifEq (k % 2) 0 (l.getK (k / 2)) (r.getK (k / 2)) = _
      rw [ifEq_eq, ihl, ihr]; rfl

def Trie.withTrieK {α β} (t : Trie α) (k : Trie α → β) : β :=
  Trie.casesOn (motive := fun _ => β) t (k .nil) (fun v l r => k (.node v l r))

theorem Trie.withTrieK_eq {α β} (t : Trie α) (k : Trie α → β) : withTrieK t k = k t := by
  cases t <;> rfl

def Trie.insertK {α} (f : Nat) : Trie α → Nat → α → Trie α :=
  Nat.rec (motive := fun _ => Trie α → Nat → α → Trie α)
    (fun t k a => Nat.casesOn (motive := fun _ => Trie α) k
      (Trie.casesOn (motive := fun _ => Trie α) t (.node (some a) .nil .nil) (fun _ l r => .node (some a) l r))
      (fun _ => t))
    (fun _ ih t k a => Nat.casesOn (motive := fun _ => Trie α) k
      (Trie.casesOn (motive := fun _ => Trie α) t (.node (some a) .nil .nil) (fun _ l r => .node (some a) l r))
      (fun k => Trie.casesOn (motive := fun _ => Trie α) t
        (ifEq (Nat.mod k 2) 0 (withTrieK (ih .nil (Nat.div k 2) a) (fun c => .node none c .nil))
          (withTrieK (ih .nil (Nat.div k 2) a) (fun c => .node none .nil c)))
        (fun v l r => ifEq (Nat.mod k 2) 0 (withTrieK (ih l (Nat.div k 2) a) (fun c => .node v c r))
          (withTrieK (ih r (Nat.div k 2) a) (fun c => .node v l c)))))
    f

theorem Trie.insertK_eq {α} (f : Nat) (t : Trie α) (k : Nat) (a : α) :
    Trie.insertK f t k a = t.insert f k a := by
  induction f generalizing t k with
  | zero => cases t <;> cases k <;> rfl
  | succ f ih =>
    cases k with
    | zero => cases t <;> rfl
    | succ k =>
      cases t with
      | nil =>
        show ifEq (k % 2) 0 (withTrieK (insertK f .nil (k / 2) a) _) (withTrieK (insertK f .nil (k / 2) a) _) = _
        simp only [ifEq_eq, withTrieK_eq, ih, insert, withTrie_eq]
      | node v l r =>
        show ifEq (k % 2) 0 (withTrieK (insertK f l (k / 2) a) _) (withTrieK (insertK f r (k / 2) a) _) = _
        simp only [ifEq_eq, withTrieK_eq, ih, insert, withTrie_eq]

def allK {α} (p : α → Bool) (l : List α) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun a _ r => ifB (p a) r false) l

theorem allK_eq {α} (p : α → Bool) (l : List α) : allK p l = l.all p := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    show ifB (p a) (allK p l) false = _
    rw [ifB_eq, ih]; cases h : p a <;> simp [h]

def mapK {α β} (f : α → β) (l : List α) : List β :=
  List.rec (motive := fun _ => List β) [] (fun a _ r => f a :: r) l

theorem mapK_eq {α β} (f : α → β) (l : List α) : mapK f l = l.map f := by
  induction l with
  | nil => rfl
  | cons a l ih => show f a :: mapK f l = _; rw [ih]; rfl

def lengthK {α} (l : List α) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun _ _ r => r + 1) l

theorem lengthK_eq {α} (l : List α) : lengthK l = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => show lengthK l + 1 = _; rw [ih]; rfl

def nthK {α} (l : List α) : Nat → Option α :=
  List.rec (motive := fun _ => Nat → Option α) (fun _ => none)
    (fun a _ r j => Nat.casesOn (motive := fun _ => Option α) j (some a) r) l

theorem nthK_eq {α} (l : List α) (j : Nat) : nthK l j = l[j]? := by
  induction l generalizing j with
  | nil => rfl
  | cons a l ih => cases j with
    | zero => rfl
    | succ j => show nthK l j = _; rw [ih]; rfl

def negLitK (l : Nat) : Nat := ifEq (Nat.mod l 2) 1 (Nat.sub l 1) (Nat.add l 1)

theorem negLitK_eq (l : Nat) : negLitK l = negLit l := by
  unfold negLitK negLit; rw [ifEq_eq]; rfl

def Asg.getK (A : Asg) (v : Nat) : Option Bool :=
  ifB (!(Nat.beq (Nat.land 1 (Nat.shiftRight A.mask v)) 0))
    (some (!(Nat.beq (Nat.land 1 (Nat.shiftRight A.vals v)) 0))) none

theorem Asg.getK_eq (A : Asg) (v : Nat) : A.getK v = A.get v := by
  unfold Asg.getK Asg.get; rw [ifB_eq]; rfl

def Asg.setK (A : Asg) (v : Nat) (b : Bool) : Asg :=
  ⟨Nat.lor A.mask (Nat.pow 2 v),
    ifB b (Nat.lor A.vals (Nat.pow 2 v)) (Nat.xor A.vals (Nat.land A.vals (Nat.pow 2 v)))⟩

theorem Asg.setK_eq (A : Asg) (v : Nat) (b : Bool) : A.setK v b = A.set v b := by
  unfold Asg.setK Asg.set; rw [ifB_eq]; rfl

def litStatK (A : Asg) (l : Nat) : Option Bool :=
  Option.casesOn (motive := fun _ => Option Bool) (A.getK (Nat.div l 2)) none
    (fun b => some (ifEq (Nat.mod l 2) 1 (!b) b))

theorem litStatK_eq (A : Asg) (l : Nat) : litStatK A l = litStat A l := by
  unfold litStatK litStat; rw [Asg.getK_eq]
  rcases A.get (l / 2) with _ | b
  · rfl
  · show some (ifEq _ _ _ _) = _; rw [ifEq_eq]; rfl

def gateClauseK (P : Problem) (v j : Nat) : Option (List Nat) :=
  ifLt v P.n
    (Option.casesOn (motive := fun _ => Option (List Nat)) (P.defs.getK v) none
      (fun d => Def.casesOn (motive := fun _ => Option (List Nat)) d none (fun _ => none)
        (fun args =>
          ifLt j (lengthK args)
            (Option.casesOn (motive := fun _ => Option (List Nat)) (nthK args j) none
              (fun a => ifLt (Nat.div a 2) P.n (some [Nat.add (Nat.mul 2 v) 1, a]) none))
            (ifEq j (lengthK args)
              (ifB (allK (fun a => Nat.blt (Nat.div a 2) P.n) args) (some ((Nat.mul 2 v) :: mapK negLitK args)) none)
              none))))
    none

theorem gateClauseK_eq (P : Problem) (v j : Nat) : gateClauseK P v j = gateClause P v j := by
  unfold gateClauseK gateClause
  simp only [ifLt_eq, ifEq_eq, ifB_eq, Trie.getK_eq, lengthK_eq, nthK_eq, allK_eq, mapK_eq]
  split
  · rcases h : P.defs.get v with _ | d
    · rfl
    · cases d with
      | free => rfl
      | atom a => rfl
      | and args =>
        simp only
        split
        · rcases args[j]? with _ | a <;> rfl
        · by_cases hj : j = args.length
          · simp only [hj, ite_true, true_and]
            rw [show (fun a => Nat.blt (Nat.div a 2) P.n) = (fun a => decide (a / 2 < P.n)) from rfl,
              show negLitK = negLit from funext negLitK_eq]
            rfl
          · simp [hj]
  · rfl

def fetchK (P : Problem) (db : Trie (List Nat)) (h : Hint) : Option (List Nat) :=
  Hint.casesOn (motive := fun _ => Option (List Nat)) h
    (fun id => db.getK id)
    (fun v j => gateClauseK P v j)
    (fun i => Option.casesOn (motive := fun _ => Option (List Nat)) (P.roots.getK i) none
      (fun r => ifLt (Nat.div r 2) P.n (some [r]) none))

theorem fetchK_eq (P : Problem) (db : Trie (List Nat)) (h : Hint) : fetchK P db h = fetch P db h := by
  cases h with
  | db id => exact Trie.getK_eq _ _
  | gate v j => exact gateClauseK_eq _ _ _
  | root i =>
    simp only [fetchK, Trie.getK_eq, fetch]
    rcases P.roots.get i with _ | r
    · rfl
    · show ifLt _ _ _ _ = _; rw [ifLt_eq]; rfl

def atomAtK (P : Problem) (extra : Trie Atom) (v : Nat) : Option Atom :=
  ifLt v P.n
    (Option.casesOn (motive := fun _ => Option Atom) (P.defs.getK v) none
      (fun d => Def.casesOn (motive := fun _ => Option Atom) d none (fun a => some a) (fun _ => none)))
    (extra.getK v)

theorem atomAtK_eq (P : Problem) (extra : Trie Atom) (v : Nat) : atomAtK P extra v = atomAt P extra v := by
  unfold atomAtK atomAt
  simp only [ifLt_eq, Trie.getK_eq]
  split
  · rcases P.defs.get v with _ | d
    · rfl
    · cases d <;> rfl
  · rfl

def constrK (a : Atom) (l : Nat) : List (Nat × Int) × Int :=
  ifEq (Nat.mod l 2) 1 (a.lin, a.k) (mapK (fun e => (e.1, Int.neg e.2)) a.lin, Int.sub (Int.neg a.k) 1)

theorem constrK_eq (a : Atom) (l : Nat) : constrK a l = constr a l := by
  unfold constrK constr; rw [ifEq_eq, mapK_eq]; rfl

def scaleK (m : Int) (lin : List (Nat × Int)) : List (Nat × Int) :=
  mapK (fun e => (e.1, Int.mul m e.2)) lin

theorem scaleK_eq (m : Int) (lin : List (Nat × Int)) : scaleK m lin = scale m lin := mapK_eq _ _

def addTermK (v : Nat) (c : Int) (rest : List (Nat × Int) → List (Nat × Int)) (xs : List (Nat × Int))
    (ys : List (Nat × Int)) : List (Nat × Int) :=
  List.rec (motive := fun _ => List (Nat × Int)) ((v, c) :: xs)
    (fun e ys r => Prod.casesOn (motive := fun _ => List (Nat × Int)) e fun w d =>
      ifLt v w ((v, c) :: rest ((w, d) :: ys))
        (ifLt w v ((w, d) :: r) ((v, Int.add c d) :: rest ys))) ys

theorem addTermK_eq (v : Nat) (c : Int) (rest : List (Nat × Int) → List (Nat × Int))
    (xs ys : List (Nat × Int)) : addTermK v c rest xs ys = addTerm v c rest xs ys := by
  induction ys with
  | nil => rfl
  | cons e ys ih =>
    obtain ⟨w, d⟩ := e
    show ifLt v w _ (ifLt w v ((w, d) :: addTermK v c rest xs ys) _) = _
    rw [ifLt_eq, ifLt_eq, ih]; rfl

def addLinK (xs ys : List (Nat × Int)) : List (Nat × Int) :=
  List.rec (motive := fun _ => List (Nat × Int) → List (Nat × Int)) (fun ys => ys)
    (fun e xs r ys => Prod.casesOn (motive := fun _ => List (Nat × Int)) e fun v c => addTermK v c r xs ys) xs ys

theorem addLinK_eq (xs ys : List (Nat × Int)) : addLinK xs ys = addLin xs ys := by
  induction xs generalizing ys with
  | nil => rfl
  | cons e xs ih =>
    obtain ⟨v, c⟩ := e
    show addTermK v c (addLinK xs) xs ys = _
    rw [addTermK_eq, show addLinK xs = addLin xs from funext ih]; rfl

def farkasGoK (atm : Nat → Option Atom) (ls ms : List Nat) : Option (List (Nat × Int) × Int) :=
  List.rec (motive := fun _ => List Nat → Option (List (Nat × Int) × Int))
    (fun ms => List.casesOn (motive := fun _ => Option (List (Nat × Int) × Int)) ms (some ([], 0)) (fun _ _ => none))
    (fun l _ r ms => List.casesOn (motive := fun _ => Option (List (Nat × Int) × Int)) ms none
      (fun m ms => Option.casesOn (motive := fun _ => Option (List (Nat × Int) × Int)) (atm (Nat.div l 2)) none
        (fun a => Option.casesOn (motive := fun _ => Option (List (Nat × Int) × Int)) (r ms) none
          (fun LK => Prod.casesOn (motive := fun _ => Option (List (Nat × Int) × Int)) LK fun L K =>
            some (addLinK (scaleK (Int.ofNat m) (constrK a l).1) L, Int.add (Int.mul (Int.ofNat m) (constrK a l).2) K)))))
    ls ms

theorem farkasGoK_eq (atm : Nat → Option Atom) (ls ms : List Nat) :
    farkasGoK atm ls ms = farkasGo atm ls ms := by
  induction ls generalizing ms with
  | nil => cases ms <;> rfl
  | cons l ls ih =>
    cases ms with
    | nil => rfl
    | cons m ms =>
      show Option.casesOn (motive := fun _ => Option (List (Nat × Int) × Int)) (atm (l / 2)) none
        (fun a => Option.casesOn (motive := fun _ => Option (List (Nat × Int) × Int)) (farkasGoK atm ls ms) none
          (fun LK => Prod.casesOn (motive := fun _ => Option (List (Nat × Int) × Int)) LK fun L K =>
            some (addLinK (scaleK (m : Int) (constrK a l).1) L, (m : Int) * (constrK a l).2 + K))) = _
      rw [ih]; simp only [farkasGo]
      cases ha : atm (l / 2) with
      | none => simp
      | some a =>
        cases hg : farkasGo atm ls ms with
        | none => simp
        | some LK =>
          obtain ⟨L, K⟩ := LK
          simp only [addLinK_eq, scaleK_eq, constrK_eq]

def farkasOkK (atm : Nat → Option Atom) (lits mults : List Nat) : Bool :=
  Option.casesOn (motive := fun _ => Bool) (farkasGoK atm lits mults) false
    (fun LK => Prod.casesOn (motive := fun _ => Bool) LK fun L K =>
      ifB (allK (fun e => e.2 == 0) L) (decide (K < 0)) false)

theorem farkasOkK_eq (atm : Nat → Option Atom) (lits mults : List Nat) :
    farkasOkK atm lits mults = farkasOk atm lits mults := by
  unfold farkasOkK farkasOk
  rw [farkasGoK_eq]
  rcases farkasGo atm lits mults with _ | ⟨L, K⟩
  · rfl
  · show ifB _ _ _ = _
    rw [ifB_eq, allK_eq]
    cases h : L.all (fun e => e.2 == 0) <;> simp [h]

def unitScanK (A : Asg) (c : List Nat) (s : US) : US :=
  List.rec (motive := fun _ => US → US) (fun s => s)
    (fun l _ r s => Option.casesOn (motive := fun _ => US) (litStatK A l)
      (US.casesOn (motive := fun _ => US) s (r (.one l)) (fun _ => .bad) .bad)
      (fun b => ifB b .bad (r s)))
    c s

theorem unitScanK_eq (A : Asg) (c : List Nat) (s : US) : unitScanK A c s = unitScan A c s := by
  induction c generalizing s with
  | nil => rfl
  | cons l ls ih =>
    show Option.casesOn (motive := fun _ => US) (litStatK A l)
      (US.casesOn (motive := fun _ => US) s (unitScanK A ls (.one l)) (fun _ => .bad) .bad)
      (fun b => ifB b .bad (unitScanK A ls s)) = _
    rw [litStatK_eq]
    simp only [unitScan]
    rcases litStat A l with _ | b
    · cases s <;> simp [ih]
    · cases b <;> simp [ifB, ih]

def rupGoK (fe : Hint → Option (List Nat)) (hs : List Hint) (A : Asg) : Bool :=
  List.rec (motive := fun _ => Asg → Bool) (fun _ => false)
    (fun h _ r A => Option.casesOn (motive := fun _ => Bool) (fe h) false
      (fun c => US.casesOn (motive := fun _ => Bool) (unitScanK A c .none) true
        (fun l => r (Asg.setK A (Nat.div l 2) (Nat.beq (Nat.mod l 2) 0))) false))
    hs A

theorem rupGoK_eq (fe : Hint → Option (List Nat)) (hs : List Hint) (A : Asg) :
    rupGoK fe hs A = rupGo fe hs A := by
  induction hs generalizing A with
  | nil => rfl
  | cons h hs ih =>
    show Option.casesOn (motive := fun _ => Bool) (fe h) false
      (fun c => US.casesOn (motive := fun _ => Bool) (unitScanK A c .none) true
        (fun l => rupGoK fe hs (Asg.setK A (l / 2) (l % 2 == 0))) false) = _
    simp only [rupGo]
    rcases fe h with _ | c
    · rfl
    · show US.casesOn (motive := fun _ => Bool) (unitScanK A c .none) true
        (fun l => rupGoK fe hs (Asg.setK A (l / 2) (l % 2 == 0))) false = _
      rw [unitScanK_eq]
      cases hu : unitScan A c .none with
      | none => simp [hu]
      | one l => simp only [hu, Asg.setK_eq]; exact ih _
      | bad => simp [hu]

def falsifyK (A : Asg) (c : List Nat) : Asg :=
  List.rec (motive := fun _ => Asg → Asg) (fun A => A) (fun l _ r A => r (Asg.setK A (Nat.div l 2) (Nat.beq (Nat.mod l 2) 1))) c A

theorem falsifyK_eq (A : Asg) (c : List Nat) : falsifyK A c = falsify A c := by
  induction c generalizing A with
  | nil => rfl
  | cons l ls ih =>
    show falsifyK (Asg.setK A (l / 2) (l % 2 == 1)) ls = _
    rw [Asg.setK_eq]; exact ih _

def runK (P : Problem) (extra : Trie Atom) (steps : List Step) (db : Trie (List Nat)) : Bool :=
  List.rec (motive := fun _ => Trie (List Nat) → Bool) (fun _ => false)
    (fun s _ r db => Step.casesOn (motive := fun _ => Bool) s
      (fun id lits hints =>
        ifB (rupGoK (fetchK P db) hints (falsifyK .empty lits))
          (List.casesOn (motive := fun _ => Bool) lits true
            (fun _ _ => Trie.withTrieK (Trie.insertK F db id lits) r))
          false)
      (fun id lits mults =>
        ifB (farkasOkK (atomAtK P extra) lits mults) (Trie.withTrieK (Trie.insertK F db id lits) r) false))
    steps db

theorem runK_eq (P : Problem) (extra : Trie Atom) (steps : List Step) (db : Trie (List Nat)) :
    runK P extra steps db = run P extra steps db := by
  induction steps generalizing db with
  | nil => rfl
  | cons s ss ih =>
    cases s with
    | rup id lits hints =>
      show ifB (rupGoK (fetchK P db) hints (falsifyK .empty lits))
        (List.casesOn (motive := fun _ => Bool) lits true
          (fun _ _ => Trie.withTrieK (Trie.insertK F db id lits) (runK P extra ss))) false = _
      rw [ifB_eq, falsifyK_eq, show fetchK P db = fetch P db from funext (fetchK_eq P db), rupGoK_eq]
      simp only [run, rupOk]
      cases rupGo (fetch P db) hints (falsify .empty lits)
      · rfl
      · cases lits with
        | nil => rfl
        | cons l ls =>
          show Trie.withTrieK (Trie.insertK F db id (l :: ls)) (runK P extra ss) = _
          rw [Trie.withTrieK_eq, Trie.insertK_eq, ih]; simp
    | theory id lits mults =>
      show ifB (farkasOkK (atomAtK P extra) lits mults)
        (Trie.withTrieK (Trie.insertK F db id lits) (runK P extra ss)) false = _
      rw [ifB_eq, show atomAtK P extra = atomAt P extra from funext (atomAtK_eq P extra), farkasOkK_eq,
        Trie.withTrieK_eq, Trie.insertK_eq, ih]
      simp only [run]
      cases farkasOk (atomAt P extra) lits mults <;> rfl

def checkK (P : Problem) (extra : Trie Atom) (steps : List Step) : Bool :=
  runK P extra steps .nil

theorem checkK_eq (P : Problem) (extra : Trie Atom) (steps : List Step) :
    checkK P extra steps = check P extra steps :=
  runK_eq _ _ _ _

end

end Lia
