import Pipeline.Surface.Tr.FragmentLogic

/-! # Experimental F0019 / #248, comparison leaves under Boolean connectives -/

namespace Pipeline.Surface.Tr.Fragment.Sorted
open _root_.Surface LocalTail Mixed
open Series (Info Parse test)
open DualTail (Context Kind)

variable {I J : Initializers} {ρ : Context} {e : SExpr} {a : Info} {d : Nat}

def numericPair (I : Initializers) (ρ : Context) (sp : Span) (l r : SExpr) : Option Info := do
  let a := test sp l r (← I.number 15 ρ l) (← I.number 15 ρ r)
  return flagInfo a.marks a.height

/-- Numeric operands use the enclosing comparison policy. A comparison
and a nonempty block each stop context probing. A block passes the
smaller Boolean depth to its tail and charges its full statement walk. -/
def logicAt (blocks intEq : Bool) (I : Initializers) : Nat → Parse
  | 0 => fun _ _ => none
  | d+1 => fun ρ e => match e with
    | .mk (.binary .lt l r) sp => numericPair I ρ sp l r
    | .mk (.unary .not e) sp | .mk (.block (.mk [] e _)) sp => do
      let a ← logicAt blocks intEq I d ρ e
      return flagInfo (a.marks.mark sp .flag) (a.height+1)
    | .mk (.block (.mk (stmt :: ss) e _)) sp =>
      if blocks then do
        let a ← I.walk (I.number 16) (logicAt blocks intEq I d) ρ (stmt :: ss) e
        return flagInfo (a.marks.mark sp .flag) (a.height+1)
      else none
    | .mk (.binary .eq l r) sp =>
      -- Preserve the Boolean choice, including its distinct probe depth.
      match logicAt blocks intEq I d ρ l, logicAt blocks intEq I d ρ r with
      | some a, some b =>
        some (flagInfo ((Wrapped.order 16 l r a.marks b.marks).mark sp .flag) (max a.height b.height+1))
      | _, _ => if intEq then numericPair I ρ sp l r else none
    | .mk (.binary .and l r) sp => do
      let a ← logicAt blocks intEq I d ρ l
      let b ← logicAt blocks intEq I d ρ r
      let chain := a.flat.thenWrite b.marks
      return ⟨chain.mark sp .flag,chain,max a.height b.height+1⟩
    | _ => formula 1 ρ e

theorem logicAt_sound {blocks intEq} (bound : blocks = true → d ≤ 16)
    (run : logicAt blocks intEq I d ρ e = some a) :
    ∃ i, LogicTree blocks ρ e a.marks a.flat a.height i ∧ i ≤ d := by
  induction d generalizing ρ e a with
  | zero => contradiction
  | succ d ih =>
    have down : blocks = true → d ≤ 16 := fun enabled => Nat.le_of_succ_le (bound enabled)
    rw [logicAt] at run
    dsimp only at run
    split at run
    · simp only [numericPair,Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at run
      obtain ⟨_,l,_,r,rfl⟩ := run
      exact ⟨1,.cmp _ (operand15 l) (operand15 r),by omega⟩
    · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at run
      obtain ⟨_,sub,rfl⟩ := run
      obtain ⟨_,inner,small⟩ := ih down sub
      exact ⟨_,.neg _ inner,Nat.succ_le_succ small⟩
    · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at run
      obtain ⟨_,sub,rfl⟩ := run
      obtain ⟨_,inner,small⟩ := ih down sub
      exact ⟨_,.group _ _ inner,Nat.succ_le_succ small⟩
    · split at run <;> try contradiction
      rename_i enabled
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at run
      obtain ⟨_,walk,rfl⟩ := run
      have last {σ x b} (hit : logicAt blocks intEq I d σ x = some b) : Value .flag σ x b := by
        obtain ⟨_,tree,small⟩ := ih down hit
        exact tree.value (Nat.le_trans small (down enabled))
      have nums {σ x b} (hit : I.number 16 σ x = some b) : Value .num σ x b :=
        (Initializers.number_sound (I := I) (s := ⟨"",[],[]⟩) (h := (none,Witness.step "x"))
          (by decide) hit).direct
      exact ⟨1,.scopedBlock enabled _ _ (Initializers.walk_sound nums last walk),by omega⟩
    · split at run
      · rename_i l r
        cases run
        obtain ⟨_,left,il⟩ := ih down l
        obtain ⟨_,right,ir⟩ := ih down r
        exact ⟨_,.equal _ left right,Nat.succ_le_succ (Nat.max_le.mpr ⟨il,ir⟩)⟩
      · split at run <;> try contradiction
        simp only [numericPair,Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at run
        obtain ⟨_,l,_,r,rfl⟩ := run
        exact ⟨1,.intEq _ (operand15 l) (operand15 r),by omega⟩
    · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at run
      obtain ⟨_,l,_,r,rfl⟩ := run
      obtain ⟨_,left,il⟩ := ih down l
      obtain ⟨_,right,ir⟩ := ih down r
      exact ⟨_,.conj _ left right,Nat.succ_le_succ (Nat.max_le.mpr ⟨il,ir⟩)⟩
    · obtain ⟨base,small⟩ := formula_sound run
      exact ⟨_,.base base,by omega⟩

def logicWith := logicAt false

theorem logicWith_sound {intEq} (run : logicWith intEq I d ρ e = some a) :
    ∃ i, Logic ρ e a.marks a.flat a.height i ∧ i ≤ d :=
  logicAt_sound (blocks := false) (by intro h; contradiction) run

def logic := logicWith false

theorem logic_sound (run : logic I d ρ e = some a) :
    ∃ i, Logic ρ e a.marks a.flat a.height i ∧ i ≤ d :=
  logicWith_sound run

/-- Keep the existing top-level representation (including its unused
flat field). Only retry connective roots after an unsuccessful choice. -/
def pickWith (intEq : Bool) (I : Initializers) (num : Parse) (ρ : Context) (e : SExpr) : Option (Kind × Info) :=
  match pickComparison I num ρ e with
  | some u => some u
  | none => match e with
    | .mk (.binary .lt _ _) _ => none
    | _ => (logicWith intEq I 16 ρ e).map (Prod.mk .flag)

theorem pickWith_sound {intEq} {num : Parse} {j}
    (nums : ∀ {σ x b}, num σ x = some b → Value .num σ x b)
    (ok : pickWith intEq I num ρ e = some (j,a)) : Value j ρ e a := by
  unfold pickWith at ok
  split at ok
  · rename_i run
    cases ok
    exact pickComparison_sound nums run
  · split at ok <;> try contradiction
    obtain ⟨_,run,eq⟩ := Option.map_eq_some_iff.mp ok
    cases eq
    obtain ⟨_,tree,small⟩ := logicWith_sound run
    exact tree.value small

def pickLogic := pickWith false

theorem pickLogic_sound {num : Parse} {j}
    (nums : ∀ {σ x b}, num σ x = some b → Value .num σ x b)
    (ok : pickLogic I num ρ e = some (j,a)) : Value j ρ e a :=
  pickWith_sound nums ok

def logicalLayer (I : Initializers) : Initializers :=
  ⟨pickLogic I,fun nums ok => pickLogic_sound nums ok⟩

def logicalLayers : Nat → Initializers
  | 0 => formulas
  | n+1 => logicalLayer (logicalLayers n)

def logical := logicalLayers 16

theorem comparison_pick_of {pair} {K L : Initializers}
    (sub : Preserves (I.number 15) (J.number 15))
    (keep : Preserves (K.number d) (L.number d))
    (ok : pickComparison I (K.number d) ρ e = some pair) :
    pickComparison J (L.number d) ρ e = some pair := by
  unfold pickComparison at ok ⊢
  split at ok
  · rename_i found
    rw [formula_pick_of keep found]
    exact ok
  · obtain ⟨_,run,rfl⟩ := Option.map_eq_some_iff.mp ok
    unfold comparisonInit at run
    split at run <;> try contradiction
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at run
    obtain ⟨_,l,_,r,rfl⟩ := run
    have miss (K : Initializers) (n : Nat) (x y : SExpr) (p : Span) :
        pickFormula (K.number n) ρ (.mk (.binary .lt x y) p) = none := by
      cases n <;> rfl
    simp only [miss,comparisonInit,sub l,sub r,Option.bind_eq_bind,Option.bind_some,pure]
    rfl

theorem logical_pick {pair}
    (sub : Preserves (I.number 15) (J.number 15))
    (keep : Preserves ((layer I).number d) ((logicalLayer J).number d))
    (ok : (layer I).pick ((layer I).number d) ρ e = some pair) :
    (logicalLayer J).pick ((logicalLayer J).number d) ρ e = some pair := by
  change pickComparison _ _ _ _ = _ at ok
  change pickWith false _ _ _ _ = _
  unfold pickWith
  rw [comparison_pick_of sub keep ok]

theorem logical_number (n : Nat) :
    Preserves ((layers n).number d) ((logicalLayers n).number d) := by
  induction n generalizing d with
  | zero => exact fun ok => ok
  | succ n ih =>
    exact number_of (I := layer (layers n)) (J := logicalLayer (logicalLayers n))
      (fun keep => logical_pick ih keep) d

theorem logical_inspect (ok : comparisons.scanner.inspect e = some a) :
    logical.scanner.inspect e = some a :=
  inspect_of (I := layer (layers 15)) (J := logicalLayer (logicalLayers 15))
    (fun keep => logical_pick (logical_number 15) keep) ok

theorem logical_analysis {ss sp w} (ok : comparisons.scanner.analyze sp ss = some w) :
    logical.scanner.analyze sp ss = some w ∧ logical.scanner.budget ss = comparisons.scanner.budget ss :=
  analysis_of (F := comparisons.scanner) (G := logical.scanner) logical_inspect ok

theorem logical_coverage {g : Graph} (old : comparisons.scanner.family.Coverage g) :
    logical.scanner.family.Coverage g :=
  coverage_of (F := comparisons.scanner) (G := logical.scanner) logical_inspect old

end Pipeline.Surface.Tr.Fragment.Sorted
