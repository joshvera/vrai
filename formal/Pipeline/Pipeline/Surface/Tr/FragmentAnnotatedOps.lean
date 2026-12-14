import Pipeline.Surface.Tr.FragmentAnnotatedArithmetic
import Pipeline.Surface.Tr.FragmentAnnotatedFormula

/-! # Experimental F0019 / #248, inspect Boolean formulas with annotated leaves -/

namespace Pipeline.Surface.Tr.Fragment.Annotated
open _root_.Surface Mixed LocalTail
open Series (Info Parse)
open Sorted (bindings flagInfo)
open DualTail (Context empty)

variable {ρ : Context} {d : Nat} {e : SExpr} {a : Info} {pick : Picker}

/-- Try the integer branch only after the Boolean equality route misses. -/
def pairBy (enabled : Bool) (num : Parse) (ρ : Context) (sp : Span) (l r : SExpr) :
    Option Info := do
  if enabled then
    let a := Series.test sp l r (← num ρ l) (← num ρ r)
    return flagInfo a.marks a.height
  else none

def OperandSound (num : Parse) := ∀ {ρ e a}, num ρ e = some a → Operand ρ e a

theorem pairBy_sound {enabled sp l r} {op : _root_.Surface.BinaryOp} {num : Parse}
    (numbers : OperandSound num)
    (kind : op = .lt ∨ op = .eq) (ok : pairBy enabled num ρ sp l r = some a) :
    Formula ρ (.mk (.binary op l r) sp) a.marks a.flat a.height 1 := by
  unfold pairBy at ok
  split at ok <;> try contradiction
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at ok
  obtain ⟨_,left,_,right,rfl⟩ := ok
  exact .numeric _ kind (numbers left) (numbers right)

def numericPair (enabled : Bool) (pick : Picker) := pairBy enabled (numberAt pick)

theorem numericPair_sound {enabled sp l r} {op : _root_.Surface.BinaryOp} (sound : Sound pick)
    (kind : op = .lt ∨ op = .eq) (ok : numericPair enabled pick ρ sp l r = some a) :
    Formula ρ (.mk (.binary op l r) sp) a.marks a.flat a.height 1 :=
  pairBy_sound (num := numberAt pick) (numberAt_sound sound) kind ok

/-- The operator depth bounds probes, independently of the statement
walk. An existing formula is consumed whole, including its flat writes. -/
def operatorsBy (num : Parse) (enabled : Bool) (pick : Picker) : Nat → Parse
  | 0 => fun _ _ => none
  | n+1 => fun ρ e =>
    match Sorted.logicAt true true bindings (n+1) ρ e with
    | some a => some a
    | none => match e with
      | .mk (.block (.mk (b :: ss) tail _)) sp =>
        match scan pick ρ (b :: ss) tail with
        | some (.flag,u) => some (flagInfo (u.marks.mark sp .flag) (u.height+1))
        | _ => none
      | .mk (.unary .not t) sp | .mk (.block (.mk [] t _)) sp => do
        let u ← operatorsBy num enabled pick n ρ t
        return flagInfo (u.marks.mark sp .flag) (u.height+1)
      | .mk (.binary .eq l r) sp =>
        match operatorsBy num enabled pick n ρ l, operatorsBy num enabled pick n ρ r with
        | some u, some v => some (flagInfo ((Wrapped.order 16 l r u.marks v.marks).mark sp .flag)
            (max u.height v.height+1))
        | _, _ => pairBy enabled num ρ sp l r
      | .mk (.binary .lt l r) sp => pairBy enabled num ρ sp l r
      | .mk (.binary .and l r) sp => do
        let u ← operatorsBy num enabled pick n ρ l
        let v ← operatorsBy num enabled pick n ρ r
        let chain := u.flat.thenWrite v.marks
        return ⟨chain.mark sp .flag,chain,max u.height v.height+1⟩
      | _ => none

theorem operatorsBy_sound {num : Parse} (numbers : OperandSound num) {enabled} (sound : Sound pick) (bound : d ≤ 16)
    (ok : operatorsBy num enabled pick d ρ e = some a) :
    ∃ i, Formula ρ e a.marks a.flat a.height i ∧ i ≤ d := by
  induction d generalizing e a with
  | zero => contradiction
  | succ d ih =>
    simp only [operatorsBy] at ok
    split at ok
    · rename_i old
      cases ok
      obtain ⟨_,tree,small⟩ := Sorted.logicAt_sound (fun _ => bound) old
      exact ⟨_,.prior tree,small⟩
    have down : d ≤ 16 := by omega
    split at ok <;> try contradiction
    · split at ok <;> try contradiction
      cases ok
      exact ⟨1,.block _ _ (scan_sound sound (by assumption)),by omega⟩
    · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at ok
      obtain ⟨_,sub,rfl⟩ := ok
      obtain ⟨_,tree,small⟩ := ih down sub
      exact ⟨_,.neg _ tree,Nat.succ_le_succ small⟩
    · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at ok
      obtain ⟨_,sub,rfl⟩ := ok
      obtain ⟨_,tree,small⟩ := ih down sub
      exact ⟨_,.group _ _ tree,Nat.succ_le_succ small⟩
    · split at ok
      · rename_i l r
        cases ok
        obtain ⟨_,left,il⟩ := ih down l
        obtain ⟨_,right,ir⟩ := ih down r
        exact ⟨_,.equal _ left right,Nat.succ_le_succ (Nat.max_le.mpr ⟨il,ir⟩)⟩
      · exact ⟨1,pairBy_sound numbers (.inr rfl) ok,by omega⟩
    · exact ⟨1,pairBy_sound numbers (.inl rfl) ok,by omega⟩
    · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at ok
      obtain ⟨_,l,_,r,rfl⟩ := ok
      obtain ⟨_,left,il⟩ := ih down l
      obtain ⟨_,right,ir⟩ := ih down r
      exact ⟨_,.conj _ left right,Nat.succ_le_succ (Nat.max_le.mpr ⟨il,ir⟩)⟩

def operatorsWith (enabled : Bool) (pick : Picker) := operatorsBy (numberAt pick) enabled pick

theorem operatorsWith_sound {enabled} (sound : Sound pick) (bound : d ≤ 16)
    (ok : operatorsWith enabled pick d ρ e = some a) :
    ∃ i, Formula ρ e a.marks a.flat a.height i ∧ i ≤ d :=
  operatorsBy_sound (num := numberAt pick) (numberAt_sound sound) sound bound ok

def operators := operatorsWith false

theorem operators_sound (sound : Sound pick) (bound : d ≤ 16)
    (ok : operators pick d ρ e = some a) :
    ∃ i, Formula ρ e a.marks a.flat a.height i ∧ i ≤ d :=
  operatorsWith_sound sound bound ok

/-- Each further transition from a Boolean formula into a block
decrements the layer count. Sibling bindings use the same allowance. -/
def formulaPick : Nat → Picker
  | 0 => nestedPick 16
  | n+1 => fun ρ e =>
    match nestedPick 16 ρ e with
    | some pair => some pair
    | none => (operators (formulaPick n) 16 ρ e).map (Prod.mk .flag)

theorem formula_sound (s : Schema) (h : Header) (n : Nat) : Sound (formulaPick n) := by
  induction n with
  | zero => exact nested_sound s h 16
  | succ n ih =>
    intro ρ e k a ok
    simp only [formulaPick] at ok
    split at ok
    · cases ok
      exact nested_sound s h 16 (by assumption)
    · obtain ⟨_,hit,eq⟩ := Option.map_eq_some_iff.mp ok
      cases eq
      obtain ⟨_,tree,small⟩ := operators_sound ih (by decide) hit
      exact tree.value small

/-- Use the same block recursion for integer operands and Boolean
subformulas, bounding transitions independently of prefix length. -/
def pickWith (numbers : Picker → Parse) : Nat → Picker
  | 0 => formulaPick 16
  | n+1 => fun ρ e =>
    match formulaPick 16 ρ e with
    | some pair => some pair
    | none => (operatorsBy (numbers (pickWith numbers n)) true (pickWith numbers n) 16 ρ e).map (Prod.mk .flag)

theorem pickWith_sound {numbers : Picker → Parse}
    (numeric : ∀ {pick}, Sound pick → OperandSound (numbers pick))
    (s : Schema) (h : Header) (n : Nat) : Sound (pickWith numbers n) := by
  induction n with
  | zero => exact formula_sound s h 16
  | succ n ih =>
    intro ρ e k a ok
    simp only [pickWith] at ok
    split at ok
    · cases ok
      exact formula_sound s h 16 (by assumption)
    · obtain ⟨_,hit,eq⟩ := Option.map_eq_some_iff.mp ok
      cases eq
      obtain ⟨_,tree,small⟩ := operatorsBy_sound (numeric ih) ih (by decide) hit
      exact tree.value small

def comparisonPick := pickWith numberAt

theorem comparison_sound (s : Schema) (h : Header) (n : Nat) : Sound (comparisonPick n) :=
  pickWith_sound (numbers := numberAt) (fun good => numberAt_sound good) s h n

def arithmeticPick := pickWith (fun pick => arithmetic pick 15)

theorem arithmeticPick_sound (s : Schema) (h : Header) (n : Nat) : Sound (arithmeticPick n) :=
  pickWith_sound (numbers := fun pick => arithmetic pick 15)
    (fun {_} good {_ _ _} ok => arithmetic_operand (arithmetic_sound good (by decide) ok)) s h n

/-- The same incoming environment serves both initializer sorts.
Scan a nonempty block once, returning its actual sort to the caller.
Only nested blocks spend layers, never sibling statements. -/
def typedPick : Nat → Picker
  | 0 => formulaPick 16
  | n+1 => fun ρ e =>
    match e with
    | .mk (.block (.mk (b :: ss) tail _)) sp => do
      let (k,a) ← scan (typedPick n) ρ (b :: ss) tail
      return (k,enclose k sp a)
    | _ =>
      match operatorsBy (arithmetic (typedPick n) 15) true (typedPick n) 16 ρ e with
      | some a => some (.flag,a)
      | none => (arithmetic (typedPick n) 16 ρ e).map (Prod.mk .num)

/-- Initializers use the full arithmetic depth. A comparison reserves
one level for the context probe. Both reuse the same arithmetic tree. -/
theorem typedPick_sound (s : Schema) (h : Header) (n : Nat) : Sound (typedPick n) := by
  induction n with
  | zero => exact formula_sound s h 16
  | succ n ih =>
    intro ρ e k a ok
    simp only [typedPick] at ok
    split at ok
    · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at ok
      obtain ⟨⟨_,_⟩,run,eq⟩ := ok
      cases eq
      exact (scan_sound ih run).block
    split at ok
    · rename_i hit
      cases ok
      have nums : OperandSound (arithmetic (typedPick n) 15) :=
        fun run => arithmetic_operand (arithmetic_sound ih (by decide) run)
      obtain ⟨_,tree,small⟩ := operatorsBy_sound nums ih (by decide) hit
      exact tree.value small
    · obtain ⟨_,hit,eq⟩ := Option.map_eq_some_iff.mp ok
      cases eq
      exact arithmetic_value (arithmetic_sound ih (by decide) hit)

end Pipeline.Surface.Tr.Fragment.Annotated
