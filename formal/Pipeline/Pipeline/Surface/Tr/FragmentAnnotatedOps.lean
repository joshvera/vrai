import Pipeline.Surface.Tr.FragmentAnnotatedFormula

/-! # Experimental F0019 / #248, inspect Boolean formulas with annotated leaves -/

namespace Pipeline.Surface.Tr.Fragment.Annotated
open _root_.Surface Mixed LocalTail
open Series (Info Parse)
open Sorted (bindings flagInfo)
open DualTail (Context empty)

variable {ρ : Context} {d : Nat} {e : SExpr} {a : Info} {pick : Picker}

/-- The operator depth bounds probes, independently of the statement
walk. An existing formula is consumed whole, including its flat writes. -/
def operators (pick : Picker) : Nat → Parse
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
        let u ← operators pick n ρ t
        return flagInfo (u.marks.mark sp .flag) (u.height+1)
      | .mk (.binary .eq l r) sp => do
        let u ← operators pick n ρ l
        let v ← operators pick n ρ r
        return flagInfo ((Wrapped.order 16 l r u.marks v.marks).mark sp .flag)
          (max u.height v.height+1)
      | .mk (.binary .and l r) sp => do
        let u ← operators pick n ρ l
        let v ← operators pick n ρ r
        let chain := u.flat.thenWrite v.marks
        return ⟨chain.mark sp .flag,chain,max u.height v.height+1⟩
      | _ => none

theorem operators_sound (sound : Sound pick) (bound : d ≤ 16)
    (ok : operators pick d ρ e = some a) :
    ∃ i, Formula ρ e a.marks a.flat a.height i ∧ i ≤ d := by
  induction d generalizing e a with
  | zero => contradiction
  | succ d ih =>
    simp only [operators] at ok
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
    · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at ok
      obtain ⟨_,l,_,r,rfl⟩ := ok
      obtain ⟨_,left,il⟩ := ih down l
      obtain ⟨_,right,ir⟩ := ih down r
      exact ⟨_,.equal _ left right,Nat.succ_le_succ (Nat.max_le.mpr ⟨il,ir⟩)⟩
    · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at ok
      obtain ⟨_,l,_,r,rfl⟩ := ok
      obtain ⟨_,left,il⟩ := ih down l
      obtain ⟨_,right,ir⟩ := ih down r
      exact ⟨_,.conj _ left right,Nat.succ_le_succ (Nat.max_le.mpr ⟨il,ir⟩)⟩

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

end Pipeline.Surface.Tr.Fragment.Annotated
