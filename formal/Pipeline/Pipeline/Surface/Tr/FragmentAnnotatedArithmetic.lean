import Pipeline.Surface.Tr.FragmentAnnotatedCompare

/-! # Experimental F0019 / #248, scoped arithmetic in comparison operands -/

namespace Pipeline.Surface.Tr.Fragment.Annotated
open _root_.Surface Mixed LocalTail Sequential
open Series (Info Parse combine)
open DualTail (Context)
open Sorted (bindings)

variable {ρ : Context} {e : SExpr} {a : Info} {d : Nat} {pick : Picker}

abbrev Arithmetic := Sorted.NumericIf PlainScope (fun cx => PlainScope cx.st ∧ cx.unit = 0)

/-- A nonempty block stops the context probe. The nested walk handles
the entire statement suffix. Its root can never be a flattened operator. -/
theorem Chain.arithmetic {b ss body sp} (line : Chain .num ρ (b :: ss) e a) :
    Arithmetic (d+1) ρ (.mk (.block (.mk (b :: ss) e body)) sp) (Series.enclose sp a) where
  size := line.block.size
  ranges loc := ⟨line.block.range loc,⟨by simp [Series.enclose],
    by simp [Series.enclose,Distinct]⟩,by simp [Series.enclose,LocalRange]⟩
  probeAt := by
    intro h st id depth seen enough
    cases depth <;> first | contradiction | exact ⟨rfl,rfl⟩
  runs loc := ⟨line.numBlock loc,fun _ bad => by contradiction⟩
  translate := by
    intro s h id Γ cx outer env scope plain scalar loc safe saved
    obtain seen | ⟨⟨_,bad⟩,_⟩ := saved
    · exact line.block.translate env scope.1 scope.2 plain scalar loc safe seen
    contradiction

/-- A binding uses direct marks at the root and needs no comparison
probe. Left subtrees can still consume their flattened marks. -/
theorem arithmetic_value (n : Arithmetic d ρ e a) : ScopedValue .num ρ e a where
  size := n.size
  range := fun loc => (n.ranges loc).1
  run := by
    intro p s h st id fuel want loc scope slots room ctx
    obtain ⟨_,_,run,_⟩ := (n.runs loc).1 slots scope room ctx
    exact ⟨_,_,run⟩
  translate := fun env scope unit plain scalar loc safe saved =>
    n.translate env ⟨scope,unit⟩ plain scalar loc safe (.inl saved)

/-- Direct comparison needs only the root mode of the arithmetic proof.
Nested left chains can still read the flattened mode during translation. -/
theorem arithmetic_operand (n : Arithmetic 15 ρ e a) : Operand ρ e a where
  value := arithmetic_value n
  input := ⟨n.probe (by decide),fun loc => (n.runs loc).1⟩

/-- Reuse an entire old numeric subtree on a hit. Otherwise descend
through arithmetic and groups. Only nonempty blocks call the picker. -/
def arithmetic (pick : Picker) : Nat → Parse
  | 0 => fun _ _ => none
  | d+1 => fun ρ e =>
    match bindings.number (d+1) ρ e with
    | some a => some a
    | none => match e with
      | .mk (.block (.mk (b :: ss) t _)) sp =>
        match scan pick ρ (b :: ss) t with
        | some (.num,a) => some (Series.enclose sp a)
        | _ => none
      | .mk (.block (.mk [] t _)) sp => (arithmetic pick d ρ t).map (Series.enclose sp)
      | .mk (.binary .add l r) sp => do
        return combine d .add sp l r (← arithmetic pick d ρ l) (← arithmetic pick d ρ r)
      | .mk (.binary .sub l r) sp => do
        return combine d .sub sp l r (← arithmetic pick d ρ l) (← arithmetic pick d ρ r)
      | _ => none

theorem arithmetic_sound (sound : Sound pick) (bound : d ≤ 16)
    (ok : arithmetic pick d ρ e = some a) : Arithmetic d ρ e a := by
  induction d generalizing e a with
  | zero => contradiction
  | succ d ih =>
    have down : d ≤ 16 := by omega
    rw [arithmetic] at ok
    dsimp only at ok
    split at ok
    · rename_i prior
      cases ok
      exact (Sorted.Initializers.number_sound (s := ⟨"",[],[]⟩) (h := (none,Witness.step "x"))
        bound prior).restrict _ _
    split at ok <;> try contradiction
    · split at ok <;> try contradiction
      cases ok
      exact (scan_sound sound (by assumption)).arithmetic
    · obtain ⟨_,hit,rfl⟩ := Option.map_eq_some_iff.mp ok
      exact (ih down hit).group (fun scope => ⟨scope.cur,scope.root,scope.subs,scope.structs,scope.types⟩)
    · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at ok
      obtain ⟨_,l,_,r,rfl⟩ := ok
      exact Sorted.NumericIf.pair scope_write _ (.inl rfl) down (ih down l) (ih down r)
    · simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at ok
      obtain ⟨_,l,_,r,rfl⟩ := ok
      exact Sorted.NumericIf.pair scope_write _ (.inr rfl) down (ih down l) (ih down r)

end Pipeline.Surface.Tr.Fragment.Annotated
