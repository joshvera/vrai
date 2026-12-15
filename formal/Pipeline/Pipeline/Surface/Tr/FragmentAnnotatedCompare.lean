import Pipeline.Surface.Tr.FragmentAnnotatedBlock

/-! # Experimental F0019 / #248, annotated integer comparison operands -/

namespace Pipeline.Surface.Tr.Fragment.Annotated
open _root_.Surface Mixed LocalTail Sequential
open Series (Info test Parse)
open DualTail (Context)
open Sorted (bindings)

variable {ρ : Context} {e l r : SExpr} {a u v : Info} {pick : Picker}

/-- The comparison consumer needs contextual checking, but reads
only the direct marks, even if the operand is an arithmetic tree. -/
structure Operand (ρ : Context) (e : SExpr) (a : Info) : Prop where
  value : ScopedValue .num ρ e a
  input : Sorted.ComparisonInput PlainScope ρ e a

def numberAt (pick : Picker) : Parse := fun ρ e =>
  match bindings.number 15 ρ e with
  | some a => some a
  | none => match e with
    | .mk (.block (.mk (b :: ss) t _)) sp =>
      match scan pick ρ (b :: ss) t with
      | some (.num,a) => some (enclose .num sp a)
      | _ => none
    | _ => none

theorem numberAt_sound (sound : Sound pick) (ok : numberAt pick ρ e = some a) :
    Operand ρ e a := by
  unfold numberAt at ok
  split at ok
  · rename_i hit
    cases ok
    have n := Sorted.operand15 hit
    exact ⟨.ofValue n.direct,n.input _⟩
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i hit
  cases ok
  have line := scan_sound sound hit
  exact ⟨line.block,⟨fun _ => ⟨rfl,rfl⟩,fun loc => line.numBlock loc⟩⟩

theorem compareValue {op : _root_.Surface.BinaryOp} (sp : Span) (kind : op = .lt ∨ op = .eq)
    (left : Operand ρ l u) (right : Operand ρ r v) :
    ScopedValue .flag ρ (.mk (.binary op l r) sp) (test sp l r u v) where
  size := by
    intro s m depth env want t run
    cases depth with
    | zero => contradiction
    | succ =>
      obtain ⟨_,_,_,_,a,b,_,eq,_⟩ := Operands.sizes_of run
      have i := left.value.size a
      have j := right.value.size b
      simp [test,eq,node]; omega
  range := by
    intro p loc
    obtain ⟨a,b⟩ := operands loc
    exact (Wrapped.fits_order (depth := 15) loc (left.value.range a) (right.value.range b) .flag).1
  run := fun loc scope slots fuel ctx =>
    ⟨none,none,(Sorted.compareAtIf scope_write kind left.input right.input loc slots scope fuel ctx).1⟩
  translate := by
    intro s h id Γ cx outer env scope unit plain scalar loc safe saved fuel depth
    obtain ⟨a,b⟩ := operands loc
    obtain ⟨hl,hr⟩ := Wrapped.seen_order saved.tail
    exact Sorted.translateComparison (u := u) (v := v) kind plain loc safe
      (left.value.translate env scope unit plain scalar a safe hl)
      (right.value.translate env scope unit plain scalar b safe hr) fuel depth

end Pipeline.Surface.Tr.Fragment.Annotated
