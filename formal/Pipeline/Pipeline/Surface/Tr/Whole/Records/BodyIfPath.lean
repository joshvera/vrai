import Pipeline.Surface.Tr.Whole.Records.BodyIfSlots

/-! F0019, #440. Connect scanner visits to the checker's flattened
branches. A final empty block leads straight to its recorded tail. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open BodyLimits (ScanCx Problem)

namespace Conditions
variable {i j n k : Nat} {p : Problem} {c : ScanCx} {e : Expr}
    {kind : ExprKind} {s : Span} {leaf child : Child}

inductive Form : ExprKind → Prop where
  | block : Form (.block b)
  | branch : Form (.if_ x b (some y))

private theorem next (form : Form kind) (path : ChildPath i (.job c n (.value (.mk kind s))) j leaf)
    (gap : Frontier p j leaf) :
    ∃ k child, i = k+1 ∧ BranchChild c (valueBudget c n s) kind child ∧ ChildPath k child j leaf := by
  cases path with
  | here =>
    cases gap with
    | missing _ _ why => cases why <;> cases form
    | emptyType =>
      rename_i lit _ _ _
      cases lit with
      | values shape => cases shape <;> cases form
      | pairs => cases form
    | path other | compound other | nonValue other => cases other <;> cases form
    | record => cases form
  | down edge rest =>
    cases edge with
    | branch h => exact ⟨_,_,rfl,h,rest⟩
    | compound other | path other | operand other => cases other <;> cases form
    | entry =>
      rename_i lit _
      cases lit with
      | values shape => cases shape <;> cases form
      | pairs => cases form
    | member | record => cases form

private theorem peeled {t pos}
    (path : ChildPath i (.job c n (.value (.mk (.block (.mk [] t pos)) s))) j leaf)
    (gap : Frontier p j leaf) :
    ∃ k f, k < i ∧ ChildPath k (.job c f (.value t)) j leaf := by
  obtain ⟨_,_,rfl,step,rest⟩ := next .block path gap
  cases step
  generalize valueBudget c n s = fuel at rest
  generalize eq : ([] : List Stmt) = ss at rest
  cases rest with
  | here =>
    cases gap with
    | statement => simp at eq
  | down edge tail =>
    cases edge with
    | tail => exact ⟨_,_,by omega,tail⟩
    | statement => simp at eq

inductive Endpoint (value : Expr → Prop) (blocks : Block → Prop)
    (c : ScanCx) (j : Nat) (leaf : Child) : Nat → Prop where
  | value {e : Expr} {n k : Nat} (ok : value e)
      (path : ChildPath k (.job c n (.value e)) j leaf) : Endpoint value blocks c j leaf k
  | block {b : Block} {n k : Nat} (ok : blocks b)
      (path : ChildPath k (.job c n (.block false b)) j leaf) : Endpoint value blocks c j leaf k

theorem Covered.follow {value : Expr → Prop} {blocks : Block → Prop} (cov : Covered value blocks e)
    (path : ChildPath i (.job c n (.value e)) j leaf) (gap : Frontier p j leaf) :
    ∃ k, k ≤ i ∧ (∀ x t y, e.k = .if_ x t (some y) → k < i) ∧ Endpoint value blocks c j leaf k := by
  induction cov generalizing i n with
  | @last e final ok =>
    obtain ⟨kind,s⟩ := e
    unfold finish at ok
    simp only [_root_.Surface.Expr.k] at ok
    split at ok
    · obtain ⟨_,_,lt,rest⟩ := peeled path gap
      exact ⟨_,Nat.le_of_lt lt,fun _ _ _ _ => lt,.value ok rest⟩
    · exact ⟨_,Nat.le_refl _,fun x t y eq => False.elim (final x t (some y) eq),.value ok path⟩
  | more test yes no ih =>
    obtain ⟨_,_,rfl,step,rest⟩ := next .branch path gap
    cases step with
    | test =>
      obtain ⟨_,tail⟩ := Operand.expected rest gap
      exact ⟨_,Nat.le_succ _,fun _ _ _ _ => Nat.lt_succ_self _,.value test tail⟩
    | yes => exact ⟨_,Nat.le_succ _,fun _ _ _ _ => Nat.lt_succ_self _,.block yes rest⟩
    | no =>
      obtain ⟨_,tail⟩ := Operand.expected rest gap
      obtain ⟨_,le,_,out⟩ := ih tail
      exact ⟨_,le.step,fun _ _ _ _ => Nat.lt_succ_of_le le,out⟩

theorem Form.follow {value : Expr → Prop} {blocks : Block → Prop} (form : Form kind)
    (block : ∀ t, kind = .block t → blocks t)
    (branch : ∀ x t y, kind = .if_ x t (some y) → Covered value blocks (.mk (.if_ x t (some y)) s))
    (path : ChildPath i (.job c n (.value (.mk kind s))) j leaf) (gap : Frontier p j leaf) :
    ∃ k, k < i ∧ Endpoint value blocks c j leaf k := by
  cases form with
  | block =>
    obtain ⟨_,_,rfl,step,rest⟩ := next .block path gap
    cases step
    exact ⟨_,Nat.lt_succ_self _,.block (block _ rfl) rest⟩
  | branch =>
    obtain ⟨_,_,lt,hit⟩ := (branch _ _ _ rfl).follow path gap
    exact ⟨_,lt _ _ _ rfl,hit⟩

theorem reduce (form : Form kind) (ok : ValueRecording c (.mk kind s))
    (path : ChildPath i (.job c n (.value (.mk kind s))) j leaf) (gap : Frontier p j leaf) :
    ∃ k, k < i ∧ Endpoint (ValueRecording c) (BlockRecording c) c j leaf k := by
  apply form.follow _ _ path gap
  · rintro t rfl; exact block ok
  · rintro x t y rfl; exact covered ok

end Conditions

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
