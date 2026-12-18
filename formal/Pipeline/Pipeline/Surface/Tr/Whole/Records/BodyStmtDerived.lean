import Pipeline.Surface.Tr.Whole.Records.BodyStmtLog

/-! F0012, #440. A derived field is registered under its qualified
owner name. The pass appends rows without touching the owner index. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Log
open _root_.Surface
open _root_.Surface.Check (St M)
open BodyHistory

variable {s t : St} {α β : Type}

theorem forMembers {xs : List α} {init out : β} {step : α → β → M (ForInStep β)}
    {P : St → Prop} (run : (forIn xs init step).run s = .ok (out,t)) (start : P s)
    (h : ∀ x ∈ xs, ∀ b a r z, P a → (step x b).run a = .ok (r,z) → P z) : P t := by
  induction xs generalizing init s with
  | nil => rw [List.forIn_nil] at run; cases run; exact start
  | cons x xs ih =>
    rw [List.forIn_cons] at run
    obtain ⟨r,z,first,rest⟩ := bindRun run
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp h
    have mid := head _ _ _ _ start first
    cases r with
    | done => cases rest; exact mid
    | yield => exact ih rest mid tail

def RegisteredFields (s : St) : Prop :=
  ∀ owner field key ty, (owner,field,key,ty) ∈ s.derived →
    ∃ name, s.names.get? name = some (.def_ owner) ∧ key = s!"{name}::{field}"

private def Added (s t : St) : Prop :=
  t = {s with derived := t.derived} ∧ RegisteredFields t

private theorem Added.refl (h : RegisteredFields s) : Added s s := ⟨rfl,h⟩

private theorem Added.trans {z : St} (a : Added s t) (b : Added t z) : Added s z := by
  refine ⟨b.1.trans ?_,b.2⟩
  conv => lhs; rw [a.1]

private theorem Added.cur (h : Added s t) (u : Nat) :
    Added {s with cur := u} {t with cur := u} := by
  refine ⟨?_,h.2⟩
  conv => lhs; rw [h.1]

private theorem appendField {owner name field key ty} (h : Added s t)
    (hit : t.names.get? name = some (.def_ owner)) (eq : key = s!"{name}::{field}") :
    Added s {t with derived := t.derived ++ [(owner,field,key,ty)]} := by
  apply h.trans
  refine ⟨rfl,?_⟩
  intro o f k y mem
  rcases List.mem_append.mp mem with old | last
  · exact h.2 _ _ _ _ old
  · cases List.mem_singleton.mp last
    exact ⟨name,hit,eq⟩

set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

theorem declareFields (run : Check.declareDerived.run s = .ok ((),t))
    (h : RegisteredFields s) :
    t = {s with derived := t.derived} ∧ RegisteredFields t := by
  unfold Check.declareDerived at run
  rw [StateT.run_bind,StateT.run_get,pure_bind] at run
  obtain ⟨⟨⟩,_,loop,last⟩ := bindRun run
  cases last
  refine forMembers (P := Added s) loop (.refl h) ?_
  intro u _ _ a _ _ prior ok
  obtain ⟨⟨⟩,_,inside,done⟩ := bindRun ok
  cases done
  obtain ⟨z,body,rfl⟩ := Pass.inUnitEffect inside
  obtain ⟨_,_,unit,afterUnit⟩ := bindRun body
  cases unit
  obtain ⟨_,_,items,done⟩ := bindRun afterUnit
  cases done
  have localRows : Added {a with cur := u} z := by
    refine forMembers (P := Added {a with cur := u}) items (.refl prior.2) ?_
    intro item _ _ b _ _ old one
    cases item <;> dsimp only at one <;> try (cases one; exact old)
    case struct x _ =>
      split at one
      · cases one; exact old
      obtain ⟨_,_,get,rest⟩ := bindRun one
      cases get
      obtain ⟨_,_,qual,rest⟩ := bindRun rest
      cases qual
      split at rest
      · rename_i id hit
        obtain ⟨_,_,ds,done⟩ := bindRun rest
        cases done
        refine forMembers (P := Added {a with cur := u}) ds old ?_
        intro d _ _ c _ _ pre entry
        split at entry
        · contradiction
        obtain ⟨_,_,key,next⟩ := bindRun entry
        cases key
        obtain ⟨_,_,read,rest⟩ := bindRun next
        cases read
        split at rest
        · obtain ⟨_,_,put,last⟩ := bindRun rest
          cases put; cases last
          apply appendField pre
          · rw [pre.1]
            rw [old.1] at hit
            exact hit
          · rw [pre.1]
            change a.units[u]!.pre ++ (x.name.text ++ "::" ++ d.name.text) =
              a.units[u]!.pre ++ x.name.text ++ "::" ++ d.name.text
            simp only [String.append_assoc]
        · contradiction
      · cases rest; exact old
  exact prior.trans (localRows.cur a.cur)

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Log
