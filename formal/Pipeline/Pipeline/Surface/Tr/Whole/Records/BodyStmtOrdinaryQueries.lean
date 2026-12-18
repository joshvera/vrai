import Pipeline.Surface.Tr.Whole.Records.BodyStmtOrdinaryTactic

namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Ordinary
open _root_.Surface
open BodyHistory (bindRun bindResult okBind)
open BodyHistory.Slots (Mode)
open _root_.Surface.Check (St M)
variable {k : Focus}

set_option maxHeartbeats 1500000

theorem Safe.unit : Safe k (Check.unit) := by
  intro s hs a t r
  cases r
  refine ⟨hs,?_⟩
  have h := hs.files s.cur
  rw [hs.cur] at h ⊢
  exact h

private theorem record {a b} (off : b = Check.Res.fn k.key.fn → k.clear a) :
    Safe k (Check.noteRes a b) := by
  intro s h x t run
  cases x
  have safe : k.key.stored t := by
    intro watch hit
    apply note run _ ⟨h.stored watch,hit⟩
    intro live tag
    apply off tag
    refine ⟨by simp [watch],?_⟩
    change k.mode.cur = _ ∧ k.mode.owner = _
    rw [← h.mode]
    exact ⟨live.2,live.1⟩
  unfold Check.noteRes at run
  obtain ⟨_,_,read,run⟩ := bindRun run
  cases read
  repeat' first
    | solve | cases run; exact ⟨⟨⟨h.names,h.consts,h.structs,h.types,h.impls,h.builtin,
        h.model,h.specs,h.calls,h.files⟩,h.mode,safe⟩,trivial⟩
    | split at run

theorem Safe.noteRes a b (off : k.clear a) : Safe k (Check.noteRes a (.fn b)) :=
  record fun _ => off

theorem Safe.noteOther a b (off : b ≠ Check.Res.fn k.key.fn) : Safe k (Check.noteRes a b) :=
  record fun h => (off h).elim

theorem Safe.notePat a b : Safe k (Check.notePat a b) := by
  unfold Check.notePat
  ordinary_writes

theorem Safe.q a : Safe k (Check.q a) := by
  unfold Check.q
  ordinary_writes

theorem Safe.scopedPath a : Safe k (Check.scopedPath a) := by
  unfold Check.scopedPath
  ordinary_writes

theorem Safe.qualify a : Safe k (Check.qualify a) := by
  unfold Check.qualify
  ordinary_writes

theorem Safe.defOf a : Safe k (Check.defOf a) := by
  unfold Check.defOf
  ordinary_writes

theorem Safe.showTy (t : Check.Ty) : Safe k (Check.showTy t) := by
  induction t using Check.showTy.induct generalizing k <;> rw [Check.showTy]
  all_goals ordinary_writes

theorem Safe.showQ a : Safe k (Check.showQ a) := by
  unfold Check.showQ
  ordinary_writes

theorem Safe.scalarType? a : Safe k (Check.scalarType? a) := by
  unfold Check.scalarType?
  ordinary_writes

theorem Safe.bvWant a b c : Safe k (Check.bvWant a b c) := by
  unfold Check.bvWant
  ordinary_writes

theorem Safe.structFields a : Safe k (Check.structFields a) := by
  unfold Check.structFields
  ordinary_writes

theorem Safe.variantCtors a : Safe k (Check.variantCtors a) := by
  unfold Check.variantCtors
  ordinary_writes

theorem Safe.defName? a : Safe k (Check.defName? a) := by
  unfold Check.defName?
  ordinary_writes

theorem Safe.expectTy a b c : Safe k (Check.expectTy a b c) := by
  unfold Check.expectTy
  ordinary_writes

theorem Safe.bind a b c : Safe k (Check.bind a b c) := by
  unfold Check.bind
  ordinary_writes

theorem Safe.lookup a : Safe k (Check.lookup a) := by
  unfold Check.lookup
  ordinary_writes

theorem Safe.enter : Safe k (Check.enter) := by
  unfold Check.enter
  ordinary_writes

theorem Safe.leave : Safe k (Check.leave) := by
  unfold Check.leave
  ordinary_writes

theorem Safe.addRef a : Safe k (Check.addRef a) := by
  unfold Check.addRef
  ordinary_writes

theorem Safe.addStep a : Safe k (Check.addStep a) := by
  unfold Check.addStep
  ordinary_writes

theorem Safe.text (d : Nat) (e : Expr) : Safe k (Check.boundText.text d e) := by
  induction d, e using Check.boundText.text.induct generalizing k <;>
    first | (rw [Check.boundText.text]; ordinary_writes; done)
          | (simp only [Check.boundText.text]; ordinary_writes)

theorem Safe.boundText a b : Safe k (Check.boundText a b) := by
  unfold Check.boundText
  ordinary_writes

theorem Safe.scope {α} [Support α] {f : M α}
    (run : Safe k f) : Safe k (Check.scope f) := by
  unfold Check.scope
  ordinary_writes

theorem Safe.withBody {α} [Support α] {x} {f : M α}
    (run : Safe k f) : Safe k (Check.withBody x f) := by
  unfold Check.withBody
  ordinary_writes

theorem Safe.withSubst {α} [Support α] {x} {f : M α}
    (run : Safe k f) : Safe k (Check.withSubst x f) := by
  unfold Check.withSubst
  ordinary_writes

theorem Safe.withSelfTy {α} [Support α] {x} {f : M α}
    (run : Safe k f) : Safe k (Check.withSelfTy x f) := by
  unfold Check.withSelfTy
  ordinary_writes

theorem Safe.collect {f : M Unit}
    (run : Safe k f) : Safe k (Check.collect f) := by
  unfold Check.collect
  ordinary_writes

theorem Safe.go (t : Check.Ty) (xs : List Nat) (n : Nat) : Safe k (Check.finite.go t xs n) := by
  induction n generalizing t xs k <;> rw [Check.finite.go.eq_def] <;> dsimp only <;> ordinary_writes

theorem Safe.finite a : Safe k (Check.finite a) := by
  unfold Check.finite
  ordinary_writes

theorem Safe.methodKey a b c : Safe k (Check.methodKey a b c) := by
  unfold Check.methodKey
  ordinary_writes

theorem Safe.structPattern a b c d e f : Safe k (Check.structPattern a b c d e f) := by
  unfold Check.structPattern
  ordinary_writes

theorem Safe.resultTy a b : Safe k (Check.resultTy a b) := by
  unfold Check.resultTy
  ordinary_writes

theorem Safe.resultParts a : Safe k (Check.resultParts a) := by
  unfold Check.resultParts
  ordinary_writes

theorem Safe.discard {α : Type} [Support α] {f : M α} (h : Safe k f) :
    Safe k (discard f) := seq h (fun _ _ => ret trivial)

theorem Safe.heads a : Safe k (Check.heads a) := by
  intro s hs v t run
  cases a <;> unfold Check.heads at run <;> simp only [Check.structFields,Check.variantCtors,Check.defOf,
    StateT.run_bind,StateT.run_get,pure_bind,StateT.run_pure] at run
  all_goals repeat' first | (cases run; exact ⟨hs,allOpt fun _ => allList fun _ => trivial⟩) | split at run | simp only [StateT.run_bind,StateT.run_get,pure_bind,StateT.run_pure] at run

theorem Safe.uncoveredAt (n : Nat) ts rows : Safe k (Check.uncoveredAt n ts rows) := by
  induction n generalizing ts rows k <;> rw [Check.uncoveredAt.eq_def] <;> dsimp only <;> ordinary_writes

theorem Safe.uncovered xs ys : Safe k (Check.uncovered xs ys) := by
  unfold Check.uncovered
  ordinary_writes

theorem Safe.missing a b : Safe k (Check.missing a b) := by
  unfold Check.missing
  ordinary_writes

theorem Safe.exhaustive a b c : Safe k (Check.exhaustive a b c) := by
  unfold Check.exhaustive
  ordinary_writes

theorem Safe.usedCtor a : Safe k (Check.usedCtor a) := by
  unfold Check.usedCtor
  ordinary_writes

theorem Safe.usedCtorPath a : Safe k (Check.usedCtorPath a) := by
  unfold Check.usedCtorPath
  ordinary_writes

theorem Safe.needsContextAt (n : Nat) e : Safe k (Check.needsContextAt n e) := by
  induction n generalizing e k <;> rw [Check.needsContextAt.eq_def] <;> dsimp only <;> ordinary_writes

theorem Safe.needsContext a : Safe k (Check.needsContext a) := by
  unfold Check.needsContext
  ordinary_writes

theorem Safe.positional a (_a : Good k a) : Safe k (Check.positional a) := by
  unfold Check.positional
  ordinary_writes

theorem Safe.derivedField a b : Safe k (Check.derivedField a b) := by
  unfold Check.derivedField
  ordinary_writes

theorem Safe.pairCheckedV a b c : Safe k (Check.pairCheckedV a b c) := by
  unfold Check.pairCheckedV
  ordinary_writes

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Ordinary
