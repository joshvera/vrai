import Pipeline.Surface.Tr.Whole.Records.BodySlotTactic

namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.Slots
open _root_.Surface
open _root_.Surface.Check (St M)
variable {ρ : SlotRole}
variable {k : FocusFor ρ}

set_option maxHeartbeats 1500000

theorem Safe.unit : Safe k (Check.unit) := by
  intro s hs a t r
  cases r
  refine ⟨hs,?_⟩
  have h := hs.files s.cur
  rw [hs.cur] at h ⊢
  exact h

/-- Recover the unit and source span of a new name in either table. -/
theorem noteSiteAt {s t : St} {sp r owner site}
    (run : (Check.noteRes sp r).run s = .ok ((),t))
    (empty : Pass.resolution s owner site = none)
    (present : Pass.resolution t owner site ≠ none) :
    (Mode.ofState s).owner = owner ∧ site = (s.cur,sp.lo,sp.hi) := by
  cases owner with
  | some key =>
    obtain ⟨mode,loc,_⟩ := noteSite (key := key) (site := site) run empty present
    exact ⟨mode,loc⟩
  | none =>
    simp only [Check.noteRes,StateT.run_bind,StateT.run_get,pure_bind] at run
    split at run
    · cases run; contradiction
    split at run
    · split at run <;> cases run <;> exact (present empty).elim
    rename_i off
    cases run
    refine ⟨by simp [Mode.owner,Mode.ofState,off],?_⟩
    apply Classical.byContradiction
    intro diff
    apply present
    simpa [Pass.resolution,Ne.symm diff] using empty

theorem Protected.note {a b s t} (h : State k s) (clear : k.named a)
    (run : (Check.noteRes a b).run s = .ok ((),t)) : Protected ρ k.key t := by
  cases ρ
  case pattern =>
    simp only [Check.noteRes,StateT.run_bind,StateT.run_get,pure_bind] at run
    repeat' first | split at run | solve | cases run; exact h.protectedSite
  · simp only [Check.noteRes,StateT.run_bind,StateT.run_get,pure_bind] at run
    repeat' first | split at run | solve | cases run; exact h.protectedSite
  · apply Classical.byContradiction
    intro present
    obtain ⟨owner,site⟩ := noteSiteAt (owner := k.key.owner)
      (site := (k.key.unit,k.key.span.lo,k.key.span.hi)) run h.protectedSite present
    obtain ⟨unit,lo,hi⟩ := (Prod.mk.inj site).imp_right Prod.mk.inj
    rw [h.mode] at owner
    have away : k.live → a ≠ k.key.span := clear
    exact away ⟨h.cur.symm.trans unit.symm,owner⟩
      (congr (congrArg Span.mk lo.symm) hi.symm)

theorem Safe.noteRes a b (clear : k.named a) : Safe k (Check.noteRes a b) := by
  intro s h v t run
  cases v
  have held := Protected.note h clear run
  have saved := h.vacant.note h.outside h.mode run
  simp only [Check.noteRes,StateT.run_bind,StateT.run_get,pure_bind] at run
  repeat' first | split at run | solve |
    cases run
    exact ⟨⟨⟨h.names,h.consts,h.structs,h.types,h.impls,h.builtin,h.model,h.specs,h.calls,h.files⟩,
      h.mode,held,h.outside,saved⟩,trivial⟩

theorem Protected.pattern {a b s t} (h : State k s) (clear : k.marked a)
    (run : (Check.notePat a b).run s = .ok ((),t)) : Protected ρ k.key t := by
  simp only [Check.notePat,StateT.run_bind,StateT.run_get,pure_bind] at run
  split at run
  · cases run; exact h.protectedSite
  split at run
  · rename_i active
    split at run
    · rename_i name within
      cases run
      cases ρ
      · exact h.protectedSite
      · exact h.protectedSite
      intro key own
      have away : (name,s.cur,a.lo,a.hi) ≠ (key,k.key.unit,k.key.span.lo,k.key.span.hi) := by
        intro eq
        obtain ⟨rfl,cur,lo,hi⟩ := (Prod.mk.inj eq).imp_right fun h =>
          (Prod.mk.inj h).imp_right Prod.mk.inj
        have live : k.live := by
          rw [FocusFor.live,← h.mode]
          exact ⟨cur,by simp [Mode.owner,Mode.ofState,active,within,own]⟩
        exact clear live (congr (congrArg Span.mk lo) hi)
      simpa [Std.HashMap.getElem?_insertIfNew,away] using h.protectedSite key own
    cases run; exact h.protectedSite
  cases run; exact h.protectedSite

theorem Safe.notePat a b (clear : k.marked a) : Safe k (Check.notePat a b) := by
  intro s h v t run
  cases v
  have held := Protected.pattern h clear run
  have saved := h.vacant.pattern h.outside h.mode run
  simp only [Check.notePat,StateT.run_bind,StateT.run_get,pure_bind] at run
  repeat' first | split at run | solve |
    cases run
    exact ⟨⟨⟨h.names,h.consts,h.structs,h.types,h.impls,h.builtin,h.model,h.specs,h.calls,h.files⟩,
      h.mode,held,h.outside,saved⟩,trivial⟩

theorem Safe.notePatOther {names : Bool} {k : FocusAt names} a b : Safe k (Check.notePat a b) :=
  Safe.notePat a b FocusFor.markedOther

theorem Safe.q a : Safe k (Check.q a) := by
  unfold Check.q
  checker_slots

theorem Safe.scopedPath a : Safe k (Check.scopedPath a) := by
  unfold Check.scopedPath
  checker_slots

theorem Safe.qualify a : Safe k (Check.qualify a) := by
  unfold Check.qualify
  checker_slots

theorem Safe.defOf a : Safe k (Check.defOf a) := by
  unfold Check.defOf
  checker_slots

theorem Safe.showTy (t : Check.Ty) : Safe k (Check.showTy t) := by
  induction t using Check.showTy.induct generalizing k <;> rw [Check.showTy]
  all_goals checker_slots

theorem Safe.showQ a : Safe k (Check.showQ a) := by
  unfold Check.showQ
  checker_slots

theorem Safe.scalarType? a : Safe k (Check.scalarType? a) := by
  unfold Check.scalarType?
  checker_slots

theorem Safe.bvWant a b c : Safe k (Check.bvWant a b c) := by
  unfold Check.bvWant
  checker_slots

theorem Safe.structFields a : Safe k (Check.structFields a) := by
  unfold Check.structFields
  checker_slots

theorem Safe.variantCtors a : Safe k (Check.variantCtors a) := by
  unfold Check.variantCtors
  checker_slots

theorem Safe.defName? a : Safe k (Check.defName? a) := by
  unfold Check.defName?
  checker_slots

theorem Safe.expectTy a b c : Safe k (Check.expectTy a b c) := by
  unfold Check.expectTy
  checker_slots

theorem Safe.bind a b c : Safe k (Check.bind a b c) := by
  unfold Check.bind
  checker_slots

theorem Safe.lookup a : Safe k (Check.lookup a) := by
  unfold Check.lookup
  checker_slots

theorem Safe.enter : Safe k (Check.enter) := by
  unfold Check.enter
  checker_slots

theorem Safe.leave : Safe k (Check.leave) := by
  unfold Check.leave
  checker_slots

theorem Safe.addRef a : Safe k (Check.addRef a) := by
  unfold Check.addRef
  checker_slots

theorem Safe.addStep a : Safe k (Check.addStep a) := by
  unfold Check.addStep
  checker_slots

theorem Safe.text (d : Nat) (e : Expr) : Safe k (Check.boundText.text d e) := by
  induction d, e using Check.boundText.text.induct generalizing k <;>
    first | (rw [Check.boundText.text]; checker_slots; done)
          | (simp only [Check.boundText.text]; checker_slots)

theorem Safe.boundText a b : Safe k (Check.boundText a b) := by
  unfold Check.boundText
  repeat' split
  all_goals checker_slots

theorem Safe.scope {α} [Support α] {f : M α}
    (run : Safe k f) : Safe k (Check.scope f) := by
  unfold Check.scope
  checker_slots

theorem Safe.withBody {α} [Support α] {x} {f : M α}
    (run : Safe k f) : Safe k (Check.withBody x f) := by
  unfold Check.withBody
  checker_slots

theorem Safe.withSubst {α} [Support α] {x} {f : M α}
    (run : Safe k f) : Safe k (Check.withSubst x f) := by
  unfold Check.withSubst
  checker_slots

theorem Safe.withSelfTy {α} [Support α] {x} {f : M α}
    (run : Safe k f) : Safe k (Check.withSelfTy x f) := by
  unfold Check.withSelfTy
  checker_slots

theorem Safe.collect {f : M Unit}
    (run : Safe k f) : Safe k (Check.collect f) := by
  unfold Check.collect
  checker_slots

theorem Safe.go (t : Check.Ty) (xs : List Nat) (n : Nat) : Safe k (Check.finite.go t xs n) := by
  induction n generalizing t xs k <;> rw [Check.finite.go.eq_def] <;> dsimp only <;> checker_slots

theorem Safe.finite a : Safe k (Check.finite a) := by
  unfold Check.finite
  checker_slots

theorem Safe.methodKey a b c : Safe k (Check.methodKey a b c) := by
  unfold Check.methodKey
  checker_slots

theorem Safe.structPattern a b c d e f : Safe k (Check.structPattern a b c d e f) := by
  unfold Check.structPattern
  checker_slots

theorem Safe.resultTy a b : Safe k (Check.resultTy a b) := by
  unfold Check.resultTy
  checker_slots

theorem Safe.resultParts a : Safe k (Check.resultParts a) := by
  unfold Check.resultParts
  checker_slots

theorem Safe.discard {α : Type} [Support α] {f : M α} (h : Safe k f) :
    Safe k (discard f) := seq h (fun _ _ => ret trivial)

theorem Safe.heads a : Safe k (Check.heads a) := by
  intro s hs v t run
  cases a <;> unfold Check.heads at run <;> simp only [Check.structFields,Check.variantCtors,Check.defOf,
    StateT.run_bind,StateT.run_get,pure_bind,StateT.run_pure] at run
  all_goals repeat' first | (cases run; exact ⟨hs,allOpt fun _ => allList fun _ => trivial⟩) | split at run | simp only [StateT.run_bind,StateT.run_get,pure_bind,StateT.run_pure] at run

theorem Safe.uncoveredAt (n : Nat) ts rows : Safe k (Check.uncoveredAt n ts rows) := by
  induction n generalizing ts rows k <;> rw [Check.uncoveredAt.eq_def] <;> dsimp only <;> checker_slots

theorem Safe.uncovered xs ys : Safe k (Check.uncovered xs ys) := by
  unfold Check.uncovered
  checker_slots

theorem Safe.missing a b : Safe k (Check.missing a b) := by
  unfold Check.missing
  checker_slots

theorem Safe.exhaustive a b c : Safe k (Check.exhaustive a b c) := by
  unfold Check.exhaustive
  checker_slots

theorem Safe.usedCtor a : Safe k (Check.usedCtor a) := by
  unfold Check.usedCtor
  checker_slots

theorem Safe.usedCtorPath a : Safe k (Check.usedCtorPath a) := by
  unfold Check.usedCtorPath
  checker_slots

theorem Safe.needsContextAt (n : Nat) e : Safe k (Check.needsContextAt n e) := by
  induction n generalizing e k <;> rw [Check.needsContextAt.eq_def] <;> dsimp only <;> checker_slots

theorem Safe.needsContext a : Safe k (Check.needsContext a) := by
  unfold Check.needsContext
  checker_slots

theorem Safe.positional a (_a : Good k a) : Safe k (Check.positional a) := by
  unfold Check.positional
  checker_slots

theorem Safe.derivedField a b : Safe k (Check.derivedField a b) := by
  unfold Check.derivedField
  checker_slots

theorem Safe.pairCheckedV a b c : Safe k (Check.pairCheckedV a b c) := by
  unfold Check.pairCheckedV
  checker_slots

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.Slots
