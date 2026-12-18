import Pipeline.Surface.Tr.Whole.Records.CheckerIndexTactic

namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.Index
open _root_.Surface
open _root_.Surface.Check (St M)
variable {k : Extent}

set_option maxHeartbeats 1500000

theorem Safe.unit : Safe k (Check.unit) := by
  unfold Check.unit
  checker_index

theorem Safe.noteRes a b : Safe k (Check.noteRes a b) := by
  intro s le valid v z run
  cases v
  have names := Pass.ResFrame.note run
  suffices frame : TypeTrail s z ∧ z.types = s.types ∧ z.boundExprs = s.boundExprs ∧
      z.boundNames = s.boundNames ∧ State (extent s) z by
    obtain ⟨trail,rows,keys,info,post⟩ := frame
    have grow := Extent.write rows keys info trail
    exact ⟨Extent.trans le grow,newer grow post,trivial⟩
  simp only [Check.noteRes,StateT.run_bind,StateT.run_get,pure_bind] at run
  repeat' first | split at run | cases run
  all_goals
    refine ⟨⟨KeepsSlots.ofTables keepSame keepSame,.refl _,names⟩,rfl,rfl,rfl,?_⟩
    checker_index

theorem Safe.notePat a b (_t : Good k b) : Safe k (Check.notePat a b) := by
  unfold Check.notePat
  checker_index

theorem Safe.q a : Safe k (Check.q a) := by
  unfold Check.q
  checker_index

theorem Safe.scopedPath a : Safe k (Check.scopedPath a) := by
  unfold Check.scopedPath
  checker_index

theorem Safe.qualify a : Safe k (Check.qualify a) := by
  unfold Check.qualify
  checker_index

theorem Safe.defOf a : Safe k (Check.defOf a) := by
  unfold Check.defOf
  checker_index

theorem Safe.showTy (t : Check.Ty) : Safe k (Check.showTy t) := by
  induction t using Check.showTy.induct generalizing k <;> rw [Check.showTy]
  all_goals checker_index

theorem Safe.showQ a : Safe k (Check.showQ a) := by
  unfold Check.showQ
  checker_index

theorem Safe.scalarType? a : Safe k (Check.scalarType? a) := by
  unfold Check.scalarType?
  checker_index

theorem Safe.bvWant a b c (_b : Good k b) : Safe k (Check.bvWant a b c) := by
  unfold Check.bvWant
  checker_index

theorem Safe.structFields a : Safe k (Check.structFields a) := by
  unfold Check.structFields
  checker_index

theorem Safe.variantCtors a (_a : Good k a) : Safe k (Check.variantCtors a) := by
  unfold Check.variantCtors
  checker_index

theorem Safe.defName? a : Safe k (Check.defName? a) := by
  unfold Check.defName?
  checker_index

theorem Safe.expectTy a b c : Safe k (Check.expectTy a b c) := by
  unfold Check.expectTy
  checker_index

theorem Safe.bind a b c (_b : Good k b) : Safe k (Check.bind a b c) := by
  unfold Check.bind
  checker_index

theorem Safe.lookup a : Safe k (Check.lookup a) := by
  unfold Check.lookup
  checker_index

theorem Safe.enter : Safe k (Check.enter) := by
  unfold Check.enter
  checker_index

theorem Safe.leave : Safe k (Check.leave) := by
  unfold Check.leave
  checker_index

theorem Safe.addRef a : Safe k (Check.addRef a) := by
  unfold Check.addRef
  checker_index

theorem Safe.addStep a : Safe k (Check.addStep a) := by
  unfold Check.addStep
  checker_index

theorem Safe.text (d : Nat) (e : Expr) : Safe k (Check.boundText.text d e) := by
  induction d, e using Check.boundText.text.induct generalizing k <;>
    first | (rw [Check.boundText.text]; checker_index; done)
          | (simp only [Check.boundText.text]; checker_index)

theorem Safe.boundText a b : Safe k (Check.boundText a b) := by
  unfold Check.boundText
  checker_index

theorem Safe.scope {α} [Bound α] {f : M α}
    (run : ∀ m, k ≤ m → Safe m f) : Safe k (Check.scope f) := by
  unfold Check.scope
  checker_index

theorem Safe.withBody {α} [Bound α] {x} {f : M α} (_ok : Good k x)
    (run : ∀ m, k ≤ m → Safe m f) : Safe k (Check.withBody x f) := by
  unfold Check.withBody
  checker_index

theorem Safe.withSubst {α} [Bound α] {x} {f : M α} (_ok : Good k x)
    (run : ∀ m, k ≤ m → Safe m f) : Safe k (Check.withSubst x f) := by
  unfold Check.withSubst
  checker_index

theorem Safe.withSelfTy {α} [Bound α] {x} {f : M α} (_ok : Good k x)
    (run : ∀ m, k ≤ m → Safe m f) : Safe k (Check.withSelfTy x f) := by
  unfold Check.withSelfTy
  checker_index

theorem Safe.inUnit {α} [Bound α] {u} {f : M α}
    (run : ∀ m, k ≤ m → Safe m f) : Safe k (Check.inUnit u f) := by
  unfold Check.inUnit
  checker_index

theorem Safe.inDeclaration {α} [Bound α] {u x} {f : M α} (_ok : Good k x)
    (run : ∀ m, k ≤ m → Safe m f) : Safe k (Check.inDeclaration u x f) := by
  unfold Check.inDeclaration
  checker_index

theorem Safe.collect {f : M Unit}
    (run : ∀ m, k ≤ m → Safe m f) : Safe k (Check.collect f) := by
  unfold Check.collect
  checker_index

theorem Safe.go (t : Check.Ty) (xs : List Nat) (n : Nat) : Safe k (Check.finite.go t xs n) := by
  induction n generalizing t xs k <;> rw [Check.finite.go.eq_def] <;> dsimp only <;> checker_index

theorem Safe.finite a : Safe k (Check.finite a) := by
  unfold Check.finite
  checker_index

theorem Safe.methodKey a b c : Safe k (Check.methodKey a b c) := by
  unfold Check.methodKey
  checker_index

theorem Safe.discard {α} [Bound α] {f : M α} (h : Safe k f) : Safe k (discard f) :=
  seq h (fun _ _ _ _ => ret trivial)

theorem Safe.structPattern a b c d e f (_b : Good k b) :
    Safe k (Check.structPattern a b c d e f) := by
  unfold Check.structPattern
  checker_index

theorem Safe.resultTy a b (va : Good k a) (vb : Good k b) : Safe k (Check.resultTy a b) := by
  unfold Check.resultTy
  apply read
  intro s small hs
  split
  · rename_i t found
    exact ret ((Good.lookup hs.monoTypes) t found)
  apply seq (Safe.showTy a)
  intro _ i hi _
  apply seq (Safe.showTy b)
  intro _ j hj _
  intro z hz valid v t run
  cases run
  simp only [extent,Array.size_push]
  have le := Extent.grow (extent z)
  have more := Extent.trans small (Extent.trans hi (Extent.trans hj (Extent.trans hz le)))
  have ok := Bound.more more va
  have err := Bound.more more vb
  have args := Good.makePair (a := "$Result") trivial (Good.cons ok (Good.cons err Good.nil))
  have fresh : Good (extent z).push (Check.Ty.def_ z.types.size) :=
    Nominal.single (Nat.lt_succ_self _)
  have old := newer le valid
  refine ⟨Extent.trans hz le,?_,fresh⟩
  exact ⟨Good.arrayPush old.types (Good.row (Good.makeVariants (Good.cons
    (Good.makeCtor (Good.cons (Good.makeField ok) Good.nil))
    (Good.cons (Good.makeCtor (Good.cons (Good.makeField err) Good.nil)) Good.nil)))),
    old.names,old.ctors,old.atoms,old.aliases,old.consts,old.callables,old.derived,old.body,
    old.self,old.subst,Good.cons (Good.makePair args fresh) old.monoTypes,
    Good.insert old.origin args,old.pending,old.homes.push,old.entries.rows .push,
      old.tyAt,old.monoTy,old.patTy,old.monoPat,old.owned,old.getters⟩

theorem Safe.heads a : Safe k (Check.heads a) := by
  intro s h hs v t run
  cases a <;> unfold Check.heads at run <;> simp only [Check.structFields,Check.variantCtors,Check.defOf,
    StateT.run_bind,StateT.run_get,pure_bind,StateT.run_pure] at run
  all_goals repeat' first | (cases run; exact ⟨h,hs,allOpt fun _ => allList fun _ => trivial⟩) | split at run | simp only [StateT.run_bind,StateT.run_get,pure_bind,StateT.run_pure] at run

theorem Safe.uncoveredAt (n : Nat) ts rows : Safe k (Check.uncoveredAt n ts rows) := by
  induction n generalizing ts rows k <;> rw [Check.uncoveredAt.eq_def] <;> dsimp only <;> checker_index

theorem Safe.uncovered xs ys : Safe k (Check.uncovered xs ys) := by
  unfold Check.uncovered
  checker_index

theorem Safe.missing a b : Safe k (Check.missing a b) := by
  unfold Check.missing
  checker_index

theorem Safe.exhaustive a b c : Safe k (Check.exhaustive a b c) := by
  unfold Check.exhaustive
  checker_index

theorem Safe.usedCtor a : Safe k (Check.usedCtor a) := by
  unfold Check.usedCtor
  checker_index

theorem Safe.usedCtorPath a : Safe k (Check.usedCtorPath a) := by
  unfold Check.usedCtorPath
  checker_index

theorem Safe.needsContextAt (n : Nat) e : Safe k (Check.needsContextAt n e) := by
  induction n generalizing e k <;> rw [Check.needsContextAt.eq_def] <;> dsimp only <;> checker_index

theorem Safe.needsContext a : Safe k (Check.needsContext a) := by
  unfold Check.needsContext
  checker_index

theorem Safe.positional a : Safe k (Check.positional a) := by
  unfold Check.positional
  checker_index

theorem Safe.derivedField a b : Safe k (Check.derivedField a b) := by
  unfold Check.derivedField
  checker_index

/-- A type write changes the observation part of the index. Move
both state and result to the new index once the update is proved. -/
theorem afterTypeWrite {s z : St} {v : Check.V}
    (le : k ≤ extent s) (result : Good (extent s) v) (trail : TypeTrail s z)
    (rows : z.types = s.types) (keys : z.boundExprs = s.boundExprs)
    (names : z.boundNames = s.boundNames) (valid : State (extent s) z) :
    k ≤ extent z ∧ State (extent z) z ∧ Good (extent z) v := by
  have advance := Extent.write rows keys names trail
  exact ⟨Extent.trans le advance,newer advance valid,Bound.more advance result⟩

theorem Safe.expectedV a b c (_b : Good k b) (_c : Good k c) : Safe k (Check.expectedV a b c) := by
  intro s small valid y z run
  have trail := TypeTrail.expected run
  obtain ⟨compatible,returned⟩ := BodyExpr.expectedResult run
  have result : Good (extent s) y := by
    rw [returned]
    cases c with
    | none => exact Bound.more small _b
    | some ty => exact Good.coerce (Bound.more small _b) (Bound.more small (Good.unsome _c))
  cases c with
  | none => cases run; exact ⟨small,valid,result⟩
  | some ty =>
    have ok := compatible ty rfl
    simp only [Check.expectedV,ok,Bool.not_true,Bool.false_and,Bool.false_eq_true,↓reduceIte] at run
    simp only [Check.expectTy,ok,↓reduceIte,pure_bind] at run
    split at run <;> split at run <;> (try split at run)
    all_goals try solve | cases run
    all_goals
      obtain ⟨_,_,get,final⟩ := bindRun run
      cases get
      clear run
      repeat' first | cases final | split at final
    all_goals refine afterTypeWrite small result trail rfl rfl rfl ?_
    all_goals checker_index

theorem Safe.pairCheckedV a b c (_a : Good k a) (_b : Good k b) : Safe k (Check.pairCheckedV a b c) := by
  unfold Check.pairCheckedV
  checker_index

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.Index
