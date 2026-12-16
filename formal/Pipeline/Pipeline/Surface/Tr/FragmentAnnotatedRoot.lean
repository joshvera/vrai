import Pipeline.Surface.Tr.FragmentAnnotatedOps

/-! # Experimental F0019 / #248, direct Boolean values in require statements -/

namespace Pipeline.Surface.Tr.Fragment.Annotated
open _root_.Surface _root_.Surface.Check TypedTLA Mixed LocalTail CoveredBody
open IntLet (inScope under write_under)
open Series (Info)
open DualTail (empty)
open CompareGuards (view)
open Scope (Seen)

variable {s : Schema} {h : Header} {ss : List SStmt} {e : SExpr} {a : Info}
  {p : Span} {st : St} {id : Nat}

/-- Previously recognized blocks also have a direct Boolean run,
including the root write after all initializer and tail writes. -/
theorem ScopedGuard.value (ok : ScopedGuard e a) : ScopedValue .flag empty e a := by
  cases ok with
  | block _ _ tree => exact tree.block

/-- The step checker pushes an empty scope before visiting the require
list. The expression induction resolves its own locals and restores
that scope. Only the two recording tables pass to the suffix. -/
theorem ScopedValue.consume {q c ty outer} (ok : ScopedValue .flag empty c a)
    (small : a.height ≤ 256) (scope : PlainScope st) (loc : Syntax.Located p c)
    (ready : Ready s h id st a.marks.types) (has : h.2.selfParam.isSome = true) :
    (stepBlockAt checkDepth (.mk (.require c q :: ss) e outer) ty).run st =
      (stepBlockAt checkDepth (.mk ss e outer) ty).run
        (write id (headerKey h) st a.marks.types a.marks.names) := by
  have shifted : Ready s (view h) id st a.marks.types := by
    refine ⟨ready.scalar,?_,ready.distinct,?_⟩
    · rw [CompareGuards.key]
      exact fun _ => ready.self has
    · rw [CompareGuards.key]
      exact ready.fresh
  have slots : Lookup.Slots (Fusion.access h empty) s (view h) id (inScope [] st) a.marks :=
    ⟨under shifted [],fun _ _ => ⟨by simp [LinkTail.access,empty],by simp [empty],
      fun _ bad => by contradiction⟩⟩
  obtain ⟨_,_,visit⟩ := ok.run (st := inScope [] st) loc ⟨scope.cur,scope.root,scope.subs,scope.structs,scope.types⟩
    slots (want := some .bool) (d := 99995) (by omega) (.inr rfl)
  rw [CompareGuards.key,write_under] at visit
  have step : (stepStmtAt (99998+1) (.require c q)).run (inScope [] st) =
      .ok ((),inScope [] (write id (headerKey h) st a.marks.types a.marks.names)) := by
    rw [stepStmtAt]
    simp only [StateT.run_bind,visit]
    rfl
  unfold inScope at step
  have ok_bind {α β : Type} {x : α} {k : α → Except Check.Diag β} :
      (Except.ok x >>= k) = k x := rfl
  rw [show checkDepth = 99998 + 2 from rfl]
  simp only [stepBlockAt,arm_scope,List.forIn_cons,StateT.run_bind,step,ok_bind,
    StateT.run_pure,pure_bind]

/-- Read the entire expression from the final action context. The
expression supplies its own root, so no block fuel is subtracted here. -/
theorem ScopedValue.render (ok : ScopedValue .flag empty e a) (scope : PlainScope st)
    (loc : Syntax.Located p e) (has : h.2.selfParam.isSome = true)
    (plain : NamedLt.Plain st) (scalar : Scalar s id st)
    (safe : ∀ q, Syntax.Inside p q → bvAt (NamedLt.bound h st) q = none)
    (seen : Seen id (NamedLt.bound h st) a.marks) {d : Nat} (room : 3 * a.height ≤ d) :
    ∃ t : Tm .empty (Model.selfTy .int) .bool,
      tr d .empty (Model.selfTy .int) (NamedLt.bound h st) e = .ok ⟨.bool,t⟩ := by
  have visible := Scope.origin (view h) st
  rw [CompareGuards.context has] at visible
  let cx := NamedLt.bound h st
  have env : DualTail.Env h empty (Model.selfTy .int) cx := ⟨visible,by simp [empty]⟩
  have state : cx.st = st := (Witness.Action.context_frame true h st).1
  have no : NamedLt.Plain cx.st := by rw [state]; exact plain
  have concrete : Scalar s id cx.st := by rw [state]; exact scalar
  exact ok.translate env (state.symm ▸ scope) (Witness.Action.context_frame true h st).2
    no concrete loc safe seen d room

end Pipeline.Surface.Tr.Fragment.Annotated
