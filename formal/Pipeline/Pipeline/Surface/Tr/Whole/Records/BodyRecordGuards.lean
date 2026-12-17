import Pipeline.Surface.Tr.Whole.Records.BodyFamilySound
import Pipeline.Surface.Tr.Whole.Records.BodyStmtChildren

/-! F0019, #440. Obtain the pattern and suffix obligations of GuardCases
from the actual checked guard. No target pattern result is an input. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
open _root_.Surface TypedTLA
open _root_.Surface.Check (St)
open BodyStmt (StmtReached scanCx)
open BodyStmt.Guard (Lookups Each)

variable {st : St} {rs : BodyLimits.RequestRoots st}

/-- These trees have no constructor lookups, at any nesting depth. -/
inductive LiteralTree : Pattern → Prop where
  | wild {s} : LiteralTree (.mk .wild s)
  | bool {b s} : LiteralTree (.mk (.bool b) s)
  | int {i s} : LiteralTree (.mk (.int i) s)
  | tuple {ps s} (all : ∀ p ∈ ps, LiteralTree p) : LiteralTree (.mk (.tuple ps) s)

theorem LiteralTree.lookups {p : Pattern} (tree : LiteralTree p) (a : Cx)
    (d : Nat) (b : St) (t : Check.Ty) : Lookups a d b p t := by
  induction d generalizing p b t with
  | zero => trivial
  | succ d ih =>
    cases tree with
    | wild | bool | int => trivial
    | @tuple ps s all =>
      rintro cs rfl
      induction ps generalizing cs b with
      | nil => cases cs <;> trivial
      | cons p ps rest =>
        cases cs with
        | nil => trivial
        | cons x xs =>
          rw [List.zip_cons_cons,Each]
          refine ⟨ih (all p (by simp)) _ _,?_⟩
          intro pat m run
          apply rest
          exact fun q h => all q (List.mem_cons_of_mem _ h)

/-- Only the final type read and the constructor lookups that a pattern
actually makes remain. The latter follow the intervening checker writes. -/
structure GuardReads (rs : BodyLimits.RequestRoots st) : Prop where
  recorded : ∀ {d b p e s ss tail n Γ c v u},
    StmtReached rs true (d+1) b (.requireLet p e s :: ss) tail n Γ c →
    (Check.exprAt d e none).run b = .ok (v,u) → c.tyAtRec c.unit e.sp = some v.ty
  constructors : ∀ {d b p e s ss tail n Γ c v u pat a},
    StmtReached rs true (d+1) b (.requireLet p e s :: ss) tail n Γ c →
    (Check.exprAt d e none).run b = .ok (v,u) →
    PatternPath rs d u p v.ty →
    (Check.patternAt d p v.ty none).run u = .ok (pat,a) →
    ¬ LiteralTree p → Lookups (scanCx c) d u p v.ty

/-- The scrutinee's checker output is the input to patternAt. Its lexical
frame follows from expression stability. The scan fixes the pattern fuel.
After the refutability check, determinism identifies the very same list
of lets and context for any successful matchPat equation. -/
theorem GuardReads.cases (reads : GuardReads rs)
    (selected : BodyLimits.roots st = .ok rs) (expr : BodySound.Expressions rs) :
    BodySound.GuardCases rs where
  recorded := reads.recorded
  pattern := by
    intro d b p e s ss tail n Γ c v u pat a missing m σ site rhs path run miss layout
    obtain ⟨_,raw,found,scan⟩ := site.matchRead selected
    rw [Cx.checkTy,reads.recorded site rhs] at found
    have eq : v.ty = raw := Except.ok.inj found
    rw [← eq] at scan
    have lookup : Lookups (scanCx c) d u p v.ty := by
      by_cases h : LiteralTree p
      · exact h.lookups _ _ _ _
      exact reads.constructors site rhs path run h
    obtain ⟨body,unit,owner,record,_⟩ :=
      (expr.cases site).stable (.guardLet site) rhs
    have frame : BodyStmt.Frame u Γ c := by
      refine ⟨unit.trans site.frame.unit,owner.trans site.frame.owner,site.frame.active,
        record.trans site.frame.recording,?_,?_⟩
      · rw [body]; exact site.frame.scope.receiver
      · rw [body]; exact site.frame.scope.visible
    rw [← site.finalState] at layout
    obtain ⟨r,hit,valid⟩ := BodyStmt.Guard.checked (scanCx c) d run lookup
      (Φ := .empty) (c := c.deeper) rfl rfl layout
      (BodyStmt.Guard.protectedTemp (c := c) (.inl rfl)) BodyStmt.Guard.variableRead scan
    have bound : Γ.extend (c.temp "l") σ (c.temp "l") = some σ := by simp [TyEnv.extend]
    refine ⟨fun _ => ⟨r,hit,valid.ready bound,valid.test bound⟩,?_⟩
    intro other same
    obtain rfl := Except.ok.inj (hit.symm.trans same)
    have state := BodyStmt.missingState miss
    subst m
    obtain ⟨post,_,_⟩ := valid.post (frame.temp (σ := σ) site.path.spare (.inl rfl))
      site.path.separate site.path.spare.deeper
    exact ⟨valid.state.trans site.finalState,post⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
