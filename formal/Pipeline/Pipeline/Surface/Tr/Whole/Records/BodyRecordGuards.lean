import Pipeline.Surface.Tr.Whole.Records.BodyStmtFamily

/-! F0019, #440. Obtain the pattern and suffix obligations of GuardCases
from the actual checked guard. No target pattern result is an input. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
open _root_.Surface TypedTLA
open _root_.Surface.Check (St)
open BodyHistory
open BodyStmt (StmtReached scanCx)
open BodyStmt.Guard (Lookups Each)

variable {st : St} {rs : BodyLimits.RequestRoots st}

/-- These trees have no constructor lookups, at any nesting depth. -/
inductive LiteralTree : _root_.Surface.Pattern → Prop where
  | wild {s} : LiteralTree (.mk .wild s)
  | bool {b s} : LiteralTree (.mk (.bool b) s)
  | int {i s} : LiteralTree (.mk (.int i) s)
  | tuple {ps s} (all : ∀ p ∈ ps, LiteralTree p) : LiteralTree (.mk (.tuple ps) s)

theorem LiteralTree.lookups {p : _root_.Surface.Pattern} (tree : LiteralTree p) (a : Cx)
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

/-- Positive pattern fuel reaches the struct limit at this very span.
A named variant payload has a different declaration and is unaffected. -/
theorem structPatternLimit {c : Cx} {id n : Nat} {name fs path xs rest s}
    (row : c.st.types[id]? = some ⟨name,.struct fs⟩) (binding : Bool) :
    BodyLimits.pattern c binding (n+1) (.def_ id) (.mk (.named path xs rest) s) =
      BodyLimits.stop c s .structPattern
        (if binding then "experimental struct binding" else "named pattern") := by
  cases binding
  · have miss : c.lookupCtor (.def_ id) path = none := by
      simp only [Cx.lookupCtor,Cx.ctorInfo,row] <;> rfl
    have fields : c.structFields (.def_ id) = .ok fs := by rw [Cx.structFields,row] <;> rfl
    rw [BodyLimits.pattern.eq_def]
    simp only [BodyLimits.constructorFields,miss,fields] <;> rfl
  · rw [BodyLimits.pattern.eq_def] <;> rfl

/-- The successful guard fixes one result for both the Boolean test and
the continuation. The shared checker proof supplies constructor agreement
even for paths and nested payloads. -/
theorem guardPlan {Φ : FnTyEnv} {Γ : TyEnv} {c : Cx} {b u a m : St}
    {d n : Nat} {p : _root_.Surface.Pattern} {e tail : SExpr} {s : Span} {xs : List SStmt}
    {v : Check.V} {pat : Check.IPat} {missing} {σ : Ty}
    (selected : BodyLimits.roots st = .ok rs)
    (expr : BodySound.Expressions rs)
    (here : StmtReached rs true (d+1) b (.requireLet p e s :: xs) tail (n+1) Γ c)
    (run : (Check.exprAt d e none).run b = .ok (v,u))
    (checked : (Check.patternAt d p v.ty none).run u = .ok (pat,a))
    (miss : (Check.missing v.ty [pat]).run a = .ok (some missing,m))
    (layout : Front.lay st Front.layDepth v.ty = some σ) :
    ∃ r : PRes Φ, matchPat .testing (n+1) c.deeper p v.ty σ (fun _ => varAt (c.temp "l") σ) = .ok r ∧
      (∃ test, r.cond (Γ.extend (c.temp "l") σ) = .ok test) ∧
      BodyStmt.Ready r.lets (Γ.extend (c.temp "l") σ) ∧
      BodyStmt.Post st m (BodyStmt.letEnv r.lets (Γ.extend (c.temp "l") σ)) r.cx := by
  have same := BodyStmt.missingState miss
  subst m
  obtain ⟨_,raw,hit,scan⟩ := here.matchRead selected
  rw [BodyStmt.GuardStorage.read (BodyStmt.guardStorage selected) here run hit] at scan
  have keep := (expr.cases here).stable (.guardLet here) run
  have after := (BodySound.checkedModes.expressionFrame selected here).transport keep
  have frame : BodyStmt.Frame u Γ c :=
    ⟨after.unit,after.owner,here.frame.active,after.recording,after.scope⟩
  rw [← here.finalState] at layout
  obtain ⟨r,matched,test,ready,owner,scope⟩ :=
    BodyStmt.Guard.matching (Φ := Φ) (a := scanCx c) frame here.path.separate
      here.path.spare rfl rfl (BodyStmt.constructorReads selected here run checked)
      checked miss layout scan
  exact ⟨r,matched,test,ready,BodyStmt.patternPost here.finalState
    ((BodyStmt.patternCaller Φ (n+1)).1 _ _ _ _ _ _ matched) frame (((Pass.step d).patternAt _ _ _).run checked) owner scope⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
