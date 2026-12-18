import Lean.CoreM
import Lean.Util.CollectAxioms
import Pipeline.Surface.Tr.Whole.Records.BodyFamilySound

/-! F0019, #440. The guarded update in WholeBodyLimitsTest must use the
proved branches of the induction. Keep the proofs independent of the
unfinished examples in the expression and record families. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodySound
open _root_.Surface TypedTLA
open _root_.Surface.Check (St)

variable {st : St} {rs : BodyLimits.RequestRoots st} {c : Cx} {Γ : TyEnv}

/-- Direct equality, <= and collection literals must use the proved cases.
The remaining-case hypothesis is unavailable even on empty lists. -/
example (t : Check.Ty) (l r : SExpr) (xs : List SExpr) (rows : List (SExpr × SExpr)) :
    ¬ BodyExpr.Pending c t (.binary .eq l r) ∧
    ¬ BodyExpr.Pending c t (.binary .ne l r) ∧
    ¬ BodyExpr.Pending c t (.binary .le l r) ∧
    ¬ BodyExpr.Pending c t (.set xs) ∧ ¬ BodyExpr.Pending c t (.seq xs) ∧
    ¬ BodyExpr.Pending c t (.map rows) := by
  simp [BodyExpr.Pending]

/-- A non-set layout discharges the only extra premise for <=
without any hypothesis about translating under a fresh binding. -/
example {n : Nat} {Φ : FnTyEnv} {l : SExpr}
    (nonset : ∀ t, c.tyAt l.sp ≠ .ok (.set t)) : BodyExpr.SubsetLeft n Φ Γ c l := by
  intro t left
  exact False.elim (nonset t (BodyExpr.collectionRead left.1))

/-- Value matches always use the checked scrutinee and the arm schedule. -/
example (t : Check.Ty) (x : SExpr) (arms : List _root_.Surface.Arm) :
    ¬ BodyExpr.Pending c t (.match_ x arms) := by
  simp [BodyExpr.Pending]

/-- Even with an arbitrary suffix, a Boolean wildcard needs only
its own body under the match temporary. -/
example {Φ : FnTyEnv} {k : Nat} {τ : Ty} {e : SExpr} {sp asp : Span}
    {rest : List _root_.Surface.Arm} {s : Tm Φ Γ .bool} {a}
    (body : trAt (k+1) Φ (Γ.extend (c.temp "ms") .bool) c.deeper τ e = .ok a) :
    BodyExpr.ArmWork Φ Γ c .bool τ (k+1) (.mk (.mk .wild sp) e asp :: rest) s :=
  BodyExpr.BoolArms.wild body

/-- An explicit row of a declared struct cannot be delegated to a
variant or shorthand obligation. This includes computed spreads. -/
theorem explicitRow {id name fs} {gs : Families.Records.Entries}
    (decl : c.st.types[id]? = some ⟨name,.struct fs⟩)
    (fields : ∀ x, (x,none) ∉ gs) (p : _root_.Surface.Path) (args base) :
    ¬ BodyExpr.Pending c (.def_ id) (.struct p args gs base) := by
  rintro (⟨j,_,_,eq,wrong⟩ | ⟨x,absent⟩)
  · cases eq
    rw [decl] at wrong
    cases wrong
  · exact fields x absent

/-- No field witnesses are needed to inherit an entire declaration,
whether the base is a computed term or a variable. -/
theorem inheritAll {Φ : FnTyEnv} {sp id name fs ts n x a}
    (layout : Families.Records.Layout c sp id name fs ts)
    (child : trAt (n+1) Φ Γ c (Front.tupTy ts) x = .ok a) (p : _root_.Surface.Path) (args) :
    ∃ t, tr (n+2) Φ Γ c (.mk (.struct p args [] (some x)) sp) = .ok ⟨Front.tupTy ts,t⟩ := by
  refine BodyExpr.rowTerm layout ?_ p args
  exact ⟨a,child,fun _ _ _ _ _ => rfl,fun _ _ _ _ _ => rfl⟩

/-- A Boolean guard needs no remaining pattern case. -/
theorem booleanGuard (x : Var) (p : Bool) (sp : Span) (n : Nat) :
    BodyRecords.Matched (Γ.extend x .bool) c (n+1) (.mk (.bool p) sp) .bool
      (fun _ => varAt (Φ := .empty) x .bool) :=
  guardPattern x (by intros; contradiction) (fun h => False.elim h)

/-- At any reached suffix, returning a struct uses the expression
induction without assuming the action case for that return. -/
theorem returnStruct {b z : St} {d n : Nat} {S : Ty} {p args fields base sp}
    (modes : Modes) (expr : Expressions rs) (selected : BodyLimits.roots st = .ok rs)
    (here : BodyStmt.ActionReached rs (d+1) rs.state b [] (.mk (.struct p args fields base) sp)
      z n Γ c (Alg.act .empty S) (Out.top S))
    (run : (Check.stepAt (d+1) (.mk (.struct p args fields base) sp) rs.state).run b = .ok ((),z)) :
    ∃ a, trA n .empty Γ c _ (Alg.act .empty S) (Out.top S)
      (.mk (.struct p args fields base) sp) = .ok a := by
  apply actionTail modes expr selected here run
  rintro (other | ⟨call,u,probe⟩)
  · exact False.elim (other trivial)
  · have impossible := (plainProbe (c := c) (e := .mk (.struct p args fields base) sp)
      (fun bad => False.elim bad) probe).1
    contradiction

#eval show Lean.CoreM Unit from do
  let names := [
    ``requestedArity, ``BodyRecords.committedVisit, ``BodyExpr.Trace.intrinsicLayout,
    ``BodyExpr.Descent.storedTerm, ``BodyExpr.orderedFields, ``BodyExpr.rowTerm, ``BodyExpr.flatOfWrites,
    ``BodyExpr.guardedMatchRun, ``BodyExpr.pathTerm, ``BodyExpr.Cases.translate, ``BodyExpr.Cases.atVisit,
    ``Modes.onPath, ``Modes.expressionFrame, ``plainProbe, ``predicateTail, ``guardType, ``guardTerm,
    ``resumeValue, ``actionTail, ``guardPattern, ``actionBindings, ``familyChildren, ``familySound,
    ``explicitRow, ``inheritAll, ``booleanGuard, ``returnStruct]
  for name in names do
    for ax in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
  IO.println s!"Verified {names.length} expression and record composition axiom reports"

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodySound
