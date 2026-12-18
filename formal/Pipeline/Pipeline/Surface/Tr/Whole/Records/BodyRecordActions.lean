import Pipeline.Surface.Tr.Whole.Records.BodyRecords
import Pipeline.Surface.Tr.Whole.Records.BodyStmtChildren

/-! F0019, #440. Sequential action matches. Keep the source visit
when the translator expands an arm, including nested alternatives. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
open _root_.Surface TypedTLA
open _root_.Surface.Check (St IPat)
open BodyHistory (bindRun scopeRun)
open BodyStmt (Ready letEnv)
open Pipeline.Surface.Front (CTy)

variable {Φ : FnTyEnv} {Γ : TyEnv} {c : Cx} {σ : Ty}
  {F : TyEnv → Type} {alg : Alg Φ F} {out : Out Φ F}
  {st b z : St} {rs : BodyLimits.RequestRoots st}
  {t state : CTy} {e : SExpr} {arms : Arms} {sp : Span} {d n : Nat}

/-- The checker accumulator includes the patterns already checked,
even for arms that ordered translation never reaches. -/
inductive ArmRuns (d : Nat) (t state : CTy) (sp : Span) :
    St → List IPat → Arms → St → Prop where
  | done {b seen z} (covers : (Check.exhaustive t seen sp).run b = .ok ((),z)) :
      ArmRuns d t state sp b seen [] z
  | cons {b a m y next z p pat body s rest} {seen : List IPat}
      (enter : Check.enter.run b = .ok ((),a))
      (pattern : (Check.patternAt d p t none).run a = .ok (pat,m))
      (child : (Check.stepBranchAt d body state).run m = .ok ((),y))
      (leave : Check.leave.run y = .ok ((),next))
      (later : ArmRuns d t state sp next (seen ++ [pat]) rest z) :
      ArmRuns d t state sp b seen (.mk p body s :: rest) z

private def loopArms (d : Nat) (t state : CTy) (sp : Span) (seen : List IPat)
    (arms : Arms) : Check.M Unit := do
  let mut pats := seen
  for .mk p body _ in arms do
    let pv ← Check.scope do
      let pv ← Check.patternAt d p t none
      Check.stepBranchAt d body state
      return pv
    pats := pats ++ [pv]
  Check.exhaustive t pats sp

private theorem runs {seen : List IPat}
    (h : (loopArms d t state sp seen arms).run b = .ok ((),z)) :
    ArmRuns d t state sp b seen arms z := by
  induction arms generalizing b seen with
  | nil =>
    simp only [loopArms,List.forIn_nil,pure_bind] at h
    exact .done h
  | cons arm rest ih =>
    obtain ⟨p,e,s⟩ := arm
    simp only [loopArms,List.forIn_cons,bind_assoc] at h
    obtain ⟨pv,next,one,tail⟩ := bindRun h
    simp only [pure_bind] at tail
    obtain ⟨a,y,enter,inside,leave⟩ := scopeRun one
    obtain ⟨pat,m,check,branch⟩ := bindRun inside
    obtain ⟨_,u,body,last⟩ := bindRun branch
    cases last
    exact .cons enter check body leave (ih tail)

set_option maxHeartbeats 1000000 in
theorem stepMatch (selected : BodyLimits.roots st = .ok rs)
    (reached : BodyStmt.ActionReached rs (d+1) rs.state b []
    (.mk (.match_ e arms) sp) z n Γ c alg out) :
    ∃ v u, (Check.exprAt d e none).run b = .ok (v,u) ∧
      ArmRuns d v.ty rs.state sp u [] arms z := by
  cases BodyStmt.actionSuffixes (reached.site.plain selected) reached.run with
  | action step =>
    rw [Check.stepAt.eq_def] at step
    simp only [_root_.Surface.Expr.k] at step
    obtain ⟨v,u,expr,tail⟩ := bindRun step
    exact ⟨v,u,expr,runs tail⟩

/-- A queue entry comes from a specific checked arm. Expansion changes
the pattern tested, never the checker state at entry to the body. -/
inductive Origin (d : Nat) (t state : CTy) : St → Arms → _root_.Surface.Arm → Prop where
  | head {b a m y p pat body s rest}
      (enter : Check.enter.run b = .ok ((),a))
      (pattern : (Check.patternAt d p t none).run a = .ok (pat,m))
      (child : (Check.stepBranchAt d body state).run m = .ok ((),y)) :
      Origin d t state b (.mk p body s :: rest) (.mk p body s)
  | tail {b a m y next p pat body s rest arm}
      (enter : Check.enter.run b = .ok ((),a))
      (pattern : (Check.patternAt d p t none).run a = .ok (pat,m))
      (child : (Check.stepBranchAt d body state).run m = .ok ((),y))
      (leave : Check.leave.run y = .ok ((),next))
      (later : Origin d t state next rest arm) :
      Origin d t state b (.mk p body s :: rest) arm
  | expand {b src ps s body pos p}
      (parent : Origin d t state b src (.mk (.mk (.or ps) s) body pos)) (member : p ∈ ps) :
      Origin d t state b src (.mk p body pos)

theorem ArmRuns.origins {seen} (checked : ArmRuns d t state sp b seen arms z) :
    ∀ arm ∈ arms, Origin d t state b arms arm := by
  induction checked with
  | done => simp
  | cons enter pattern child leave later ih =>
    intro arm mem
    rcases List.mem_cons.mp mem with rfl | h
    · exact .head enter pattern child
    exact .tail enter pattern child leave (ih arm h)

/-- A first alternative or a non-alternative arm can use the ordinary
checker induction. Subsequent alternatives have a different bound list. -/
theorem armPattern {p : Pattern} {pat : IPat}
    (run : (Check.patternAt d p t none).run b = .ok (pat,z))
    (sites : BodyStmt.Guard.Lookups c d b p t)
    (lay : Front.lay c.st Front.layDepth t = some σ)
    (scan : BodyLimits.pattern c false n t p = .ok ()) :
    Matched (Γ.extend c.matchVar σ) c n p t (fun _ => varAt (Φ := Φ) c.matchVar σ) := by
  have safe : BodyStmt.Guard.Protected c c.matchVar := by
    refine ⟨fun x => generated_ne_source "s" "" c.fn x,?_⟩
    intro i _ eq
    have first := congrArg (fun v : String => v.toList[1]?) eq
    simp only [Cx.matchVar,BodyStmt.slot,generated,String.toList_append] at first
    cases first
  obtain ⟨r,hit,valid⟩ := BodyStmt.Guard.checked c d run sites (Φ := Φ) (c := c)
    rfl rfl lay safe BodyStmt.Guard.variableRead scan
  have bound : Γ.extend c.matchVar σ c.matchVar = some σ := by simp [TyEnv.extend]
  exact ⟨r,hit,valid.ready bound,valid.test bound⟩

/-- The fuel and pattern facts concern the visited prefix only.
Supply the branch induction hypothesis after the actual pattern result
has fixed both the local environment and the translation context. -/
inductive OrderedSteps (Φ : FnTyEnv) (Γ : TyEnv) (c : Cx) (alg : Alg Φ F)
    (out : Out Φ F) (d : Nat) (t state : CTy) (b : St) (src : Arms) (σ : Ty) (v : Open Φ σ) :
    Nat → Arms → Prop where
  | done {n : Nat} : OrderedSteps Φ Γ c alg out d t state b src σ v (n+1) []
  | expand {n : Nat} {ps : List Pattern} {s body pos rest}
      (more : OrderedSteps Φ Γ c alg out d t state b src σ v n
        (ps.map (_root_.Surface.Arm.mk · body pos) ++ rest)) :
      OrderedSteps Φ Γ c alg out d t state b src σ v (n+1) (.mk (.mk (.or ps) s) body pos :: rest)
  | cons {n : Nat} {p : Pattern} {body pos rest}
      (single : ∀ ps s, p ≠ Pattern.mk (.or ps) s)
      (plan : Origin d t state b src (.mk p body pos) → Matched Γ c n p t v)
      (child : ∀ r, Origin d t state b src (.mk p body pos) →
        matchPat .testing n c p t σ v = .ok r → Ready r.lets Γ →
        ∃ a, trA n Φ (letEnv r.lets Γ) r.cx F alg out body = .ok a)
      (more : ∀ r, matchPat .testing n c p t σ v = .ok r → r.isTrue = false →
        OrderedSteps Φ Γ c alg out d t state b src σ v n rest) :
      OrderedSteps Φ Γ c alg out d t state b src σ v (n+1) (.mk p body pos :: rest)

theorem orderedActions {v : Open Φ σ} {seen}
    (checked : ArmRuns d t state sp b seen arms z)
    (parts : OrderedSteps Φ Γ c alg out d t state b arms σ v n arms) :
    ∃ a, trArmsSeqA n Φ Γ c F alg out t σ v arms = .ok a := by
  have go : ∀ k xs, OrderedSteps Φ Γ c alg out d t state b arms σ v k xs →
      (∀ arm ∈ xs, Origin d t state b arms arm) →
      ∃ a, trArmsSeqA k Φ Γ c F alg out t σ v xs = .ok a := by
    intro k xs h
    induction h with
    | done => exact fun _ => ⟨_,actionEnd⟩
    | @expand n ps s body pos rest more ih =>
      intro source
      rw [trArmsSeqA]
      apply ih
      intro arm member
      rcases List.mem_append.mp member with h | h
      · obtain ⟨q,mem,rfl⟩ := List.mem_map.mp h
        exact .expand (source _ (.head _)) mem
      exact source arm (List.mem_cons_of_mem _ h)
    | cons single plan child more ih =>
      intro source
      have orig := source _ (.head _)
      obtain ⟨r,hit,ready,a,test⟩ := plan orig
      exact actionCons single hit ready (child r orig hit ready) test
        (fun no => ih r hit no (fun arm h => source arm (List.mem_cons_of_mem _ h)))
  exact go n arms parts checked.origins

set_option maxHeartbeats 2000000 in
/-- Constructor lookup failure and a whole-value name both bypass
flat dispatch. In particular, a fuel error cannot count as a refusal. -/
theorem sequentialStep {a : Tm Φ Γ σ}
    (selected : BodyLimits.roots st = .ok rs)
    (reached : BodyStmt.ActionReached rs (d+1) rs.state b []
      (.mk (.match_ e arms) sp) z (n+2) Γ c alg out)
    (recorded : ∀ {v u}, (Check.exprAt d e none).run b = .ok (v,u) → v.ty = t)
    (read : c.checkTy e.sp = .ok t)
    (child : tr n Φ Γ c e = .ok ⟨σ,a⟩)
    (ordered : c.ctorInfo t = .error "translator: not a variant" ∨
      ∃ cs, c.ctorInfo t = .ok cs ∧ flatNames c t arms = false)
    (branches : ∀ u, ArmRuns d t rs.state sp u [] arms z →
      OrderedSteps Φ (Γ.extend c.matchVar σ) c alg out d t rs.state u arms σ
        (fun _ => varAt c.matchVar σ) n arms) :
    ∃ result, trA (n+2) Φ Γ c F alg out (.mk (.match_ e arms) sp) = .ok result := by
  obtain ⟨v,u,check,runs⟩ := stepMatch selected reached
  rw [recorded check] at runs
  obtain ⟨body,hit⟩ := orderedActions runs (branches u runs)
  refine ⟨alg.letAct c.matchVar a body,?_⟩
  rw [trA.eq_def]
  change trMatchA (n+1) Φ Γ c F alg out e arms = _
  rw [trMatchA]
  rcases ordered with failure | ⟨cs,ctors,names⟩
  · simp only [read,child,failure,Bind.bind,Except.bind]
    erw [hit] <;> rfl
  · simp only [read,child,ctors,names,Bind.bind,Except.bind,Bool.not_false,↓reduceIte]
    erw [hit] <;> rfl

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
