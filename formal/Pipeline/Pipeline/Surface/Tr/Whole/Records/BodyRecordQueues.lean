import Pipeline.Surface.Tr.Whole.Records.BodyRecordArmSites
import Pipeline.Surface.Tr.Whole.Records.BodyRecordValueSites
import Pipeline.Surface.Tr.Whole.Records.BodyRecordProbeFuel

/-! F0019, #440. Ordered arm translation at a checked match.
The checker visits every source branch. The translator only needs
the bodies of tests that it actually reaches. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V)
open BodyHistory
open BodyHistory.Index (extent Good)
open BodyStmt (Ready letEnv)
open Front (CTy)

variable {pathFuel : Nat} {Φ : FnTyEnv} {Γ : TyEnv} {c cx : Cx} {σ τ : Ty}
  {F : TyEnv → Type} {alg : Alg Φ F} {out : Out Φ F}
  {st b u z : St} {rs : BodyLimits.RequestRoots st}
  {d n k : Nat} {xs queue : Arms} {e : SExpr} {s : Span}
  {t state : CTy} {input : Open Φ σ}

/-- Running out of queue fuel is charged to the scrutinee. A failed
head has its own source span, possibly inside a payload or tuple. -/
inductive QueueLimit (c : Cx) (s : Span) (cx : Cx) (t : CTy)
    (input : Open Φ σ) (n : Nat) (xs : Arms) : Span → BodyLimits.Tag → Prop where
  | spent {queue : Arms} (path : QueueAt cx t input n xs 0 queue) :
      QueueLimit c s cx t input n xs s .bodyFuel
  | pattern {k : Nat} {p body pos rest problem loc tag}
      (path : QueueAt cx t input n xs (k+1) (.mk p body pos :: rest))
      (single : ∀ ps a, p ≠ Pattern.mk (.or ps) a)
      (bad : BodyLimits.pattern c false k t p = .error problem)
      (site : BodyLayout.Located c loc problem) (kind : problem.kind = .limit tag)
      (issue : BodyLayout.PatternIssue c false k t p loc (.limit tag)) :
      QueueLimit c s cx t input n xs loc tag

private theorem queueChecks
    (known : ∀ {k p body pos rest},
      QueueAt cx t input n xs (k+1) (.mk p body pos :: rest) →
      ∃ j a, ArmScan c j a p t (k+1)) :
    ((∀ {k queue}, QueueAt cx t input n xs k queue → 0 < k) ∧
     (∀ {k p body pos rest}, QueueAt cx t input n xs (k+1) (.mk p body pos :: rest) →
       (∀ ps a, p ≠ Pattern.mk (.or ps) a) → BodyLimits.pattern c false k t p = .ok ())) ∨
      ∃ loc tag, QueueLimit c s cx t input n xs loc tag := by
  by_cases fail : ∃ loc tag, QueueLimit c s cx t input n xs loc tag
  · exact .inr fail
  left
  constructor
  · intro k queue path
    cases k with
    | zero => exact False.elim (fail ⟨_,_,.spent path⟩)
    | succ => exact Nat.succ_pos _
  · intro k p body pos rest path single
    cases scan : BodyLimits.pattern c false k t p with
    | ok => rfl
    | error problem =>
      obtain ⟨j,a,site⟩ := known path
      obtain ⟨loc,tag,here,kind,why⟩ := site.failure scan
      exact False.elim (fail ⟨loc,tag,.pattern path single scan here kind why⟩)

/-- Retain the checker input after the actual scrutinee across every
expansion. The selected body was checked after the source pattern. -/
theorem QueueAt.origins {seen}
    (runs : ArmRuns d t state s u seen xs z)
    (path : QueueAt cx t input n xs k queue) :
    ∀ arm ∈ queue, Origin d t state u xs arm := by
  induction path with
  | start => exact runs.origins
  | expand _ ih =>
    intro arm mem
    rcases List.mem_append.mp mem with head | tail
    · obtain ⟨q,h,rfl⟩ := List.mem_map.mp head
      exact .expand (ih _ (.head _)) h
    exact ih arm (List.mem_cons_of_mem _ tail)
  | next _ _ _ _ ih => exact fun arm mem => ih arm (List.mem_cons_of_mem _ mem)

/-- Supply the ordered branch argument of both step dispatch theorems.
Their branch parameter ranges over runs of the arm loop. The body
induction only receives origins from the actual scrutinee result. -/
theorem stepQueue {v : V}
    (selected : BodyLimits.roots st = .ok rs)
    (reached : BodyStmt.ActionReached rs (d+1) rs.state b []
      (.mk (.match_ e xs) s) z (n+2) Γ c alg out)
    (expr : (Check.exprAt d e none).run b = .ok (v,u))
    (layout : Front.lay c.st Front.layDepth v.ty = some σ)
    (child : ∀ {k p body pos rest r},
      QueueAt c v.ty (fun _ => varAt (Φ := Φ) c.matchVar σ) n xs (k+1) (.mk p body pos :: rest) →
      (∀ ps a, p ≠ Pattern.mk (.or ps) a) →
      Origin d v.ty rs.state u xs (.mk p body pos) →
      BodyLimits.pattern c false k v.ty p = .ok () →
      matchPat .testing k c p v.ty σ (fun _ => varAt c.matchVar σ) = .ok (r : PRes Φ) →
      Ready r.lets (Γ.extend c.matchVar σ) →
      ∃ a, trA k Φ (letEnv r.lets (Γ.extend c.matchVar σ)) r.cx F alg out body = .ok a) :
    (∀ start, ArmRuns d v.ty rs.state s start [] xs z →
      OrderedSteps Φ (Γ.extend c.matchVar σ) c alg out d v.ty rs.state start xs σ
        (fun _ => varAt c.matchVar σ) n xs) ∨
    ∃ loc tag, QueueLimit c e.sp c v.ty (fun _ => varAt (Φ := Φ) c.matchVar σ) n xs loc tag := by
  obtain ⟨_,_,run,runs⟩ := stepMatch selected reached
  rw [expr] at run
  cases run
  let read : Open Φ σ := fun _ => varAt (Φ := Φ) c.matchVar σ
  have known : ∀ {k p body pos rest}, QueueAt c v.ty read n xs (k+1) (.mk p body pos :: rest) →
      ∃ j a, ArmScan c j a p v.ty (k+1) := by
    intro k p body pos rest path
    obtain ⟨j,a,_,_,_,room,_,_,check,site⟩ := path.stepLookups selected reached expr (.head _)
    exact ⟨j,a,site.scan check room⟩
  rcases queueChecks (s := e.sp) known with ⟨room,scanned⟩ | limit
  · left
    intro start _
    have go : ∀ k queue, QueueAt c v.ty read n xs k queue →
        OrderedSteps Φ (Γ.extend c.matchVar σ) c alg out d v.ty rs.state start xs σ read k queue := by
      intro k
      induction k with
      | zero => exact fun _ path => False.elim (Nat.lt_irrefl _ (room path))
      | succ k ih =>
        intro queue path
        cases queue with
        | nil => exact .done
        | cons arm rest =>
          obtain ⟨p,body,pos⟩ := arm
          by_cases alt : ∃ ps a, p = Pattern.mk (.or ps) a
          · obtain ⟨ps,a,rfl⟩ := alt
            exact .expand (ih _ (.expand path))
          have single : ∀ ps a, p ≠ Pattern.mk (.or ps) a := fun ps a eq => alt ⟨ps,a,eq⟩
          have origin := path.origins runs _ (.head _)
          have scan := scanned path single
          exact .cons single (fun _ => stepQueuePlan selected reached expr layout path scan)
            (fun _ _ hit ready => child path single origin scan hit ready)
            (fun _ hit no => ih rest (.next path single hit no))
    exact go n xs .start
  exact .inr limit

/-- Ordered step dispatch for nonvariants and whole-value binders.
The selected check supplies both the recorded type and all pattern
plans. Only the scrutinee term and smaller bodies require induction. -/
theorem orderedStepMatch {v : V} {a : Tm Φ Γ σ}
    (selected : BodyLimits.roots st = .ok rs)
    (reached : BodyStmt.ActionReached rs (d+1) rs.state b []
      (.mk (.match_ e xs) s) z (n+2) Γ c alg out)
    (expr : (Check.exprAt d e none).run b = .ok (v,u))
    (layout : Front.lay st Front.layDepth v.ty = some σ)
    (term : tr n Φ Γ c e = .ok ⟨σ,a⟩)
    (ordered : c.ctorInfo v.ty = .error "translator: not a variant" ∨
      ∃ cs, c.ctorInfo v.ty = .ok cs ∧ flatNames c v.ty xs = false)
    (child : ∀ {k p body pos rest r},
      QueueAt c v.ty (fun _ => varAt (Φ := Φ) c.matchVar σ) n xs (k+1) (.mk p body pos :: rest) →
      k < n → (∀ ps a, p ≠ Pattern.mk (.or ps) a) →
      Origin d v.ty rs.state u xs (.mk p body pos) →
      BodyLimits.pattern c false k v.ty p = .ok () →
      matchPat .testing k c p v.ty σ (fun _ => varAt c.matchVar σ) = .ok (r : PRes Φ) →
      Ready r.lets (Γ.extend c.matchVar σ) →
      ∃ a, trA k Φ (letEnv r.lets (Γ.extend c.matchVar σ)) r.cx F alg out body = .ok a) :
    (∃ result, trA (n+2) Φ Γ c F alg out (.mk (.match_ e xs) s) = .ok result) ∨
    ∃ loc tag, QueueLimit c e.sp c v.ty (fun _ => varAt (Φ := Φ) c.matchVar σ) n xs loc tag := by
  rw [← reached.site.finalState] at layout
  rcases stepQueue selected reached expr layout
      (fun path single => child path path.budget single) with plans | refusal
  · have read := stepScrutineeRead selected reached expr
    refine .inl (sequentialStep selected reached ?_ read term ordered plans)
    intro _ _ other
    rw [expr] at other
    cases other
    rfl
  exact .inr refusal

open Families.Matching (Constructor)

/-- Ordered fallback uses the original queue, and only after an
ordinary refusal. An exhausted probe identifies the checked pattern
where the flat search ran out of fuel. -/
theorem flatStepMatch {v : V} {a : Tm Φ Γ σ} {cs : List Constructor}
    (selected : BodyLimits.roots st = .ok rs)
    (reached : BodyStmt.ActionReached rs (d+1) rs.state b []
      (.mk (.match_ e xs) s) z (n+2) Γ c alg out)
    (expr : (Check.exprAt d e none).run b = .ok (v,u))
    (layout : Front.lay st Front.layDepth v.ty = some σ)
    (term : tr n Φ Γ c e = .ok ⟨σ,a⟩)
    (ctors : c.ctorInfo v.ty = .ok cs) (flat : flatNames c v.ty xs = true)
    (payload : ∀ {ctor : Constructor} {i ts binds body p pos fuel},
      ProbeAt (ctorProbe c n xs) cs.zipIdx (ctor,i) →
      ctorProbe c n xs (ctor,i) = .ok (binds,body) →
      Origin d v.ty rs.state u xs (.mk p body pos) →
      (∀ ps a, p ≠ Pattern.mk (.or ps) a) →
      fuel ≤ n → patBinds ctor.1 (ctor.2.map c.patternField) fuel p = some (.ok binds) →
      ctor.2.mapM (c.lay ·.ty) = .ok ts →
      BodyStmt.Guard.Layouts c (ctor.2.map (·.ty)) ts →
      let env := Γ.extend c.matchVar σ
      if binds.isEmpty then ∃ r, trA n Φ env c F alg out body = .ok r else
        let pair := fieldLets (Φ := Φ) c ts (generated "p") binds
        let branch := env.extend (generated "p") (Front.payloadTy ts)
        ∃ r, trA n Φ (letEnv pair.1 branch) pair.2 F alg out body = .ok r)
    (retry : ∀ {pts msg}, c.payloadTys v.ty = .ok pts →
      FirstRefusal (Γ.extend c.matchVar σ) c alg out n xs pts cs msg → msg ≠ exhausted →
      ∀ {k p body pos rest r},
      QueueAt c v.ty (fun _ => varAt (Φ := Φ) c.matchVar σ) n xs (k+1) (.mk p body pos :: rest) →
      k < n → (∀ ps a, p ≠ Pattern.mk (.or ps) a) →
      Origin d v.ty rs.state u xs (.mk p body pos) →
      BodyLimits.pattern c false k v.ty p = .ok () →
      matchPat .testing k c p v.ty σ (fun _ => varAt c.matchVar σ) = .ok (r : PRes Φ) →
      Ready r.lets (Γ.extend c.matchVar σ) →
      ∃ a, trA k Φ (letEnv r.lets (Γ.extend c.matchVar σ)) r.cx F alg out body = .ok a) :
    (∃ result, trA (n+2) Φ Γ c F alg out (.mk (.match_ e xs) s) = .ok result) ∨
    ∃ pts msg, c.payloadTys v.ty = .ok pts ∧
      FirstRefusal (Γ.extend c.matchVar σ) c alg out n xs pts cs msg ∧
      ((msg = exhausted ∧ ∃ loc, StepSpent c n xs cs d v.ty rs.state u loc) ∨ (msg ≠ exhausted ∧
        ∃ loc tag, QueueLimit c e.sp c v.ty (fun _ => varAt (Φ := Φ) c.matchVar σ) n xs loc tag)) := by
  obtain ⟨_,_,check,runs⟩ := stepMatch selected reached
  rw [expr] at check
  cases check
  obtain ⟨_,_,hc⟩ := reached.site.checked
  obtain ⟨history⟩ := checkedHistory hc
  have clear := Pass.noOpaque history
  rw [← reached.site.finalState] at layout clear
  obtain ⟨pts,rfl,types,_⟩ := flatLayouts clear ctors layout
  have read := stepScrutineeRead selected reached expr
  have recorded : ∀ {w y}, (Check.exprAt d e none).run b = .ok (w,y) → w.ty = v.ty := by
    intro w y other
    rw [expr] at other
    cases other
    rfl
  apply Classical.byContradiction
  intro no
  apply no
  left
  refine flatDispatch selected reached recorded read clear layout ⟨a,term⟩ ctors flat ?_ ?_
  · intro _ _ pts' same ctor i ts binds body _ _ _ path hit _ _ _ _ _ fields slot items
    rw [types] at same
    cases same
    have chosen : ctorArm ctor.1 (ctor.2.map c.patternField) n xs = .ok (binds,body) := hit
    obtain ⟨p,pos,k,le,origin,_,single,bind⟩ := runs.selected chosen
    exact actionPayload single bind items slot (payload path hit origin single le bind fields items)
  · intro pts' same msg failed
    rw [types] at same
    cases same
    have paid : msg ≠ exhausted := by
      intro eq
      subst msg
      exact no (.inr ⟨pts,exhausted,types,failed,.inl ⟨rfl,failed.spent runs⟩⟩)
    refine ⟨paid,?_⟩
    rcases stepQueue selected reached expr layout
        (fun path single => retry types failed paid path path.budget single) with plans | limit
    · exact plans
    exact False.elim (no (.inr ⟨pts,msg,types,failed,.inr ⟨paid,limit⟩⟩))

/-- The value translation uses a deeper context and the scrutinee
temporary. The checker and the scan still use the enclosing context. -/
theorem valueQueue {caller : Cx} {mark} {want : Option CTy} {raw result : V} {after : St}
    (selected : BodyLimits.roots st = .ok rs)
    (visit : Visit rs (d+1) b (.mk (.match_ e xs) s) want raw z result after pathFuel Γ caller τ)
    (context : c = {caller with met := mark})
    (fits : n+1 ≤ pathFuel)
    (valid : Index.State (extent b) b) (expected : Good (extent b) want)
    (post : Pass.Tables z caller.st)
    (recorded : ∀ {v u}, (Check.exprAt d e none).run b = .ok (v,u) → v.ty = t)
    (layout : Front.lay c.st Front.layDepth t = some σ)
    (child : ∀ {k p body pos rest r},
      QueueAt c.deeper t (fun _ => varAt (Φ := Φ) (c.temp "ms") σ)
        n xs (k+1) (.mk p body pos :: rest) →
      k < n → (∀ ps a, p ≠ Pattern.mk (.or ps) a) →
      ValueBranch st d b e xs want t τ (.mk p body pos) →
      BodyLimits.pattern c false k t p = .ok () →
      matchPat .testing k c.deeper p t σ (fun _ => varAt (c.temp "ms") σ) = .ok (r : PRes Φ) →
      Ready r.lets (Γ.extend (c.temp "ms") σ) →
      ∃ a, trAt k Φ (letEnv r.lets (Γ.extend (c.temp "ms") σ)) r.cx τ body = .ok a) :
    OrderedInput Φ st d b e xs want t τ σ c n Γ ∨
    ∃ loc tag, QueueLimit c e.sp c.deeper t (fun _ => varAt (Φ := Φ) (c.temp "ms") σ)
      n xs loc tag := by
  let read : Open Φ σ := fun _ => varAt (Φ := Φ) (c.temp "ms") σ
  have known : ∀ {k p body pos rest},
      QueueAt c.deeper t read n xs (k+1) (.mk p body pos :: rest) →
      ∃ j a, ArmScan c j a p t (k+1) := by
    intro k p body pos rest path
    obtain ⟨j,a,_,_,_,room,_,_,check,site⟩ :=
      path.lookups selected visit context fits valid expected post recorded (.head _)
    exact ⟨j,a,site.scan check room⟩
  rcases queueChecks (s := e.sp) known with ⟨room,scanned⟩ | limit
  · refine .inl ⟨room,?_⟩
    intro k p body pos rest path le single source _
    have scan := scanned path single
    obtain ⟨r,hit,ready,test⟩ :=
      queuePlan selected visit context fits valid expected post recorded layout path scan
    exact ⟨r,hit,ready,test,child path le single source scan hit ready⟩
  exact .inr limit

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
