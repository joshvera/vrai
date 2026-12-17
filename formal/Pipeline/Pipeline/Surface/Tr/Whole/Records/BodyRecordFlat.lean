import Pipeline.Surface.Tr.Whole.Records.BodyRecordActions

/-! F0019, #440. Flat action dispatch. Each branch uses its own index
and extends the environment only when the payload has bindings. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
open _root_.Surface TypedTLA
open Families.Matching (Constructor)
open BodyStmt (Ready letEnv wrapAction)

variable {Φ : FnTyEnv} {Γ : TyEnv} {c : Cx} {pts : List Ty} {k : Nat}
  {F : TyEnv → Type} {alg : Alg Φ F} {out : Out Φ F} {arms : Arms}

/-- The child call follows ctorArm's choice of body and projection list. -/
def FlatChild (Γ : TyEnv) (c : Cx) (alg : Alg Φ F) (out : Out Φ F) (k : Nat)
    (arms : Arms) (pts : List Ty) (ctor : Constructor) (i : Nat) : Prop :=
  ∃ binds body ts, ctorArm ctor.1 (ctor.2.map c.patternField) k arms = .ok (binds,body) ∧
    ctor.2.mapM (c.lay ·.ty) = .ok ts ∧ pts[i]? = some (Front.payloadTy ts) ∧
    if binds.isEmpty then ∃ a, trA k Φ Γ c F alg out body = .ok a else
      let Δ := Γ.extend (generated "p") (pts.getD i .bool)
      let pair := fieldLets (Φ := Φ) c ts (generated "p") binds
      Ready pair.1 Δ ∧ ∃ a, trA k Φ (letEnv pair.1 Δ) pair.2 F alg out body = .ok a

private theorem mapped {α β : Type} {xs : List α} {f : α → E β}
    (each : ∀ x ∈ xs, ∃ y, f x = .ok y) :
    ∃ ys, xs.mapM f = .ok ys := by
  induction xs with
  | nil => exact ⟨[],rfl⟩
  | cons x xs ih =>
    obtain ⟨a,head⟩ := each x (by simp)
    obtain ⟨as,tail⟩ := ih (fun y h => each y (List.mem_cons_of_mem _ h))
    exact ⟨a::as,by rw [List.mapM_cons,head,tail]; rfl⟩

private def flatBranch (Γ : TyEnv) (c : Cx) (alg : Alg Φ F) (out : Out Φ F)
    (k : Nat) (arms : Arms) (pts : List Ty) :
    Constructor × Nat → E (F (Γ.extend c.matchVar (Front.sumTy pts))) :=
  let Δ := Γ.extend c.matchVar (Front.sumTy pts)
  let pv := generated "p"
  let tmp := generated "m"
  let v : Open Φ (Front.sumTy pts) := fun _ => varAt c.matchVar (Front.sumTy pts)
  fun ((name,fs),i) => do
    let (binds,body) ← ctorArm name (fs.map c.patternField) k arms
    let ts ← fs.mapM (c.lay ·.ty)
    let P := pts.getD i .bool
    let b ← if binds.isEmpty then trA k Φ Δ c F alg out body else do
      let (ls,scope) := fieldLets (Φ := Φ) c ts pv binds
      pure (alg.letAct pv (← payloadAt tmp pv pts i v P Δ)
        (← wrapLetsA alg ls (Δ.extend pv P) fun env => trA k Φ env scope F alg out body))
    return alg.req (← isCtor tmp pts i v Δ) b

private theorem flatBranchOk {pair : Constructor × Nat}
    (h : FlatChild (Γ.extend c.matchVar (Front.sumTy pts)) c alg out k arms pts pair.1 pair.2) :
    ∃ b, flatBranch Γ c alg out k arms pts pair = .ok b := by
  obtain ⟨⟨name,fs⟩,i⟩ := pair
  obtain ⟨binds,body,ts,chosen,layouts,slot,parts⟩ := h
  let Δ := Γ.extend c.matchVar (Front.sumTy pts)
  let pv := generated "p"
  let tmp := generated "m"
  let v : Open Φ (Front.sumTy pts) := fun _ => varAt c.matchVar (Front.sumTy pts)
  have bound : Δ c.matchVar = some (Front.sumTy pts) := by simp [Δ,TyEnv.extend]
  have value : BodyStmt.Guard.Reads c.matchVar (Front.sumTy pts) v :=
    BodyStmt.Guard.variableRead
  obtain ⟨test,tag⟩ := value.tag (i := i) (tmp := tmp)
    (by rintro rfl; simp at slot) bound
  dsimp only [v,Δ,tmp] at tag
  change ctorArm name (fs.map c.patternField) k arms = .ok (binds,body) at chosen
  change fs.mapM (c.lay ·.ty) = .ok ts at layouts
  split at parts
  · rename_i empty
    obtain ⟨b,run⟩ := parts
    refine ⟨alg.req test b,?_⟩
    simp only [flatBranch,chosen,layouts,empty,↓reduceIte,Bind.bind,Except.bind,tag]
    erw [run] <;> rfl
  · rename_i nonempty
    obtain ⟨ready,run⟩ := parts
    have index : pts[i]? = some (pts.getD i .bool) := by
      simp [List.getD,slot]
    obtain ⟨p,proj⟩ := value.payload (tmp := tmp) (pv := pv) index bound
    dsimp only [v,Δ,tmp,pv] at proj
    obtain ⟨b,wrapped⟩ := wrapAction (alg := alg)
      (body := fun env => trA k Φ env (fieldLets (Φ := Φ) c ts pv binds).2 F alg out body)
      ready run
    refine ⟨alg.req test (alg.letAct pv p b),?_⟩
    simp only [flatBranch,chosen,layouts,nonempty,Bind.bind,Except.bind,proj,tag]
    erw [wrapped] <;> rfl

set_option maxHeartbeats 2000000 in
theorem flatStep {t : Check.Ty} {cs : List Constructor} {e : SExpr} {sp : Span}
    {a : Tm Φ Γ (Front.sumTy pts)} (read : c.checkTy e.sp = .ok t)
    (child : tr k Φ Γ c e = .ok ⟨Front.sumTy pts,a⟩)
    (ctors : c.ctorInfo t = .ok cs) (flat : flatNames c t arms = true)
    (types : c.payloadTys t = .ok pts)
    (children : ∀ ctor i, (ctor,i) ∈ cs.zipIdx →
      FlatChild (Γ.extend c.matchVar (Front.sumTy pts)) c alg out k arms pts ctor i) :
    ∃ result, trA (k+2) Φ Γ c F alg out (.mk (.match_ e arms) sp) = .ok result := by
  have all : ∀ pair ∈ cs.zipIdx, ∃ b, flatBranch Γ c alg out k arms pts pair = .ok b := by
    rintro ⟨ctor,i⟩ member
    exact flatBranchOk (children ctor i member)
  obtain ⟨bs,branches⟩ := mapped all
  refine ⟨alg.letAct c.matchVar a (alg.any bs),?_⟩
  rw [trA.eq_def]
  change trMatchA (k+1) Φ Γ c F alg out e arms = _
  rw [trMatchA]
  simp only [read,child,ctors,flat,types,Bind.bind,Except.bind,Bool.not_true,
    Bool.false_eq_true,↓reduceIte]
  erw [branches] <;> rfl

private theorem refusedMap {α β : Type} {f : α → E β} {pre rest : List α}
    {x : α} {msg : String}
    (earlier : ∀ a ∈ pre, ∃ b, f a = .ok b) (failed : f x = .error msg) :
    (pre ++ x :: rest).mapM f = .error msg := by
  induction pre with
  | nil =>
    rw [List.nil_append,List.mapM_cons,failed] <;> rfl
  | cons a pre ih =>
    obtain ⟨b,one⟩ := earlier a (by simp)
    have later := ih (fun y h => earlier y (List.mem_cons_of_mem _ h))
    rw [List.cons_append,List.mapM_cons,one,later] <;> rfl

variable {t : Check.Ty} {cs : List Constructor} {e : SExpr} {sp : Span}

/-- The same prefix of constructor probes precedes both an ordinary
refusal and exhaustion. Neither requires any evidence about later arms. -/
def FirstRefusal (Γ : TyEnv) (c : Cx) (alg : Alg Φ F) (out : Out Φ F) (k : Nat)
    (arms : Arms) (pts : List Ty) (cs : List Constructor) (msg : String) : Prop :=
  ∃ pre : List (Constructor × Nat), ∃ name fs i rest, cs.zipIdx = pre ++ ((name,fs),i) :: rest ∧
    (∀ ctor j, (ctor,j) ∈ pre → FlatChild Γ c alg out k arms pts ctor j) ∧
    ctorArm name (fs.map c.patternField) k arms = .error msg

set_option maxHeartbeats 2000000 in
theorem flatFailure {a : Tm Φ Γ (Front.sumTy pts)} {msg : String}
    (read : c.checkTy e.sp = .ok t) (child : tr k Φ Γ c e = .ok ⟨Front.sumTy pts,a⟩)
    (ctors : c.ctorInfo t = .ok cs) (flat : flatNames c t arms = true)
    (types : c.payloadTys t = .ok pts)
    (failed : FirstRefusal (Γ.extend c.matchVar (Front.sumTy pts)) c alg out k arms pts cs msg) :
    trA (k+2) Φ Γ c F alg out (.mk (.match_ e arms) sp) =
      if msg = exhausted then fuelErr else do
        return alg.letAct c.matchVar a
          (← trArmsSeqA k Φ (Γ.extend c.matchVar (Front.sumTy pts)) c F alg out t
            (Front.sumTy pts) (fun _ => varAt c.matchVar (Front.sumTy pts)) arms) := by
  obtain ⟨pre,name,fs,i,rest,pos,earlier,stop⟩ := failed
  have declined : cs.zipIdx.mapM (flatBranch Γ c alg out k arms pts) = .error msg := by
    rw [pos]
    apply refusedMap
    · rintro ⟨ctor,j⟩ member
      exact flatBranchOk (earlier ctor j member)
    · simp only [flatBranch,stop,Bind.bind,Except.bind] <;> rfl
  rw [trA.eq_def]
  change trMatchA (k+1) Φ Γ c F alg out e arms = _
  rw [trMatchA]
  simp only [read,child,ctors,flat,types,Bind.bind,Except.bind,Bool.not_true,
    Bool.false_eq_true,↓reduceIte]
  erw [declined] <;> rfl

/-- A completed refusal resumes ordered checking on the original arms,
including constructors whose flat probes already succeeded. -/
theorem retryStep {st b z : Check.St} {rs : BodyLimits.RequestRoots st} {d : Nat}
    {a : Tm Φ Γ (Front.sumTy pts)} {msg : String}
    (reached : BodyStmt.ActionReached rs (d+1) rs.state b []
      (.mk (.match_ e arms) sp) z (k+2) Γ c alg out)
    (recorded : ∀ {v u}, (Check.exprAt d e none).run b = .ok (v,u) → v.ty = t)
    (read : c.checkTy e.sp = .ok t) (child : tr k Φ Γ c e = .ok ⟨Front.sumTy pts,a⟩)
    (ctors : c.ctorInfo t = .ok cs) (flat : flatNames c t arms = true)
    (types : c.payloadTys t = .ok pts)
    (failed : FirstRefusal (Γ.extend c.matchVar (Front.sumTy pts)) c alg out k arms pts cs msg)
    (finished : msg ≠ exhausted)
    (branches : ∀ u, ArmRuns d t rs.state sp u [] arms z →
      OrderedSteps Φ (Γ.extend c.matchVar (Front.sumTy pts)) c alg out d t rs.state u arms
        (Front.sumTy pts) (fun _ => varAt c.matchVar (Front.sumTy pts)) k arms) :
    ∃ result, trA (k+2) Φ Γ c F alg out (.mk (.match_ e arms) sp) = .ok result := by
  obtain ⟨v,u,check,runs⟩ := stepMatch reached
  rw [recorded check] at runs
  obtain ⟨body,hit⟩ := orderedActions runs (branches u runs)
  refine ⟨alg.letAct c.matchVar a body,?_⟩
  rw [flatFailure read child ctors flat types failed,if_neg finished,hit] <;> rfl

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
