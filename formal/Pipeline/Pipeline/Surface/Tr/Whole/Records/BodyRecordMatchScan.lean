import Pipeline.Surface.Tr.Whole.Records.BodyRecordValuePlan

/-! F0019, #440. Recover the match plan from the enclosing scan.
The scanner forgets target locals but keeps the declaration, source
unit and final constructor table used by the translator. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
open _root_.Surface TypedTLA
open BodyLimits (ScanCx)
open BodyLimits.Failure (visit)
open BodyLayout (ArmPlan)
open BodyStmt (StmtReached)
open ValueScan (scanCx)

variable {c : Cx} {sc : ScanCx} {k depth pathFuel : Nat} {xs : Arms}
  {e : SExpr} {s : Span} {t : Check.Ty}

theorem openScan {job : BodyLimits.Job}
    (scan : BodyLimits.Scanned depth c k job) :
    ∃ a : ScanCx, a.toCx = c ∧ visit depth a k job = .ok () ∧
      ∀ d n j, visit d a n j = .ok () → BodyLimits.Scanned d c n j := by
  refine ⟨_,?_,scan,fun _ _ _ h => h⟩
  rfl

private theorem matchPlan {step : Bool} (same : sc.toCx = scanCx c)
    (ok : BodyLimits.matching (visit depth) sc k step e xs = .ok ())
    (read : c.checkTy e.sp = .ok t) :
    visit depth sc k (.value e) = .ok () ∧
      (ArmPlan.plan sc e.sp step t k xs).run depth sc step t = .ok () := by
  obtain ⟨child,u,got,arms⟩ := ArmPlan.passed ok
  rw [same] at got
  change c.tyAtRec c.unit e.sp = some u at got
  rw [Cx.checkTy,got] at read
  cases read
  exact ⟨child,arms⟩

theorem ValueEntry.charge {mark fee} (entry : ValueEntry c s mark fee) :
    BodyLimits.Failure.charge c s = fee := by
  cases entry with
  | plain h | marked h => simp [BodyLimits.Failure.charge,h]

private theorem ValueEntry.matchRun {mark fee} (entry : ValueEntry c s mark fee)
    (scan : BodyLimits.Scanned (depth+1) (scanCx c) (k+fee) (.value (.mk (.match_ e xs) s))) :
    ∃ a : ScanCx, a.toCx = scanCx c ∧
      BodyLimits.matching (visit depth) a (k-1) false e xs = .ok () ∧
      BodyLimits.Scanned depth (scanCx c) (k-1) (.value e) := by
  obtain ⟨a,same,ok,close⟩ := openScan scan
  have eq : visit (depth+1) a (k+fee) (.value (.mk (.match_ e xs) s)) = (do
      BodyLimits.site a s
      BodyLimits.budget a s (k+fee - BodyLimits.Failure.charge a s) "expression"
      BodyLimits.matching (visit depth) a (k+fee - BodyLimits.Failure.charge a s - 1) false e xs) := rfl
  have cost : BodyLimits.Failure.charge a s = fee := by rw [same]; exact entry.charge
  rw [eq,cost,Nat.add_sub_cancel] at ok
  obtain ⟨_,_,rest⟩ := BodyLimits.splitRun ok
  obtain ⟨_,_,passed⟩ := BodyLimits.splitRun rest
  exact ⟨a,same,passed,close _ _ _ (ArmPlan.passed passed).1⟩

theorem valueRoom (scan : BodyLimits.Scanned depth c k (.value e)) :
    0 < depth ∧ 0 < k := by
  obtain ⟨a,_,ok,_⟩ := openScan scan
  cases depth with
  | zero =>
    change BodyLimits.stop a e.sp .bodyFuel "body depth" = Except.ok () at ok
    contradiction
  | succ d =>
    exact ⟨Nat.succ_pos _,Nat.lt_of_le_of_lt (Nat.zero_le _) (BodyLimits.Failure.valueSite ok).2⟩

/-- Recover both the caller mark and the remaining budget at a value scan. -/
theorem scannedEntry {kind : ExprKind}
    (scan : BodyLimits.Scanned depth (scanCx c) k (.value (.mk kind s))) :
    ∃ n fee mark, k = n+fee ∧ ValueEntry c s mark fee := by
  cases hit : c.wantAtRec c.unit s with
  | none => exact ⟨k,0,_,rfl,.plain hit⟩
  | some dst =>
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (valueRoom scan).2)
    exact ⟨n,1,_,rfl,.marked hit⟩

/-- The scrutinee pays an expression budget of its own, even when
there are no arms. Its induction uses the original callable scan. -/
theorem ValueEntry.matchStart {mark fee} (entry : ValueEntry c s mark fee)
    (scan : BodyLimits.Scanned depth (scanCx c) (k+fee) (.value (.mk (.match_ e xs) s))) :
    ∃ d m, depth = d+1 ∧ k = m+2 ∧ BodyLimits.Scanned d (scanCx c) (m+1) (.value e) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (valueRoom scan).1)
  obtain ⟨_,_,_,child⟩ := entry.matchRun scan
  have fuel := (valueRoom child).2
  refine ⟨d,k-2,rfl,by omega,?_⟩
  rwa [show k - 2 + 1 = k - 1 by omega]

theorem ValueEntry.matchScan {mark fee} (entry : ValueEntry c s mark fee)
    (scan : BodyLimits.Scanned (depth+1) (scanCx c) (k+2+fee) (.value (.mk (.match_ e xs) s)))
    (read : c.checkTy e.sp = .ok t) :
    ∃ a : ScanCx, a.toCx = scanCx c ∧ visit depth a (k+1) (.value e) = .ok () ∧
      (ArmPlan.plan a e.sp false t (k+1) xs).run depth a false t = .ok () := by
  obtain ⟨a,same,passed,_⟩ := entry.matchRun scan
  exact ⟨a,same,matchPlan same passed read⟩

theorem stepMatchScan {st b : Check.St} {rs : BodyLimits.RequestRoots st} {d : Nat} {Γ : TyEnv}
    (selected : BodyLimits.roots st = .ok rs)
    (here : StmtReached rs true d b [] (.mk (.match_ e xs) s) (k+2) Γ c)
    (read : c.checkTy e.sp = .ok t) :
    ∃ a : ScanCx, a.toCx = scanCx c ∧ visit 999 a k (.value e) = .ok () ∧
      (ArmPlan.plan a e.sp true t k xs).run 999 a true t = .ok () := by
  obtain ⟨a,same,ok,_⟩ := openScan (here.scannedTail selected)
  change BodyLimits.matching (visit 999) a k true e xs = .ok () at ok
  rw [← ValueScan.atStatement here.path] at same
  exact ⟨a,same,matchPlan same ok read⟩

mutual
private theorem scanPattern (c : Cx) (t : Check.Ty) (p : Pattern) :
    flatPattern (scanCx c) t p = flatPattern c t p := by
  obtain ⟨kind,z⟩ := p
  cases kind <;> simp only [flatPattern] <;> try rfl
  exact scanAlts c t _
termination_by structural p

private theorem scanAlts (c : Cx) (t : Check.Ty) (ps : List Pattern) :
    flatAlts (scanCx c) t ps = flatAlts c t ps := by
  cases ps with
  | nil => rfl
  | cons p ps => rw [flatAlts,flatAlts,scanPattern c t p,scanAlts c t ps]
termination_by structural ps
end

/-- Clearing target names leaves even the nested alternative tests
unchanged. Constructor resolution only uses the source unit and state. -/
theorem scanFlatNames (same : sc.toCx = scanCx c) :
    flatNames sc.toCx t xs = flatNames c t xs := by
  rw [same]
  unfold flatNames
  congr 1
  funext arm
  cases arm
  exact scanPattern c t _

private theorem ValueChain.scanned {Γ Δ : TyEnv} {cs tail : Families.Matching.Cases}
    (path : ValueChain c k xs Γ cs Δ tail) (same : sc.toCx = scanCx c) :
    ValueChain sc k xs Γ cs Δ tail := by
  induction path with
  | start => exact .start
  | next _ hit ih =>
    rw [same] at ih ⊢
    exact .next ih hit

private theorem ValueRetry.scanned {Γ : TyEnv} {cs : Families.Matching.Cases} {msg : String}
    (retry : ValueRetry c k xs Γ cs t msg) (same : sc.toCx = scanCx c) :
    ValueRetry sc k xs Γ cs t msg := by
  cases retry with
  | binder skip => exact .binder (by rw [scanFlatNames same,skip])
  | empty flat none => exact .empty (by rw [scanFlatNames same,flat]) none
  | declined flat refusal =>
    obtain ⟨env,ctor,p,rest,path,stop⟩ := refusal
    refine .declined (by rw [scanFlatNames same,flat])
      ⟨env,ctor,p,rest,path.scanned same,?_⟩
    rw [same]
    exact stop

open _root_.Surface.Check (St V)
open Families.Matching (Constructor)
open BodyStmt (letEnv)

/-- The same scan pays for the scrutinee, every flat payload reached
through a successful prefix, and the ordered queue on ordinary refusal.
Only the child inductions consume the smaller scans. -/
theorem scannedValueDispatch {caller : Cx} {mark fee} {st b z after : St} {rs : BodyLimits.RequestRoots st}
    {d : Nat} {want : Option Check.Ty} {raw result : V} {Γ : TyEnv} {Φ : FnTyEnv}
    {τ σ : Ty} {ctors : List Constructor}
    (here : Visit rs (d+1) b (.mk (.match_ e xs) s) want raw z result after pathFuel Γ caller τ)
    (scan : BodyLimits.Scanned (depth+1) (scanCx caller) (k+2+fee) (.value (.mk (.match_ e xs) s)))
    (recorded : ∀ {v u}, (Check.exprAt d e none).run b = .ok (v,u) → v.ty = t)
    (entry : ValueEntry caller s mark fee) (context : c = {caller with met := mark})
    (target : c.tyAt s = .ok τ)
    (read : c.checkTy e.sp = .ok t) (layout : Front.lay c.st Front.layDepth t = some σ)
    (names : c.ctorInfo t = .ok ctors)
    (child : ∀ a : ScanCx, a.toCx = scanCx c → visit depth a (k+1) (.value e) = .ok () →
      ∃ x : Tm Φ Γ σ, tr (k+1) Φ Γ c e = .ok ⟨σ,x⟩)
    (branches : ∀ a : ScanCx, a.toCx = scanCx c → ∀ pts, c.payloadTys t = .ok pts →
      flatNames c t xs = true → ∀ env ctor p rest binds body pat pos fuel ts,
      ValueChain c k xs Γ (ctors.zip pts) env ((ctor,p)::rest) →
      ctorArm ctor.1 (ctor.2.map c.patternField) k xs = .ok (binds,body) →
      BodyLimits.Failure.expected depth a k body = .ok () →
      ValueBranch st d b e xs want t τ (.mk pat body pos) → CheckedHead d t pat →
      (∀ ps sp, pat ≠ Pattern.mk (.or ps) sp) →
      fuel ≤ k → patBinds ctor.1 (ctor.2.map c.patternField) fuel pat = some (.ok binds) →
      ctor.2.mapM (c.lay ·.ty) = .ok ts → p = Front.payloadTy ts →
      BodyStmt.Guard.Layouts c (ctor.2.map (·.ty)) ts →
      let x := if binds.isEmpty then generated "ignore" else generated "p"
      let pair := fieldLets (Φ := Φ) c ts x binds
      ∃ v, trAt k Φ (letEnv pair.1 (env.extend x p)) pair.2 τ body = .ok v)
    (ordered : ∀ a : ScanCx, a.toCx = scanCx c →
      (ArmPlan.ordered a e.sp t (k+1) xs).run depth a false t = .ok () →
      OrderedInput Φ st d b e xs want t τ σ c (k+1) Γ) :
    ∃ v, tr (k+2) Φ Γ c (.mk (.match_ e xs) s) = .ok ⟨τ,v⟩ := by
  have original : caller.checkTy e.sp = .ok t := by rw [context] at read; exact read
  obtain ⟨a,source,test,plan⟩ := entry.matchScan scan original
  have same : a.toCx = scanCx c := by rw [context]; exact source
  have known : a.toCx.ctorInfo t = .ok ctors := by rw [same]; exact names
  have payload : ∀ {pts}, c.payloadTys t = .ok pts → a.toCx.payloadTys t = .ok pts := by
    rw [same]
    exact fun h => h
  refine flatValueDispatch here recorded entry context target read layout (child a same test) names ?_ ?_ ?_
  · intro pts types flat env ctor p rest binds body pat pos fuel ts path hit
    refine branches a same pts types flat env ctor p rest binds body pat pos fuel ts path hit ?_
    have edge : ArmPlan.Reaches (ArmPlan.plan a e.sp false t (k+1) xs) k body := by
      refine (path.scanned same).reaches (sc := a) (binds := binds) known (payload types)
        (by rw [scanFlatNames same,flat]) (scannedReplay plan) ?_
      rw [same]
      exact hit
    exact edge.passes plan
  · intro pts types flat msg failure
    have retry : ValueRetry c k xs Γ (ctors.zip pts) t msg := .declined flat failure
    exact (retry.scanned same).paid known (payload types) plan
  · intro pts types msg retry
    exact ordered a same ((retry.scanned same).scan known (payload types) plan)

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
