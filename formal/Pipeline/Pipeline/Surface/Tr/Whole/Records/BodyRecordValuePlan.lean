import Pipeline.Surface.Tr.Whole.Records.BodyRecordProbeSelection

/-! F0019, #440. A value match follows a chain of right-hand sum
environments. Recover its constructor position from the successful
prefix, keeping the original scan budget for an ordered retry. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
open _root_.Surface TypedTLA
open BodyLimits (ScanCx)
open BodyLayout (ArmPlan)
open Families.Matching (Constructor Cases)

variable {c : Cx} {sc : ScanCx} {k : Nat} {xs : Arms} {Γ Δ : TyEnv}
  {cs : List Constructor} {pts : List Ty} {t : Check.Ty} {s : Span}
  {a : Constructor} {ty : Ty} {rest : Cases} {body : SExpr}

private theorem ValueChain.prefix {src tail : Cases}
    (path : ValueChain c k xs Γ src Δ tail) :
    ∃ pre : List Constructor, src.map Prod.fst = pre ++ tail.map Prod.fst ∧
      ∀ ctor ∈ pre, ∃ v, ctorArm ctor.1 (ctor.2.map c.patternField) k xs = .ok v := by
  induction path with
  | start => exact ⟨[],rfl,by simp⟩
  | @next env ctor p pair rest binds e _ hit ih =>
    obtain ⟨pre,split,prior⟩ := ih
    refine ⟨pre ++ [ctor],?_,?_⟩
    · rw [split,List.append_assoc]; rfl
    intro item mem
    rcases List.mem_append.mp mem with h | h
    · exact prior _ h
    cases List.mem_singleton.mp h
    exact ⟨_,hit⟩

/-- The payload table has one entry per constructor. Projecting away
the payload types leaves the actual index, including repeated rows. -/
theorem ValueChain.probeAt
    (path : ValueChain c k xs Γ (cs.zip pts) Δ ((a,ty)::rest))
    (known : c.ctorInfo t = .ok cs) (types : c.payloadTys t = .ok pts) :
    ∃ i, ProbeAt (ctorProbe c k xs) cs.zipIdx (a,i) := by
  obtain ⟨pre,split,prior⟩ := path.prefix
  rw [List.map_fst_zip (Nat.le_of_eq (valuePayloadCount known types)),List.map_cons] at split
  refine ⟨pre.length,pre.zipIdx,(rest.map Prod.fst).zipIdx (pre.length+1),?_,?_⟩
  · rw [split,List.zipIdx_append,List.zipIdx_cons,Nat.zero_add]
  rintro ⟨ctor,j⟩ mem
  exact prior _ (List.mem_iff_getElem?.mpr ⟨_,List.mk_mem_zipIdx_iff_getElem?.mp mem⟩)

private theorem ValueChain.planPrefix
    (path : ValueChain sc k xs Γ (cs.zip pts) Δ ((a,ty)::rest))
    (known : sc.toCx.ctorInfo t = .ok cs) (types : sc.toCx.payloadTys t = .ok pts)
    (flat : flatNames sc.toCx t xs = true)
    (clearRoles : BodyLimits.replaySite sc.toCx t xs = none) :
    ∃ bodies : List SExpr, ∃ tail, ArmPlan.plan sc s false t (k+1) xs = bodies.foldr (ArmPlan.arm k)
      (ArmPlan.flat sc k xs (ArmPlan.ordered sc s t (k+1) xs) (⟨a.1,a.2⟩ :: tail)) := by
  obtain ⟨i,visit⟩ := path.probeAt known types
  exact visit.planPrefix (sc := sc) (step := false) (n := k+1) known flat clearRoles rfl

theorem ValueChain.reaches {binds}
    (path : ValueChain sc k xs Γ (cs.zip pts) Δ ((a,ty)::rest))
    (known : sc.toCx.ctorInfo t = .ok cs) (types : sc.toCx.payloadTys t = .ok pts)
    (flat : flatNames sc.toCx t xs = true)
    (clearRoles : BodyLimits.replaySite sc.toCx t xs = none)
    (hit : ctorArm a.1 (a.2.map sc.toCx.patternField) k xs = .ok (binds,body)) :
    ArmPlan.Reaches (ArmPlan.plan sc s false t (k+1) xs) k body := by
  obtain ⟨bodies,tail,eq⟩ := path.planPrefix (s := s) known types flat clearRoles
  have chosen : ArmPlan.probe sc k xs ⟨a.1,a.2⟩ = some (.selected,body) :=
    probeSelected.mpr ⟨binds,hit⟩
  rw [eq,ArmPlan.flat,chosen]
  clear eq
  induction bodies with
  | nil => exact .here
  | cons _ _ ih => exact .arm ih

theorem ValueChain.issue {leaf : Pattern} {pos : Span}
    (path : ValueChain sc k xs Γ (cs.zip pts) Δ ((a,ty)::rest))
    (known : sc.toCx.ctorInfo t = .ok cs) (types : sc.toCx.payloadTys t = .ok pts)
    (flat : flatNames sc.toCx t xs = true)
    (clearRoles : BodyLimits.replaySite sc.toCx t xs = none)
    (spent : SpentArm a.1 (a.2.map sc.toCx.patternField) k xs leaf body pos) :
    ArmPlan.Issue sc t (ArmPlan.plan sc s false t (k+1) xs) leaf.sp (.limit .bodyFuel) := by
  obtain ⟨bodies,tail,eq⟩ := path.planPrefix (s := s) known types flat clearRoles
  have stop : ArmPlan.probe sc k xs ⟨a.1,a.2⟩ = some (.exhausted leaf.sp,body) :=
    scannedExhaustion.mpr ⟨leaf,pos,spent,rfl⟩
  rw [eq,ArmPlan.flat,stop]
  clear eq
  induction bodies with
  | nil => exact .spent
  | cons _ _ ih => exact .arm ih

variable {msg : String} {depth : Nat}

/-- A binder or empty sum starts in the ordered matcher. A payload
refusal keeps the earlier flat bodies and restarts the entire ordered
queue. The queue recovers the unit spent entering the sum chain. -/
theorem ValueRetry.ordered (retry : ValueRetry sc k xs Γ (cs.zip pts) t msg)
    (paid : msg ≠ exhausted) (known : sc.toCx.ctorInfo t = .ok cs)
    (types : sc.toCx.payloadTys t = .ok pts)
    (clearRoles : BodyLimits.replaySite sc.toCx t xs = none) :
    ∃ bodies : List SExpr, ArmPlan.plan sc s false t (k+1) xs =
      bodies.foldr (ArmPlan.arm k) (ArmPlan.ordered sc s t (k+1) xs) := by
  cases retry with
  | binder skip =>
    exact ⟨[],by simp [ArmPlan.plan,clearRoles,skip]⟩
  | empty _ empty =>
    have eq := List.map_fst_zip (Nat.le_of_eq (valuePayloadCount known types))
    rw [empty,List.map_nil] at eq
    have none := scannedCtors known
    rw [← eq,List.map_eq_nil_iff] at none
    exact ⟨[],by simp [ArmPlan.plan,clearRoles,none]⟩
  | declined flat failure =>
    obtain ⟨env,ctor,p,tail,path,stop⟩ := failure
    obtain ⟨bodies,rest,eq⟩ := path.planPrefix (sc := sc) (s := s) known types flat clearRoles
    refine ⟨bodies,?_⟩
    rw [eq,ArmPlan.flat]
    rcases (probeRetry (sc := sc) (ctor := ⟨ctor.1,ctor.2⟩)).mpr ⟨msg,stop,paid⟩ with h | ⟨e,h⟩
    all_goals rw [h]

/-- A successful scan rules out the precise exhausted alternative
before permitting the ordered retry. -/
theorem ValueRetry.paid (retry : ValueRetry sc k xs Γ (cs.zip pts) t msg)
    (known : sc.toCx.ctorInfo t = .ok cs) (types : sc.toCx.payloadTys t = .ok pts)
    (ok : (ArmPlan.plan sc s false t (k+1) xs).run depth sc false t = .ok ()) :
    msg ≠ exhausted := by
  cases retry with
  | binder | empty => decide
  | declined flat failure =>
    intro eq
    subst msg
    obtain ⟨env,ctor,p,rest,path,stop⟩ := failure
    obtain ⟨leaf,e,pos,spent⟩ := spentArm.mp stop
    exact (path.issue (sc := sc) (s := s) known types flat (scannedReplay ok) spent).rejects ok

theorem ValueRetry.scan (retry : ValueRetry sc k xs Γ (cs.zip pts) t msg)
    (known : sc.toCx.ctorInfo t = .ok cs) (types : sc.toCx.payloadTys t = .ok pts)
    (ok : (ArmPlan.plan sc s false t (k+1) xs).run depth sc false t = .ok ()) :
    (ArmPlan.ordered sc s t (k+1) xs).run depth sc false t = .ok () := by
  have paid := retry.paid known types ok
  obtain ⟨bodies,eq⟩ := retry.ordered (sc := sc) (s := s) paid known types (scannedReplay ok)
  rw [eq] at ok
  exact orderedSuffix ok

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
