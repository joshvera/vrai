import Pipeline.Surface.Tr.Whole.Records.BodyProbeResolution
import Pipeline.Surface.Tr.Whole.Records.BodyVisitFailure

/-! F0019, #440. A positive probe in a step let writes the callee at
the name span. The checker does not type the enclosing call as a value. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open _root_.Surface.Check (St)
open BodyHistory BodyHistory.Slots PathVisit
open BodyLimits (ScanCx roots)
open BodyLimits.Failure (draw? keySite resolutionClash)

variable {b a z : St} {d : Nat} {e : Expr} {sp : Span}
  {c : ScanCx} {call : Check.ActionCall} {rs : BodyLimits.RequestRoots c.st}

/-- Prefix statements may enter other declarations while resolving
types. Each completed statement restores the surrounding owner. -/
theorem beforeOwner {ss xs} (before : Before d b ss a xs) : owner a = owner b := by
  induction before with
  | here => rfl
  | @next _ _ stmt _ _ run ih =>
    refine Eq.trans (inactiveOwner ?_) ih
    intro k off start
    have good : Good k stmt := by
      have expr (x : Expr) : Good k x := Or.inr (fun l => (off l).elim)
      cases stmt with
      | require x _ | requireLet _ x _ => exact expr x
      | let_ _ _ x _ => exact ⟨fun _ _ => AllowedAt.source (fun l => (off l).elim),expr x⟩
    exact ((Slots.step d).stepStmtAt _ good start run).1

theorem annotationOwner {ann : Option TypeExpr} {want}
    (read : (ann.mapM (Check.tyAt d)).run b = .ok (want,a)) : owner a = owner b := by
  cases ann with
  | none => cases read; rfl
  | some te =>
    rw [Option.mapM_some,← bind_pure_comp] at read
    obtain ⟨_,_,ty,ret⟩ := bindRun read
    cases ret
    exact inactiveOwner fun {_} off h =>
      ((Slots.step d).tyAt te (AllowedAt.source (fun l => (off l).elim)) h ty).1

theorem probeOwner {result}
    (run : (Check.actionCallAt d e).run b = .ok (result,a)) : owner a = owner b :=
  inactiveOwner fun {_} off h =>
    ((Slots.step d).actionCallAt _ (Or.inr (fun l => (off l).elim)) h run).1

/-- In ordinary mode there is no specialized resolution table
for this committed callable. This is independent of any type write. -/
structure ProbeScope (c : ScanCx) (b : St) : Prop where
  active : b.record = true
  within : b.within = some c.key
  free : (b.inMono || b.synthetic) = false → ∀ p, c.st.monoRes.get? (c.key,p) = none

theorem ProbeScope.atVisit {g m} {w : History g m c.st} {j q}
    (pos : At w j q) (key : q.key = c.key) (selected : roots c.st = .ok rs) :
    ProbeScope c q.start := by
  refine ⟨Pass.recordAt pos ?_,pos.owner.trans (congrArg some key),?_⟩
  · rw [recordingStartOfStable (w := w) (resolvedInputStability w)]; rfl
  intro off site
  rw [← key]
  apply Classical.byContradiction
  intro present
  obtain ⟨v,atV,hit⟩ := Option.bind_eq_some_iff.mp pos.position
  obtain ⟨ph⟩ := phases w
  have write := resolutionAt ph (BodyLimits.roots_spanInjective selected)
    (Pass.unique (BodyLimits.roots_distinctDeclarations selected)) (List.mem_of_getElem? atV) hit present
  have on := write.active
  rw [← write.mode,Mode.owner] at on
  simp only [Mode.ofState,off,Bool.false_eq_true,↓reduceIte] at on
  contradiction

theorem ProbeScope.move (scope : ProbeScope c b) (record : z.record = b.record)
    (mode : owner z = owner b) : ProbeScope c z := by
  obtain ⟨within,flags⟩ := Prod.mk.inj mode
  exact ⟨record.trans scope.active,within.trans scope.within,fun off => scope.free (flags.symm.trans off)⟩

theorem ProbeAt.ownerAt (checked : ProbeAt c e call z) (selected : roots c.st = .ok rs) :
    z.within = some c.key ∧ ((z.inMono || z.synthetic) = false →
      ∀ p, c.st.monoRes.get? (c.key,p) = none) := by
  obtain ⟨_,_,w,_,q,_,_,_,_,_,_,_,_,_,_,_,pos,key,_,_,_,entered,prev,read,probe⟩ := checked
  have mode : owner z = owner q.start := by
    cases entered
    have prior := beforeOwner prev
    exact (probeOwner probe).trans ((annotationOwner read).trans (prior.trans rfl))
  have base := ProbeScope.atVisit pos key selected
  obtain ⟨within,flags⟩ := Prod.mk.inj mode
  exact ⟨within.trans base.within,fun off => base.free (flags.symm.trans off)⟩

/-- The scanner looks at the method or path name. Even if another
checker visit writes at that site, a clear final slot retains this key. -/
theorem ProbeAt.resolved (checked : ProbeAt c e call z) (selected : roots c.st = .ok rs)
    (plain : draw? e = none) (site : keySite e = some sp) (clear : resolutionClash c sp = false) :
    BodyLimits.resolved c sp = some (.fn call.key) := by
  obtain ⟨_,record,unit,_,_,_,m,_,name,note⟩ := checked.signature selected plain
  cases Option.some.inj (name.symm.trans site)
  have post := (checked.later plain).resolutions
  have wrote := (Pass.Safe.noteRes _ _).run (b := true) note
  have active := wrote.record.symm.trans record
  have home := wrote.cur.symm.trans unit
  obtain ⟨within,flags⟩ := Prod.mk.inj (resOwner note)
  obtain ⟨key,free⟩ := ProbeAt.ownerAt (c := c) checked selected
  refine PathVisit.selected (c := c) (a := m) ?_ (fun off => free (flags.trans off) _) clear
  rw [← home]
  split
  · exact (Pass.ResFrame.specialized note active (by assumption) (within.symm.trans key)).later post
  exact (Pass.ResFrame.ordinary note active (Bool.eq_false_iff.mpr (by assumption))).later post

theorem DispatchGap.impossible (gap : DispatchGap c e) (selected : roots c.st = .ok rs)
    (plain : draw? e = none) : False := by
  obtain ⟨_,_,_,_,_,_,checked,_,_,_,_,site,_,clear,miss⟩ := gap
  exact miss (ProbeAt.resolved (c := c) checked selected plain site clear)

theorem ProbeGap.impossible {err act stmt} (gap : ProbeGap c err act stmt)
    (selected : roots c.st = .ok rs) : False := by
  cases gap with
  | binding gap plain =>
    exact DispatchGap.impossible (c := c) gap selected (plain rfl).1

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
