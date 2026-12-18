import Pipeline.Surface.Tr.Whole.Records.BodyArmSource
import Pipeline.Surface.Tr.Whole.Records.BodyPatternReplay
import Pipeline.Surface.Tr.Whole.Records.BodyVisits

/-! F0019, #440. Follow the checker through each top-level alternative,
including the temporary scopes around the later alternatives. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open _root_.Surface.Check (St M IPat)
open BodyHistory
open BodyHistory.Index (Good Bound)
open BodyHistory.Pass (Tables)
namespace PatternReplay

inductive Siblings (d : Nat) (t : Check.Ty) : List Pattern → St → St → Prop where
  | nil : Siblings d t [] s s
  | cons (enter : Check.enter.run s = .ok ((),a))
      (check : (Check.patternAt d p t none).run a = .ok (v,b))
      (leave : Check.leave.run b = .ok ((),u))
      (more : Siblings d t ps u z) : Siblings d t (p :: ps) s z

variable {b z : St} {d : Nat} {t : Check.Ty} {q : Pattern} {qs : List Pattern}
  {sp : Span} {ip : IPat}

private theorem checks {α} {xs : List α} {f : α → Unit → M (ForInStep Unit)}
    {r : Unit} (each : ∀ x a s y u, (f x a).run s = .ok (y,u) → s = u)
    (run : (forIn xs () f).run b = .ok (r,z)) : b = z := by
  induction xs generalizing r with
  | nil => cases run; rfl
  | cons x xs ih =>
    rw [List.forIn_cons] at run
    obtain ⟨v,u,head,rest⟩ := bindRun run
    cases each _ _ _ _ _ head
    cases v with
    | done => cases rest; rfl
    | yield a => cases a; exact ih rest

private theorem branches {xs : List Pattern} {acc out : List IPat}
    {f : Pattern → List IPat → M (ForInStep (List IPat))}
    (each : ∀ p ys s y u, (f p ys).run s = .ok (y,u) →
      ∃ next a v b, y = .yield next ∧ Check.enter.run s = .ok ((),a) ∧
        (Check.patternAt d p t none).run a = .ok (v,b) ∧ Check.leave.run b = .ok ((),u))
    (run : (forIn xs acc f).run b = .ok (out,z)) : Siblings d t xs b z := by
  induction xs generalizing acc b with
  | nil => cases run; exact .nil
  | cons p xs ih =>
    rw [List.forIn_cons] at run
    obtain ⟨v,u,head,rest⟩ := bindRun run
    obtain ⟨_,_,_,_,rfl,en,chk,ex⟩ := each _ _ _ _ _ head
    exact .cons en chk ex (ih rest)

private theorem orRun (run : (Check.patternAt (d+1) (.mk (.or (q::qs)) sp) t none).run b = .ok (ip,z)) :
    ∃ v u, (Check.patternAt d q t none).run b = .ok (v,u) ∧ Siblings d t qs u z := by
  rw [Check.patternAt.eq_def] at run
  dsimp only at run
  obtain ⟨_,_,read,rest⟩ := bindRun run
  cases read
  obtain ⟨v,u,head,rest⟩ := bindRun rest
  obtain ⟨_,_,read,rest⟩ := bindRun rest
  cases read
  obtain ⟨_,_,unique,rest⟩ := bindRun rest
  have eq := checks (run := unique) (by
    rintro ⟨_,_⟩ _ _ _ _ h
    dsimp only at h
    split at h <;> first | contradiction | cases h; rfl)
  cases eq
  obtain ⟨out,_,loop,last⟩ := bindRun rest
  cases last
  refine ⟨v,u,head,branches ?_ loop⟩
  intro p ys s y m ok
  obtain ⟨_,_,inside,last⟩ := bindRun ok
  cases last
  obtain ⟨a,w,en,check,ex⟩ := scopeRun inside
  obtain ⟨v,_,hit,rest⟩ := bindRun check
  obtain ⟨_,_,read,rest⟩ := bindRun rest
  cases read
  obtain ⟨_,_,names,last⟩ := bindRun rest
  cases last
  have eq := checks (run := names) (by
    rintro ⟨_,_⟩ _ _ _ _ h
    dsimp only at h
    split at h <;> first | contradiction | cases h; rfl)
  cases eq
  exact ⟨_,_,_,_,rfl,en,erase hit,ex⟩

variable {a : Cx}

private def Proven (a : Cx) (d : Nat) (t : Check.Ty) :=
  ∀ {p b ip z}, (Check.patternAt d p t none).run b = .ok (ip,z) →
    Index.State (Index.extent b) b → Good (Index.extent b) t →
    b.cur = a.unit → Tables z a.st → ∀ r, ArmPlan.Alternative p r → PatternKnown a r t

private theorem siblingsKnown (ih : Proven a d t)
    (siblings : Siblings d t qs b z)
    (state : Index.State (Index.extent b) b) (valid : Good (Index.extent b) t)
    (unit : b.cur = a.unit) (later : Tables z a.st) :
    Tables b a.st ∧ ∀ p ∈ qs, ∀ r, ArmPlan.Alternative p r → PatternKnown a r t := by
  induction siblings with
  | nil => exact ⟨later,by intro _ h; contradiction⟩
  | cons enter check leave _ more =>
    obtain ⟨enterLe,entered,_⟩ := Index.Safe.enter (Index.Extent.refl _) state enter
    have ty := Bound.more enterLe valid
    obtain ⟨le,checked,_⟩ := (Index.step d).patternAt _ _ none ty Good.none
      (Index.Extent.refl _) entered check
    obtain ⟨exitLe,exited,_⟩ := Index.Safe.leave (Index.Extent.refl _) checked leave
    have eff := ((Pass.step d).patternAt _ _ _).progress (b := true) check
    have pre := Pass.Safe.enter.progress (b := true) enter
    have finish := Pass.Safe.leave.progress (b := true) leave
    obtain ⟨after,tail⟩ := more exited (Bound.more exitLe (Bound.more le ty))
      (finish.cur.trans (eff.cur.trans (pre.cur.trans unit))) later
    have outside := (finish.tables rfl).trans after
    refine ⟨?_,?_⟩
    · exact (pre.tables rfl).trans ((eff.tables rfl).trans outside)
    intro p mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ih check entered ty (pre.cur.trans unit) outside
    exact tail p mem

theorem alternatives {cx : BodyLimits.ScanCx} {names}
    (reg : BodyStmt.Guard.Registry cx.st)
    (state : Index.State (Index.extent b) b) (valid : Good (Index.extent b) t)
    (run : (Check.patternAt d q t names).run b = .ok (ip,z))
    (unit : b.cur = cx.unit) (later : Tables z cx.st)
    (ready : cx.unit < cx.st.units.size ∧ cx.st.opaqueTys = []) :
    ArmPlan.AlternativesKnown cx t q := by
  suffices h : Proven cx.toCx d t from h (erase run) state valid unit later
  clear run state valid unit later
  induction d with
  | zero =>
    intro p b ip z h
    rw [Check.patternAt.eq_def] at h
    contradiction
  | succ d ih =>
    intro p b ip z h start ty cur post r alt
    cases alt with
    | here => exact known reg start ty h cur post ready
    | @or ps _ _ _ mem alt =>
      cases ps with
      | nil => contradiction
      | cons q qs =>
        obtain ⟨_,_,head,rest⟩ := orRun h
        obtain ⟨le,mid,_⟩ := (Index.step d).patternAt _ _ none ty Good.none
          (Index.Extent.refl _) start head
        have eff := ((Pass.step d).patternAt _ _ _).progress (b := true) head
        obtain ⟨after,tail⟩ := siblingsKnown ih rest mid (Bound.more le ty) (eff.cur.trans cur) post
        intro fuel loc kind why
        rcases List.mem_cons.mp mem with rfl | mem
        · exact ih head start ty cur after _ alt why
        exact tail _ mem _ alt why

end PatternReplay

/-- Arm order can differ from source order during type inference.
Use the state at each actual pattern visit. -/
theorem MatchGap.checked {c : BodyLimits.ScanCx} {p : BodyLimits.Problem}
    {x : Expr} {xs : List Arm} {t : Check.Ty}
    (gap : MatchGap c p x xs) (read : BodyLimits.typed c x.sp = some t)
    (reg : BodyStmt.Guard.Registry c.st)
    (ready : c.unit < c.st.units.size ∧ c.st.opaqueTys = [])
    (visits : ∀ q e site, Arm.mk q e site ∈ xs → ∃ d b ip z,
      (Check.patternAt d q t none).run b = .ok (ip,z) ∧
      Index.State (Index.extent b) b ∧ Good (Index.extent b) t ∧
      b.cur = c.unit ∧ Tables z c.st) : False := by
  apply gap.excludes read
  intro q e site mem
  obtain ⟨_,_,_,_,run,state,valid,unit,later⟩ := visits q e site mem
  exact PatternReplay.alternatives reg state valid run unit later ready

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
