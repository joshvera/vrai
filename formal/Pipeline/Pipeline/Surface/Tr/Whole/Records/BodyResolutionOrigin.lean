import Pipeline.Surface.Tr.Whole.Records.BodySlotChain

/-! F0019, #440. Trace a specialized resolution back through both
queue drains, model lowering and the direct declaration checks.
Other names in the selected instance need not be absent. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.Slots
open _root_.Surface
open _root_.Surface.Check (St)
open Pass (NameSite)

variable {g : Graph} {m : String} {st s t : St} {w : History g m st}
  {xs : List Visit} {v : Visit} {q : Block} {key : String} {site : NameSite}

/-- The type address is above every callable home. Only the resolution
site is live, even for a body that writes to the same byte range. -/
private def watch (st : St) (key : String) (site : NameSite) : Address :=
  {reserve key with unit := st.units.size, reserved := some (key,some site)}

private theorem watched :
    Vacant (some (key,some site)) s ↔ s.monoRes.get? (key,site) = none := by
  constructor
  · exact fun h => (h _ rfl _ (fun _ eq => (Option.some.inj eq).symm)).1
  · intro h k same p allowed
    have eq : key = k := Option.some.inj same
    subst k
    exact ⟨by rwa [← allowed site rfl],by intro bad; contradiction⟩

/-- An actual transition from absent to present, before the checker
restores its caller scope. This includes synthetic law copies. -/
structure ResolutionWrite (v : Visit) (q : Block) (site : NameSite) : Prop where
  mode : Mode.ofState q.start = localMode v.job q.key
  active : (localMode v.job q.key).owner = some q.key
  empty : q.start.monoRes.get? (q.key,site) = none
  created : ∃ z, (checkBlock q.sig q.item).run q.start = .ok ((),z) ∧
    z.monoRes.get? (q.key,site) ≠ none

/-- Every new specialized name belongs to a resolution occurrence in
this block. The checker may also inspect declarations, but their home
scope cannot write to the current specialization. -/
theorem ResolutionWrite.occurrence {u : Nat} {sp : Span}
    (write : ResolutionWrite v q (u,sp.lo,sp.hi)) :
    q.start.cur = u ∧ ¬ ByRole.Apart sp (bodySites q.item) .resolution := by
  let a : Address := ⟨u,some q.key,sp,none,none⟩
  let k : FocusAt true := ⟨a,localMode v.job q.key⟩
  have initial : State k q.start := by
    refine ⟨Tables.inactive _ (fun _ h => nomatch h.2),write.mode,?_,.free,fun _ h => nomatch h⟩
    exact write.empty
  obtain ⟨z,run,created⟩ := write.created
  have needed : ¬ Good k q.item.body := by
    intro away
    have saved := (Safe.checkBlock away initial run).1.protectedSite
    exact created saved
  constructor
  · apply Classical.byContradiction
    intro bad
    apply needed
    exact .inl fun live => (bad ((congrArg Mode.cur write.mode).trans live.1)).elim
  · exact fun apart => needed (.inl fun _ => ⟨checkDepth - 1,apart⟩)

theorem ResolutionWrite.source (write : ResolutionWrite v q site)
    (line : Line st v) (hit : blockAt v = some q) :
    q.start.cur < st.units.size ∧ q.item ∈ sourceFns st q.start.cur := by
  have unit := (congrArg Mode.cur write.mode).trans (modeUnit _ _)
  change q.start.cur = home v.job at unit
  rw [unit,(line.block q hit).2.1]
  exact ⟨line.unit,line.source⟩

/-- Watch the ordinary name table at the same unit and span as a
specialized write. Entering another file changes only the active unit. -/
def ordinaryName (u : Nat) (sp : Span) : FocusAt true :=
  ⟨⟨u,none,sp,none,none⟩,⟨0,none,false,false⟩⟩

open BodyLimits.Occurrence
open BodyLayout.ConstantRows

/-- The source item that paid for the specialized write leaves no
resolution occurrence in any other item of the same file. -/
theorem ResolutionWrite.otherItem {u : Nat} {sp : Span} {i : Item}
    (write : ResolutionWrite v q (u,sp.lo,sp.hi)) (line : Line st v)
    (hit : blockAt v = some q) (inj : BodyLimits.SpanInjective st)
    (mem : i ∈ st.units[u]!.file.items) (away : q.item ∉ functions i) :
    ByRole.Room sp (itemSites i) 0 .resolution := by
  obtain ⟨same,used⟩ := write.occurrence (sp := sp)
  obtain ⟨lt,source⟩ := write.source line hit
  rw [same] at lt source
  obtain ⟨j,decl,owns⟩ := List.mem_flatMap.mp source
  refine separateAt (fun _ => ByRole.growsItem) (ByRole.fileRoom inj lt sp)
    decl ?_ mem (fun eq => away (eq ▸ owns))
  exact fun zero => used ((ByRole.itemRoom zero _ owns).none ByRole.growsVisit)

/-- This applies to the whole assignment pass, including assignments
earlier than the selected constant and imports from other units. -/
theorem ResolutionWrite.assignment {u : Nat} {sp : Span} {name : String}
    {row : Check.ConstDef} {x : Expr} (write : ResolutionWrite v q (u,sp.lo,sp.hi))
    (p : Phases w) (line : Line st v) (hit : blockAt v = some q)
    (inj : BodyLimits.SpanInjective st) (found : st.consts.get? name = some row)
    (value : row.value = some x) :
    Good ((ordinaryName u sp).home row.valueUnit) x := by
  obtain ⟨_,i,mem,src⟩ := assignmentItem p found value
  apply child.expr (d := checkDepth)
  intro live
  have same : row.valueUnit = u := live.1
  subst u
  have room := write.otherItem (sp := sp) line hit inj mem (by cases src <;> simp [functions])
  exact (src.roomAt room).none ByRole.growsVisit

/-- A resolution written by this body stays absent from the ordinary
table throughout the declaration pass when the headers are disjoint. -/
theorem ResolutionWrite.throughAssignments {u : Nat} {sp : Span}
    (write : ResolutionWrite v q (u,sp.lo,sp.hi))
    (p : Phases w) (line : Line st v) (hit : blockAt v = some q)
    (inj : BodyLimits.SpanInjective st)
    (start : State ((ordinaryName u sp).home 0) w.source) :
    p.declared.resAt.get? (u,sp.lo,sp.hi) = none := by
  have held := setupAway p start (fun _ _ _ found value =>
    write.assignment (sp := sp) p line hit inj found value)
  exact held.protectedSite

private theorem keepVisitSite (line : Line st v) (run : Completed v)
    (away : ∀ b, blockAt v = some b → b.key = key → ¬ ResolutionWrite v b site)
    (input : Rest (watch st key site) v.before) : Rest (watch st key site) v.after := by
  refine (transferOpen (out := watch st key site) (fact := True) input run
    (fun _ => ⟨rfl,trivial⟩) ?_).1
  intro b hit before free z done
  let k : Focus := ⟨suspend (watch st key site),localMode v.job b.key⟩
  have good : Good k b.item.body := by
    left
    intro live
    have same : (localMode v.job b.key).cur = st.units.size := live.1
    rw [modeUnit] at same
    exact False.elim ((Nat.ne_of_lt line.unit) same)
  refine ⟨(Safe.checkBlock good before done).1,?_,trivial⟩
  by_cases on : (localMode v.job b.key).owner = some key
  · have eq := forcedKey on
    subst key
    apply watched.mpr
    exact Classical.byContradiction fun bad =>
      away b hit rfl ⟨before.mode,on,watched.mp free,z,done,bad⟩
  have off : Outside (watch st key site).reserved k.mode := by
    intro name eq
    cases Option.some.inj (show some key = some name from eq)
    exact on
  exact (Safe.checkBlock (k := ⟨watch st key site,k.mode⟩) good (before.resume off free) done).1.vacant

private theorem Chain.keepSite (trace : Chain s t xs)
    (jobs : ∀ v ∈ xs, Line st v ∧ Completed v ∧
      ∀ q, blockAt v = some q → q.key = key → ¬ ResolutionWrite v q site)
    (input : Rest (watch st key site) s) : Rest (watch st key site) t := by
  induction trace with
  | stop link => exact link _ input
  | next link _ ih =>
    obtain ⟨line,run,away⟩ := jobs _ (.head _)
    exact ih (fun j mem => jobs j (.tail _ mem)) (keepVisitSite line run away (link _ input))

theorem resolutionOrigin (p : Phases w) (inj : BodyLimits.SpanInjective st)
    (uniq : Pass.Unique st) (present : st.monoRes.get? (key,site) ≠ none) :
    ∃ v ∈ w.visits, ∃ q, blockAt v = some q ∧ q.key = key ∧ ResolutionWrite v q site := by
  apply Classical.byContradiction
  intro miss
  let a := watch st key site
  have source : Rest a w.source := by
    apply startAt (k := quiet a) w.input rfl
    · rw [recordingStartOfStable (w := w) (resolvedInputStability w)]
      exact inj
    · intro bad; contradiction
  have first := BodyLayout.ConstantRows.setupSlots (a := quiet a) p inj
    (by intro bad; contradiction) source
  have last := (sequence p).keepSite (st := st) (key := key) (site := site)
    (fun j mem => ⟨lines p uniq mem,w.completed j mem,fun b hit eq wrote =>
      miss ⟨j,mem,b,hit,eq,wrote⟩⟩) first
  exact present (watched.mp last.vacant)

/-- Visit-key uniqueness pins the write to the selected callable,
even if other specializations checked the same source body. -/
theorem resolutionAt (p : Phases w) (inj : BodyLimits.SpanInjective st)
    (uniq : Pass.Unique st) (mem : v ∈ w.visits) (hit : blockAt v = some q)
    (present : st.monoRes.get? (q.key,site) ≠ none) : ResolutionWrite v q site := by
  obtain ⟨j,other,b,body,eq,wrote⟩ := resolutionOrigin p inj uniq present
  have name := ((lines p uniq other).block _ body).1
  cases sameVisit p uniq other mem (name.symm.trans (eq.trans ((lines p uniq mem).block _ hit).1))
  cases Option.some.inj (body.symm.trans hit)
  exact wrote

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.Slots
