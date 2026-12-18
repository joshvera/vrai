import Pipeline.Surface.Tr.Whole.Records.BodyStmtRoleFair

/-! F0019, #440. Recover the formula registry before model lowering.
A direct body pays for its tail even when the watched pattern has no
resolution site. Queued methods are absent from the direct headers. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Guard.Observed.Model
open _root_.Surface
open BodyHistory BodyHistory.Slots BodyLimits.Occurrence

variable {c : Cx} {sp : Span} {g : Graph} {m : String} {w : History g m c.st}
  {rs : BodyLimits.RequestRoots c.st} {v : Visit} {q : BodyHistory.Block}

private theorem tailCharge (f : _root_.Surface.FnItem) (d : Nat) :
    Cost (Check.blockTail f.body).sp (BodyLimits.Occurrence.visit (d+1) (.block f.body)) 1 := by
  cases body : f.body with
  | mk ss tail s =>
    rw [blockSites]
    exact Cost.seq (i := 0) (growsList fun _ => growsStmt) (costRoot d tail)

/-- Test a putative self-reference at the tail's expression address.
Setup cannot support that body at its own paid tail. -/
private theorem directTail (ph : Phases w) (selected : BodyLimits.roots c.st = .ok rs)
    (mem : v ∈ ph.direct) (hit : blockAt v = some q) {name fair}
    (found : ph.defined.callables.get? name = some (.formula q.item fair (home v.job))) :
    q.item.body = default := by
  have direct : Slots.generated v.job = false := by
    have pos := List.mem_map_of_mem (f := BodyHistory.Visit.job) mem
    rw [(Pass.direct ph.calls).jobs] at pos
    obtain ⟨_,_,job⟩ := List.mem_map.mp pos
    rw [← job]; rfl
  have line := directLine ph (Pass.unique (BodyLimits.roots_distinctDeclarations selected)) mem
  let key : Address := ⟨home v.job,none,(Check.blockTail q.item.body).sp,none,none⟩
  have spent : 1 ≤ weight key.span (sourceFns c.st key.unit) :=
    (chosenFacts line hit (tailCharge q.item (checkDepth-1))).2 direct
  have inj := BodyLimits.roots_spanInjective selected
  have src : Rest key w.source := by
    apply startAt (k := quiet key) w.input rfl <;>
      rw [recordingStartOfStable (w := w) (resolvedInputStability w)]
    · exact inj
    · exact fun _ => spent
  have setup := BodyLayout.ConstantRows.setupSlots (a := quiet key) ph inj (fun _ => spent) src
  have prior := (BodyRecords.formulaLogAtModel ph selected).previous _ _ _ _ found
  rcases Good.formula (setup.calls name _ prior) with apart | empty
  · obtain ⟨d,x,y,run,eq⟩ := apart ⟨rfl,rfl⟩
    have charge := tailCharge q.item d x y run
    change y.count (pin key.span) = x.count (pin key.span) at eq
    change x.count (pin key.span) + 1 ≤ y.count (pin key.span) at charge
    omega
  · exact empty

theorem registryAtModel (ph : Phases w) (selected : BodyLimits.roots c.st = .ok rs)
    (mem : v ∈ w.visits) (hit : blockAt v = some q) (unit : c.unit = home v.job)
    (cost : ByRole.Cost sp (bodySites q.item) 1 .pattern) :
    Registry c sp ph.defined := by
  have log := BodyRecords.formulaLogAtModel ph selected
  refine ⟨⟨log.ledger,log.signatures,fun _ _ _ _ => id⟩,?_⟩
  intro name f fair j found
  by_cases same : j = home v.job
  · subst j
    have line := lines ph (Pass.unique (BodyLimits.roots_distinctDeclarations selected)) mem
    have listed := (BodyExpr.Registry.firstDrain ph (BodyExpr.Registry.registered ph)).1.2.2.2
      name f fair _ found
    by_cases own : f = q.item
    · subst f
      rw [ph.visits,List.append_assoc] at mem
      rcases List.mem_append.mp mem with direct | queued
      · exact .inr (directTail ph selected direct hit found)
      · rw [(line.block _ hit).2.1] at listed
        exact (BodyRecords.queuedUnlisted ph selected queued listed).elim
    have src := line.source
    rw [← (line.block _ hit).2.1] at src
    have out := Sites.outside (k := ByRole.pin sp .pattern)
      (BodyLimits.roots_spanInjective selected) line.unit src cost
    have zero : ByRole.Room sp (bodySites f) 0 .pattern :=
      Sites.otherSource out ((fromFile c.st _).subset listed) own
    exact .inl fun _ => ⟨checkDepth-1,zero.none ByRole.growsVisit⟩
  · exact .inl fun live => (same (live.1.trans unit)).elim

/-- Observe a unit beyond the source files to recover the ordinary
checker mode at model entry without reserving a source name. -/
theorem readyAtModel (ph : Phases w) (selected : BodyLimits.roots c.st = .ok rs)
    (owner : _root_.Surface.FnItem) : Ready c (modelFocus c 0) ph.defined := by
  let u := c.st.units.size
  let key := ordinaryName u default
  have init : State (key.home 0) w.source := by
    apply Slots.start w.input rfl
    intro j bound i _
    rw [recordingStartOfStable (w := w) (resolvedInputStability w)] at bound
    have off : ¬ (key.home j).live := fun live => (Nat.ne_of_lt bound) live.1
    apply HeaderSites.Budget.item (owner := owner)
    constructor <;> intro live <;> exact (off live).elim
  have declared := BodyLayout.ConstantRows.setupAway ph init (by
    intro name row x found value
    have lt := (BodyLayout.ConstantRows.assignmentItem ph found value).1
    exact .inr fun live => (Nat.ne_of_lt lt live.1).elim)
  have all := w.completed
  rw [ph.visits] at all
  obtain ⟨direct,queued⟩ := List.forall_mem_append.mp (List.forall_mem_append.mp all).1
  have early := BodyRecords.resolutionDirect ph declared (by
    intro j mem start
    have line := directLine ph (Pass.unique (BodyLimits.roots_distinctDeclarations selected)) mem
    exact BodyRecords.resolutionInactive (direct j mem) start (.inl (Nat.ne_of_lt line.unit)))
  have mode := (BodyRecords.resolutionDrain ph.first queued early).1.mode
  refine ⟨Want.resumeSources (Tables.inactive _ ?_) mode,backedOfReady (Sites.Ready.model ph)⟩
  intro j live
  have bad : none = some c.key := live.2
  contradiction

theorem modelInterval (ph : Phases w) (selected : BodyLimits.roots c.st = .ok rs)
    (mem : v ∈ w.visits) (hit : blockAt v = some q) (unit : c.unit = home v.job)
    (cost : ByRole.Cost sp (bodySites q.item) 1 .pattern)
    (lower : Walk c sp 0 (Check.lowerModel false)) :
    Interval c sp ph.defined ph.lowered := by
  have exit := (Pass.logs ph).2.1.unique
    (Pass.unique (BodyLimits.roots_distinctDeclarations selected))
  have registry := registryAtModel ph selected mem hit unit cost
  exact ((Walk.inUnit (j := 0) lower).steps ph.model exit.order registry
    (readyAtModel ph selected q.item)).2

/-- Source charges suffice for setup. The model walk additionally
uses the selected job to separate the watched match from every formula. -/
theorem phaseInputs
    (setup : ∀ {sp g m} {h : History g m c.st} (ph : Phases h), BodyCharge c.st c.unit sp →
      Tables (site c sp) ph.declared ∧ Interval c sp h.source ph.declared)
    (lower : ∀ {sp}, Tables (site c sp) c.st → Walk c sp 0 (Check.lowerModel false)) :
    PhaseInputs c := by
  intro sp g m h rs ph selected job
  obtain ⟨decl,pre⟩ := setup ph (job.charge ph selected)
  exact ⟨decl,pre,modelInterval ph selected (List.mem_of_getElem? job.position)
    job.checked job.unit job.cost (lower (finalTables ph decl))⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Guard.Observed.Model
