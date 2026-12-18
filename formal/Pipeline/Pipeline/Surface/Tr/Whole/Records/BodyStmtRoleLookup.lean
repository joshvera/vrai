import Pipeline.Surface.Tr.Whole.Records.BodyStmtRoleTuple

/-! F0019, #440. Pair each scanner visit with the actual pattern check
and its recording intervals, including the prefixes of nested payloads. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.MatchRhs
open _root_.Surface
open _root_.Surface.Check (St)
open BodyHistory
open BodyHistory.Index (Good Bound)
open Guard.Observed

variable {cx : Cx} {n d : Nat} {b m z : St} {t : Check.Ty}
  {qs : List (_root_.Surface.Pattern × Check.Ty)} {pats : List Check.IPat}

/-- Only already allocated type rows must survive into the final
recording. Constructor names can change across declarations. -/
def TypeRows (cx : Cx) (b : St) : Prop :=
  ∀ i, i < b.types.size → cx.st.types[i]? = b.types[i]?

theorem TypeRows.before (last : TypeRows cx z) (visit : Pass.Tables b z) :
    TypeRows cx b :=
  fun i lt => (last i (Nat.lt_of_lt_of_le lt visit.size)).trans (visit.rows i lt)

def ScannedLookup (cx : Cx) (d : Nat) : Prop :=
  ∀ {b z q t ip n level},
    (Check.patternAt d q t none).run b = .ok (ip,z) →
    Index.State (Index.extent b) b → Good (Index.extent b) t → TypeRows cx z →
    n+1 ≤ d → BodyLimits.pattern cx false n t q = .ok () →
    ReplayAt cx b q t level → ArmIntervals cx d b z q → Guard.Lookups cx d b q t

/-- The checker uses one depth for the whole list. The scanner spends
another unit for every earlier sibling. Carry the type rows backwards
from the end of the checked list before applying the head induction. -/
theorem scannedChildren (ih : ScannedLookup cx d)
    (checks : (Guard.checkList d qs).run b = .ok (pats,z))
    (state : Index.State (Index.extent b) b) (valid : Good (Index.extent b) qs)
    (last : TypeRows cx z) (fuel : n ≤ d) (budget : Guard.FieldBudget cx n qs) :
    TypeRows cx b ∧ Guard.Each d (ChildStep cx d) b qs := by
  unfold Guard.checkList at checks
  induction qs generalizing b pats n with
  | nil => cases checks; exact ⟨last,True.intro⟩
  | cons pair qs more =>
    obtain ⟨q,t⟩ := pair
    cases n with
    | zero => exact False.elim (Nat.not_lt_zero _ budget.1)
    | succ n =>
      obtain ⟨scan,rest⟩ := budget.cons
      rw [List.mapM_cons] at checks
      obtain ⟨ip,u,head,tail⟩ := bindRun checks
      obtain ⟨_,_,others,done⟩ := bindRun tail
      cases done
      dsimp only at head
      have ty := (Good.uncons valid).1.2
      obtain ⟨le,hs,_⟩ := (Index.step d).patternAt q t none ty Good.none
        (Index.Extent.refl _) state head
      obtain ⟨post,steps⟩ := more others hs (Bound.more le (Good.uncons valid).2)
        (Nat.le_of_succ_le fuel) rest
      rw [Guard.Each]
      refine ⟨post.before (((Pass.step d).patternAt q t none).tables head),?_,?_⟩
      · intro ip' u' level actual facts intervals
        rw [head] at actual
        cases actual
        exact ih head state ty post fuel scan facts intervals
      · intro ip' u' actual
        rw [head] at actual
        cases actual
        exact steps

section
variable {path : _root_.Surface.Path} {pos : Span} {i : Nat}
  {ps : List _root_.Surface.Pattern} {xs : Guard.Named} {us : List Check.Ty}
  {level : Nat} {ip : Check.IPat} {u v : St}

theorem scannedTuple (ih : ScannedLookup cx d)
    (run : (Check.patternAt (d+1) (.mk (.tuple ps) pos) (.tuple us) none).run b = .ok (ip,z))
    (state : Index.State (Index.extent b) b) (valid : Good (Index.extent b) (Check.Ty.tuple us))
    (last : TypeRows cx z) (fuel : n+1 ≤ d)
    (scan : BodyLimits.pattern cx false (n+1) (.tuple us) (.mk (.tuple ps) pos) = .ok ())
    (facts : ReplayAt cx b (.mk (.tuple ps) pos) (.tuple us) level)
    (window : ArmIntervals cx (d+1) b z (.mk (.tuple ps) pos)) :
    Guard.Lookups cx (d+1) b (.mk (.tuple ps) pos) (.tuple us) := by
  apply window.tupleLookups run facts
  rw [Check.patternAt.eq_def] at run
  simp only [Check.tupleTys?] at run
  split at run
  · contradiction
  obtain ⟨subs,m,checks,done⟩ := bindRun run
  cases done
  rw [BodyLimits.pattern.eq_def] at scan
  have budget := Guard.fieldBudget (s := pos) (n := n) (cost := 1)
    (a := cx) (qs := ps.zip us) scan
  exact (scannedChildren (pats := subs) ih checks state
    (Good.zip (Index.allList fun _ => trivial) (Good.tupleTy valid)) last
    (by omega) budget).2

private theorem resolvedInputs
    (state : Index.State (Index.extent b) b) (valid : Good (Index.extent b) t)
    (hit : (Check.resolveCtorAt d path (some t)).run b = .ok (some (t,i),u)) :
    Index.State (Index.extent u) u ∧
    Good (Index.extent u) (Guard.Observed.selectedFields u t i) := by
  obtain ⟨le,hu,_⟩ := (Index.step d).resolveCtorAt path (some t) (Good.some valid)
    (Index.Extent.refl _) state hit
  obtain ⟨_,_,values⟩ := Index.Safe.variantCtors t (Bound.more le valid) (Index.Extent.refl _) hu
    (Guard.variantRun (t := t) (s := u))
  exact ⟨hu,Good.fields (Good.bang (Good.getD values Good.nil) (Good.makeCtor Good.nil))⟩

private theorem namedTypes {fs : List Check.Field}
    (valid : Good (Index.extent u) fs) :
    Good (Index.extent u) (Guard.namedSites fs xs) := by
  intro r mem
  obtain ⟨⟨x,o⟩,_,found⟩ := List.mem_filterMap.mp mem
  cases read : fs.find? (·.name == x.text) with
  | none => simp [read] at found
  | some field =>
    simp [read] at found
    subst r
    exact ⟨trivial,Good.field (valid field (List.mem_of_find?_eq_some read))⟩

private theorem TypeRows.pattern
    {p : _root_.Surface.Pattern}
    (last : TypeRows cx z) (valid : Good (Index.extent b) t)
    (run : (Check.patternAt d p t none).run b = .ok (ip,z)) :
    ∀ id, t = .def_ id → cx.st.types[id]? = b.types[id]? := by
  rintro id rfl
  exact last.before (((Pass.step d).patternAt p _ none).tables run) id (Good.allocated valid)

theorem scannedPositional (ih : ScannedLookup cx d)
    (run : (Check.patternAt (d+1) (.mk (.positional path ps) pos) t none).run b = .ok (ip,z))
    (state : Index.State (Index.extent b) b) (valid : Good (Index.extent b) t)
    (last : TypeRows cx z) (fuel : n+1 ≤ d)
    (scan : BodyLimits.pattern cx false (n+1) t (.mk (.positional path ps) pos) = .ok ())
    (facts : ReplayAt cx b (.mk (.positional path ps) pos) t level)
    (window : ArmIntervals cx (d+1) b z (.mk (.positional path ps) pos)) :
    Guard.Lookups cx (d+1) b (.mk (.positional path ps) pos) t := by
  obtain ⟨i,u,v,site⟩ := positionalVisit run
  rw [Guard.Lookups]
  intro j a cs y actual rows
  refine window.positionalLookups run facts site valid (last.pattern valid run) ?_ actual rows
  intro fields
  obtain ⟨hs,typed⟩ := resolvedInputs state valid site.hit
  obtain ⟨pats,checks⟩ := site.checks
  rw [BodyLimits.pattern.eq_def] at scan
  simp only [fields] at scan
  have budget := Guard.fieldBudget (s := pos) (n := n) (cost := 2) (a := cx)
    (qs := ps.zip ((Guard.Observed.selectedFields u t i).map (fun f : Check.Field => f.ty))) scan
  have post : TypeRows cx v := by rw [site.write] at last; exact last
  exact (scannedChildren (pats := pats) ih checks hs
    (Good.zip (Index.allList fun _ => trivial) (Good.listMap typed fun _ h => Good.field h))
    post (by omega) budget).2

theorem scannedNamed {other : Bool} (ih : ScannedLookup cx d)
    (run : (Check.patternAt (d+1) (.mk (.named path xs other) pos) t none).run b = .ok (ip,z))
    (state : Index.State (Index.extent b) b) (valid : Good (Index.extent b) t)
    (last : TypeRows cx z) (fuel : n+1 ≤ d)
    (scan : BodyLimits.pattern cx false (n+1) t (.mk (.named path xs other) pos) = .ok ())
    (facts : ReplayAt cx b (.mk (.named path xs other) pos) t level)
    (window : ArmIntervals cx (d+1) b z (.mk (.named path xs other) pos)) :
    Guard.Lookups cx (d+1) b (.mk (.named path xs other) pos) t := by
  have row := last.pattern valid run
  rw [BodyLimits.pattern.eq_def] at scan
  have table : ∃ cs, cx.ctorInfo t = .ok cs := by
    cases hit : cx.lookupCtor t path with
    | none => simp [BodyLimits.constructorFields,hit] at scan
    | some value =>
      obtain ⟨_,_,_⟩ := value
      obtain ⟨cs,read,_⟩ := Guard.lookupIndex hit
      exact ⟨cs,read⟩
  obtain ⟨_,read⟩ := table
  obtain ⟨miss,variant⟩ := Guard.namedMisses valid row read
  obtain ⟨i,u,v,site⟩ := namedVisit run miss
  refine window.namedLookups run facts miss variant site valid row ?_
  intro fields
  obtain ⟨hs,typed⟩ := resolvedInputs state valid site.hit
  obtain ⟨pats,checks⟩ := site.checks
  simp only [fields] at scan
  have budget := Guard.fieldBudget (s := pos) (n := n) (cost := 2) (a := cx)
    (qs := Guard.namedSites (Guard.Observed.selectedFields u t i) xs) scan
  have post : TypeRows cx v := by rw [site.write] at last; exact last
  exact (scannedChildren (pats := pats) ih checks hs (namedTypes typed)
    post (by omega) budget).2

end

variable {a : St}

open Guard.Observed in
/-- Ordered path tests may bind a name or select a constructor. The
resolver result, including rollback, determines the end of the prefix. -/
theorem ArmIntervals.path {cx : Cx} {path : _root_.Surface.Path} {pos : Span}
    (outer : ArmIntervals cx (d+1) a m (.mk (.path path) pos)) :
    (∀ result r, (Guard.bare d path t).run a = .ok (result,r) →
      Interval cx pos (BodyEntry.recordingStart cx.st) r) ∧ Interval cx pos m cx.st := by
  have cost : Charged pos (.mk (.path path) pos) := fun _ => Guard.Observed.patternCost _
  obtain ⟨before,later⟩ := outer.outside pos cost
  obtain ⟨_,active,walks⟩ := outer.active
  have resolve := walks pos cost d (Nat.lt_succ_self _) path (some t)
  exact ⟨fun _ _ run => .seq before (bareInterval resolve run active),later⟩

/-- Every recursive request consumes a checker step and has its own
successful scan. A path has a spare step for the bare resolver. -/
theorem scannedLookup (cx : Cx) (d : Nat) : ScannedLookup cx d := by
  induction d with
  | zero => intro b z q t ip n level run state valid last fuel; omega
  | succ d ih =>
    intro b z q t ip n level run state valid last fuel scan facts window
    cases n with
    | zero => rw [BodyLimits.pattern.eq_def] at scan; contradiction
    | succ n =>
      have room := Nat.le_of_succ_le_succ fuel
      obtain ⟨kind,pos⟩ := q
      cases kind <;> try exact True.intro
      case tuple ps =>
        rw [Guard.Lookups]
        rintro us rfl
        have result := scannedTuple ih run state valid last room scan facts window
        rw [Guard.Lookups] at result
        exact result us rfl
      case positional =>
        rw [Guard.Lookups]
        intro j a cs y actual rows
        exact scannedPositional ih run state valid last room scan facts window actual rows
      case named => exact scannedNamed ih run state valid last room scan facts window
      case path path =>
        cases d with
        | zero => omega
        | succ d =>
          obtain ⟨before,after⟩ := window.path (t := t)
          apply pathOfIntervals run facts.active facts.unit facts.owner before after
            facts.replayed facts.clear
          intro i m hit name fs found
          exact Guard.resolvedFields valid (last.pattern valid run) hit found

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.MatchRhs
