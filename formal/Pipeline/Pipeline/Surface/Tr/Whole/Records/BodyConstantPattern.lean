import Pipeline.Surface.Tr.Whole.Records.BodyPatternMap

/-! F0019, #440. An assignment is checked outside any callable.
The caller's key still participates in lookup, so the proof needs
the pattern occurrence in the supplying expression. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.NamedDispatch
open _root_.Surface
open _root_.Surface.Check (St)
open BodyHistory BodyHistory.Slots
open BodyLimits (ScanCx)
open BodyLimits.Occurrence (exprSites)
open ConstantRows

variable {x e : Expr} {sp s loc : Span} {pat : Pattern} {dom : Domain}
  {bs : List Binder} {c : ScanCx} {seq : Bool} {filter : Option Expr}

/-- A pattern in the expression, independently of its inferred type,
of the recording tables and of the scanner's visit order. -/
def PatternSite (x : Expr) (sp : Span) : Prop :=
  ∀ k : FocusFor .pattern, Good k x → k.marked sp

theorem PatternSite.cost (site : PatternSite x sp) :
    ByRole.Cost sp (exprSites x) 1 .pattern := by
  let k : FocusFor .pattern := ⟨⟨0,none,sp,none,none⟩,⟨0,none,false,false⟩⟩
  intro left right run
  have le := ByRole.growsVisit (sp := sp) (role := .pattern) left right run
  apply Nat.lt_of_le_of_ne le
  intro eq
  have ok : Good k x := child.expr (d := checkDepth) (fun _ => ⟨left,right,run,eq.symm⟩)
  exact site k ok ⟨rfl,rfl⟩ rfl

theorem PatternSite.collection (hit : Binder.mk pat dom loc ∈ bs) :
    PatternSite (.mk (BinderVisit.collect seq e bs filter) s) pat.sp := by
  intro k good
  have rows : Good k bs := by
    cases seq <;> exact good.decompose.2.2.1
  exact (rows _ hit).1

theorem PatternSite.quantifier {op body} (hit : Binder.mk pat dom loc ∈ bs) :
    PatternSite (.mk (.quant op bs body) s) pat.sp := by
  intro k good
  exact (good.decompose.2.1 _ hit).1

theorem PatternSite.map {key} (hit : Binder.mk pat dom loc ∈ bs) :
    PatternSite (.mk (.mapOf key e bs) s) pat.sp := by
  intro k good
  exact (good.decompose.2.2.2 _ hit).1

variable {g : Graph} {model : String} {st : St} {hist : History g model st}
  {phase : Phases hist} {key : String} {row : Check.ConstDef}
  {rs : BodyLimits.RequestRoots st} {idx : Nat} {q : BodyHistory.Block}

/-- An ordinary assignment has no owner to compare with the callable.
Instead the assignment and the selected caller cannot both spend this
pattern occurrence. -/
theorem PatternSite.absent (site : PatternSite x sp)
    (visit : ConstantRows.Visit st phase.declared key row x)
    (selected : BodyLimits.roots st = .ok rs) (assigned : row.value = some x)
    (caller : At hist idx q) (state : c.st = st)
    (owner : c.key = q.key) (unit : c.unit = row.valueUnit) :
    c.st.monoPat.get? (c.key,c.unit,sp.lo,sp.hi) = none := by
  obtain ⟨_,mem,hit⟩ := Option.bind_eq_some_iff.mp caller.position
  rw [state,owner,unit]
  exact visit.patternAbsent selected assigned site.cost (List.mem_of_getElem? mem) hit

theorem PatternSite.read {a m : St} {t : Check.Ty} (site : PatternSite x sp)
    (visit : ConstantRows.Visit st phase.declared key row x)
    (selected : BodyLimits.roots st = .ok rs) (assigned : row.value = some x)
    (caller : At hist idx q) (state : c.st = st)
    (owner : c.key = q.key) (unit : c.unit = row.valueUnit)
    (note : (Check.notePat sp t).run a = .ok ((),m))
    (known : BinderPath.Recording c m) (later : Pass.During m c.st)
    (clean : BodyLimits.typeSite c sp .pattern = .ok ()) :
    c.patTyRec c.unit sp = some t :=
  BodyQuant.patternLookupAt note known.active known.home known.owner later.patterns
    (fun _ => site.absent visit selected assigned caller state owner unit) clean

open Operand

/-- Comprehension domains are checked under the assignment's own unit,
before the filter and projection. Return the actual post-write state
and the type of the selected domain, with no owner premise. -/
theorem constantCollectionRead {prior rest : List Binder}
    (visit : ConstantRows.Visit st phase.declared key row
      (.mk (BinderVisit.collect seq e bs filter) s))
    (selected : BodyLimits.roots st = .ok rs)
    (assigned : row.value = some (.mk (BinderVisit.collect seq e bs filter) s))
    (caller : At hist idx q) (state : c.st = st)
    (owner : c.key = q.key) (unit : c.unit = row.valueUnit)
    (split : bs = prior ++ .mk pat dom loc :: rest)
    (clean : BodyLimits.typeSite c pat.sp .pattern = .ok ()) :
    ∃ d b t a m, (BinderPath.domainAt d seq dom).run b = .ok (t,a) ∧
      (Check.notePat pat.sp t).run a = .ok ((),m) ∧ m.within = none ∧
      Pass.During m c.st ∧ c.patTyRec c.unit pat.sp = some t := by
  obtain ⟨_,run⟩ := ValueRun.full visit.run
  obtain ⟨valid,good⟩ := visit.indices
  obtain ⟨pass,_⟩ := run.progressOwner
  have start := visit.prefixMode (BodyLimits.roots_spanInjective selected) c.key
  have within : (entering visit.before row).within = none := start.within
  have known : BinderPath.Recording c (entering visit.before row) := by
    refine ⟨pass.record.symm.trans visit.active,unit.symm,?_,fun _ _ => .inl within⟩
    have off : ((entering visit.before row).inMono || (entering visit.before row).synthetic) = false := by
      unfold entering
      simp only [start.instance_,start.synthetic]
      rfl
    intro on
    exact nomatch (off.symm.trans on)
  obtain ⟨d,_,_,_,body,finish⟩ := StatementSlot.checkedBody run
  obtain ⟨_,path⟩ := BinderPath.collectionRun valid good (b := entering visit.before row) rfl body
  have last : Pass.During visit.after c.st := state.symm ▸ visit.later
  have loop := path.loop known (finish.trans last)
  obtain ⟨_,_,_,_,_,pre,domain,_⟩ := loop.recorded split
  obtain ⟨_,note,record,same,later⟩ := loop.afterDomain split pre domain
  have hit : Binder.mk pat dom loc ∈ bs := split.symm ▸ List.mem_append_right _ (.head _)
  have site := PatternSite.collection (seq := seq) (s := s) (e := e) (filter := filter) hit
  exact ⟨_,_,_,_,_,domain,note,same.trans within,later,
    site.read visit selected assigned caller state owner unit note record later clean⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout.NamedDispatch
