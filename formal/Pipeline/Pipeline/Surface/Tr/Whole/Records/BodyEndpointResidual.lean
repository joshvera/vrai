import Pipeline.Surface.Tr.Whole.Records.BodyEndpointTagSchedule

/-! F0019, #440. A missing invocation must read a function without
a signature at the reported name. In a stored bound follow the first
writer, even if the reader is in a different specialization. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface BodyHistory NamedDispatch
open BodyLimits (ScanCx RequestRoots Problem roots)
open NamedDispatch.HeaderName.Lookup (Separate siteSignature)

variable {g : Graph} {m : String} {c : ScanCx} {rs : RequestRoots c.st}
  {i j n fuel : Nat} {e : Expr} {kind : ExprKind} {s pos : Span} {err : Problem}
  {key : String} {u : Nat} {adj : Bool}

def UnsignedRead (c : ScanCx) (pos : Span) :=
  BodyLimits.Failure.resolutionClash c pos = false ∧
  ∃ name, BodyLimits.resolved c pos = some (.fn name) ∧ signature (c.st.callables.get? name) = none

theorem UnsignedRead.notSeparate (read : UnsignedRead c pos)
    (hc : Check.checkModel g m true = .ok c.st) (selected : roots c.st = .ok rs) :
    ¬ Separate c.st c.unit pos := by
  rintro apart
  obtain ⟨hist⟩ := checkedHistory hc
  obtain ⟨phase⟩ := phases hist
  obtain ⟨_,_,hit,miss⟩ := read
  exact siteSignature phase selected apart ((apart.read hist selected).symm.trans hit) miss

theorem DispatchSite.unsigned (site : DispatchSite kind pos)
    (hc : Check.checkModel g m true = .ok c.st) (selected : roots c.st = .ok rs)
    (gap : Frontier err j (.job c n (.value (.mk kind s)))) :
    Located c pos err ∧ UnsignedRead c pos := by
  obtain ⟨loc,atLoc,issue⟩ := gap.compoundIssue site.compound
  have ready : BodyLimits.Failure.resolutionClash c pos = false ∧ Requirements.CallGap c pos loc := by
    cases site with
    | member hit =>
      cases hit with
      | field => exact ⟨(Requirements.fieldReady issue).1,Requirements.fieldGap issue⟩
      | method => exact ⟨(Requirements.methodReady issue).1,Requirements.methodGap issue⟩
    | @call p sp args =>
      obtain ⟨clean,_,miss⟩ := Requirements.callReady (p := p) (x := .mk (.path p) sp)
        (.inl ⟨_,rfl⟩) issue
      exact ⟨clean,miss⟩
    | @specialized p sp args ts mem =>
      obtain ⟨clean,_,miss⟩ := Requirements.callReady (p := p) (x := .mk (.genericPath p ts (some mem)) sp)
        (.inr ⟨_,_,_,rfl⟩) issue
      exact ⟨clean,miss⟩
  obtain ⟨_,read,absent,rfl⟩ := ready.2.missingSignature hc selected
  exact ⟨atLoc,ready.1,_,read,absent⟩

/-- A failed invocation cannot use a specialized name. The clean
ordinary entry was absent before model lowering and present at its
exit, even if more specializations were checked afterwards. -/
theorem UnsignedRead.origin {hist : History g m c.st} (read : UnsignedRead c pos)
    (p : Phases hist) (selected : roots c.st = .ok rs) :
    let site := (c.unit,pos.lo,pos.hi)
    ∃ name, signature (c.st.callables.get? name) = none ∧
      c.st.monoRes.get? (c.key,site) = none ∧ Pass.Uncontested c.st none site ∧
      c.st.resAt.get? site = some (.fn name) ∧ p.defined.resAt.get? site = none ∧
      p.lowered.resAt.get? site = some (.fn name) := by
  obtain ⟨clean,name,hit,missing⟩ := read
  change (c.st.monoRes.get? (c.key,c.unit,pos.lo,pos.hi)).orElse _ = _ at hit
  simp only [BodyLimits.Failure.resolutionClash,Std.HashMap.contains_eq_isSome_getElem?,
    ← Std.HashMap.get?_eq_getElem?] at clean
  cases row : c.st.monoRes.get? (c.key,c.unit,pos.lo,pos.hi) with
  | some value =>
    rw [row] at hit
    obtain ⟨_,mem,q,found,eq,write⟩ := Slots.resolutionOrigin p
      (BodyLimits.roots_spanInjective selected) (Pass.unique (BodyLimits.roots_distinctDeclarations selected))
      (Option.ne_none_iff_exists'.mpr ⟨value,row⟩)
    apply False.elim
    refine HeaderName.Lookup.specializedSignature p selected mem found write (.inl ?_) ?_ missing
    · rw [eq]
      simpa only [row,Option.isSome_some,↓reduceIte] using clean
    rw [eq,row]
    exact hit
  | none =>
    rw [row] at hit
    have free : Pass.Uncontested c.st none (c.unit,pos.lo,pos.hi) := by
      left
      simpa only [row,Option.isSome_none,Bool.false_eq_true,↓reduceIte] using clean
    exact ⟨name,missing,row,free,hit,HeaderName.Lookup.modelWrite p selected free hit missing⟩

open BodyHistory.Slots BodyLimits.Occurrence

private theorem apartOfNoCost {sites : Collect} (growth : ByRole.Grows pos sites .resolution)
    (exclude : ByRole.Cost pos sites 1 .resolution → False) :
    ByRole.Apart pos sites .resolution := by
  apply Classical.byContradiction
  intro overlap
  apply exclude
  intro a b run
  exact Nat.lt_of_le_of_ne (growth a b run) (fun same => overlap ⟨a,b,run,same.symm⟩)

/-- A missing signature rules out the resolution occurrence in
every committed block in this unit, including a generated method.
There is no assumption that the block preserved an empty slot. -/
theorem UnsignedRead.bodyApart {hist : History g m c.st} {v q}
    (read : UnsignedRead c pos) (p : Phases hist) (selected : roots c.st = .ok rs)
    (mem : v ∈ hist.visits) (hit : blockAt v = some q) (unit : home v.job = c.unit) :
    ByRole.Apart pos (bodySites q.item) .resolution := by
  apply apartOfNoCost ByRole.growsVisit
  intro paid
  have model := BodyRecords.modelExit p selected
    (HeaderName.Lookup.bodyAtModel p selected mem hit paid)
  obtain ⟨name,missing,_,_,_,_,written⟩ := read.origin p selected
  rw [← unit] at written
  exact (HeaderName.Lookup.lateBodies p selected).2.1 name (model.2.2.2.2 name written) missing

/-- The value unit of an assignment may differ from every caller.
It is the assignment occurrence that excludes the model write. -/
theorem UnsignedRead.assignmentApart {hist : History g m c.st} {row : Check.ConstDef}
    (read : UnsignedRead c pos) (p : Phases hist) (selected : roots c.st = .ok rs)
    (found : c.st.consts.get? key = some row) (assigned : row.value = some e)
    (unit : row.valueUnit = c.unit) : ByRole.Apart pos (exprSites e) .resolution := by
  apply apartOfNoCost ByRole.growsVisit
  intro paid
  have split := Separate.assignment p selected found assigned paid
  rw [unit] at split
  exact read.notSeparate hist.checked selected split

/-- Exclude the diagnostic name throughout the source trees that can
start a scan. A callee or constant can change the unit of the walk. -/
structure OutsideDispatch {st : Check.St} (hist : History g m st) (err : Problem) : Prop where
  body : ∀ {v q}, v ∈ hist.visits → blockAt v = some q →
    Good ((ordinaryName err.unit err.span).home (home v.job)) q.item.body
  assignment : ∀ {key row e}, st.consts.get? key = some row → row.value = some e →
    Good ((ordinaryName err.unit err.span).home row.valueUnit) e
  declaration : ∀ {u te}, DeclarationType st u te →
    Good ((ordinaryName err.unit err.span).home u) te

theorem UnsignedRead.outside {hist : History g m c.st} (read : UnsignedRead c pos)
    (p : Phases hist) (selected : roots c.st = .ok rs) (atSite : Located c pos err) :
    OutsideDispatch hist err := by
  constructor
  · intro v q mem hit
    rw [atSite.unit,atSite.site]
    exact .inl fun live => ⟨checkDepth-1,read.bodyApart p selected mem hit live.1⟩
  · intro key row e found assigned
    rw [atSite.unit,atSite.site]
    exact .inr fun live => ⟨checkDepth-1,read.assignmentApart p selected found assigned live.1⟩
  intro u te source
  rw [atSite.unit,atSite.site]
  refine .source fun live => ⟨checkDepth-1,?_⟩
  apply apartOfNoCost ByRole.growsVisit
  intro paid
  have split := source.separate hist selected paid
  rw [show u = c.unit from live.1] at split
  exact read.notSeparate hist.checked selected split

/-- A local failure needs a slot left unwritten by the actual
endpoint, a conflicting source of the lookup, and a missing signature.
The unit and owner refer to the writer in all three facts. -/
structure Inherited (c : ScanCx) (key : String) (e : Expr) (pos : Span) (err : Problem) : Prop where
  address : Located c pos err
  read : UnsignedRead c pos
  overlap : ¬ Separate c.st c.unit pos
  writer : ∃ d b z v, EndpointRun c key e d b z v ∧ Vacant e pos b z
  unprotected : ¬ WriterNames c e

theorem Inherited.outside (failure : Inherited c key e pos err)
    (hc : Check.checkModel g m true = .ok c.st) (selected : roots c.st = .ok rs)
    {te lo hi inc outer} (source : DeclarationType c.st c.unit te)
    (inside : HeaderName.Nested (.mk (.range lo hi inc) outer) te) (side : e = lo ∨ e = hi) :
    False := by
  obtain ⟨hist⟩ := checkedHistory hc
  obtain ⟨_,_,_,_,_,vacant⟩ := failure.writer
  obtain ⟨_,_⟩ := e
  exact failure.overlap (source.separate hist selected (inside.cost side vacant.cost checkDepth))

theorem ChildPath.dispatchFailure
    (hc : Check.checkModel g m true = .ok c.st) (selected : roots c.st = .ok rs)
    (stored : c.st.boundExprs.get? key = some (e,u,adj))
    (site : DispatchSite kind pos)
    (path : ChildPath i (.job (endpoint c key u) n (.value e)) j
      (.job (endpoint c key u) fuel (.value (.mk kind s))))
    (gap : Frontier err j (.job (endpoint c key u) fuel (.value (.mk kind s)))) :
    let a := endpoint c key u
    NameBoundary g m a i j (.job a fuel (.value (.mk kind s))) ∨ Inherited a key e pos err := by
  obtain ⟨_,_,_,_,writer⟩ := path.endpointRun hc stored gap
  obtain ⟨_,_,_,_,run,good,reg⟩ := writer.selectedValue selected
  have origin : NameSource (endpoint c key u) e := ⟨_,_,_,_,_,run,good,reg,.refl _⟩
  rcases path.endpointVisit origin hc selected gap with via | out
  · obtain ⟨_,_,issue⟩ := gap.compoundIssue site.compound
    have hole : Unwritten (endpoint c key u) (.mk kind s) pos :=
      site.unwritten (c := endpoint c key u) hc selected issue
    have lifted : Unwritten (endpoint c key u) e pos :=
      via.elim (fun eq => eq ▸ hole) (fun child => hole.child child)
    obtain ⟨address,read⟩ := site.unsigned (c := endpoint c key u) hc selected gap
    refine .inr ⟨address,read,read.notSeparate hc selected,⟨_,_,_,_,writer,lifted.writer writer selected⟩,?_⟩
    intro names
    have seen : WriterNames (endpoint c key u) (.mk kind s) :=
      via.elim (fun eq => eq.symm ▸ names) names.child
    exact seen.excludes hc selected site issue
  exact .inl out

/-- The recorded root suffices for binder presence, even on a receiver
checked twice. There is no need to assume preservation for all operands
or absence at implicit names. -/
theorem CompoundLookup.dispatch (lookup : CompoundLookup c n kind s err)
    (hc : Check.checkModel g m true = .ok c.st) (selected : roots c.st = .ok rs) :
    ∃ pos, MemberSite kind pos ∨
      ∃ p sp args, kind = .call (.mk (.path p) sp) args ∧ pos = p.span := by
  obtain ⟨_,_,why⟩ := lookup.source
  have entry := BinderPath.entryOfRoot lookup.root
  cases why with
  | field => exact ⟨_,.inl .field⟩
  | method => exact ⟨_,.inl .method⟩
  | call head =>
    rcases head with ⟨_,rfl⟩ | ⟨_,_,_,rfl⟩
    · exact ⟨_,.inr ⟨_,_,_,rfl,rfl⟩⟩
    exact (lookup.noSpecialized hc selected).elim
  | setOf miss =>
    obtain ⟨_,_,_,_,path,known,later⟩ := BinderPath.Entry.comprehensionPath (seq := false) entry
    exact ((path.loop known later).checkedPatterns.noGap hc miss).elim
  | seqOf miss =>
    obtain ⟨_,_,_,_,path,known,later⟩ := BinderPath.Entry.comprehensionPath (seq := true) entry
    exact ((path.loop known later).checkedPatterns.noGap hc miss).elim
  | mapOf miss => exact (entry.checkedMap.noGap hc miss).elim
  | quant miss =>
    obtain ⟨_,_,_,_,path,known,later⟩ := entry.quantifierPath
    exact ((path.loop known later).checkedPatterns.noGap hc miss).elim

variable {st : Check.St} {chosen : RequestRoots st} {leaf : Child}

/-- A committed compound failure is now confined to an ordinary
name or member. At a range keep the actual writer, and classify a
dispatch in its scope even when the key has several readers. -/
inductive Residual (g : Graph) (m : String) (st : Check.St)
    (cap j : Nat) (leaf : Child) (err : Problem) : Prop where
  | name {w : History g m st} {idx q kind sp n} {a : ScanCx} {pos}
      (caller : At w idx q) (state : a.st = st) (key : a.key = q.key)
      (same : leaf = .job a n (.value (.mk kind sp)))
      (lookup : CompoundLookup a n kind sp err)
      (plain : MemberSite kind pos ∨ ∃ p site args, kind = .call (.mk (.path p) site) args ∧ pos = p.span)
      (address : Located a pos err) (read : UnsignedRead a pos)
      (overlap : ¬ Separate a.st a.unit pos) (unframed : ¬ Framed a (.mk kind sp)) :
      Residual g m st cap j leaf err
  | bound {a : ScanCx} {k code u x adj f d b z v}
      (le : k ≤ cap) (state : a.st = st)
      (stored : st.boundExprs.get? code = some (x,u,adj))
      (writer : EndpointRun (endpoint a code u) code x d b z v)
      (path : ChildPath k (.job (endpoint a code u) f (.value x)) j leaf)
      (dispatch : ∀ {kind s pos fuel}, DispatchSite kind pos →
        leaf = .job (endpoint a code u) fuel (.value (.mk kind s)) →
        NameBoundary g m (endpoint a code u) k j leaf ∨ Inherited (endpoint a code u) code x pos err) :
      Residual g m st cap j leaf err

theorem RecursiveSite.residual (whereAt : RecursiveSite g m st i j leaf err)
    (hc : Check.checkModel g m true = .ok st) (selected : roots st = .ok chosen)
    (gap : Frontier err j leaf) (bad : leaf.run j = .error err) :
    Residual g m st i j leaf err := by
  cases whereAt with
  | @compound _ _ _ kind sp n a caller state key same lookup _ =>
    subst leaf
    subst st
    obtain ⟨pos,plain⟩ := lookup.dispatch hc selected
    have site : DispatchSite kind pos := by
      rcases plain with member | ⟨_,_,_,rfl,rfl⟩
      · exact .member member
      exact .call
    obtain ⟨address,read⟩ := site.unsigned hc selected gap
    exact .name caller rfl key rfl lookup plain address read (read.notSeparate hc selected)
      (fun seen => seen.noLookup hc selected lookup gap bad)
  | choice _ state _ _ trace miss =>
    obtain ⟨_,_,issue⟩ := miss
    exact (trace.noGap (state.symm ▸ hc) issue).elim
  | bound le state stored _ path =>
    subst st
    obtain ⟨_,_,_,_,writer⟩ := path.endpointRun hc stored gap
    refine .bound le rfl stored writer path ?_
    rintro kind s pos fuel site rfl
    exact path.dispatchFailure hc selected stored site gap

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
