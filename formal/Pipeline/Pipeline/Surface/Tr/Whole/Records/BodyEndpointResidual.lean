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
  ∃ name, BodyLimits.resolved c pos = some (.fn name) ∧ signature (c.st.callables.get? name) = none

theorem UnsignedRead.notSeparate (read : UnsignedRead c pos)
    (hc : Check.checkModel g m true = .ok c.st) (selected : roots c.st = .ok rs) :
    ¬ Separate c.st c.unit pos := by
  rintro apart
  obtain ⟨hist⟩ := checkedHistory hc
  obtain ⟨phase⟩ := phases hist
  obtain ⟨_,hit,miss⟩ := read
  exact siteSignature phase selected apart ((apart.read hist selected).symm.trans hit) miss

theorem DispatchSite.unsigned (site : DispatchSite kind pos)
    (hc : Check.checkModel g m true = .ok c.st) (selected : roots c.st = .ok rs)
    (gap : Frontier err j (.job c n (.value (.mk kind s)))) :
    Located c pos err ∧ UnsignedRead c pos := by
  obtain ⟨loc,atLoc,issue⟩ := gap.compoundIssue site.compound
  have miss : Requirements.CallGap c pos loc := by
    cases site with
    | member hit =>
      cases hit with
      | field => exact Requirements.fieldGap issue
      | method => exact Requirements.methodGap issue
    | call => exact Requirements.callGap (.inl ⟨_,rfl⟩) issue
    | specialized => exact Requirements.callGap (.inr ⟨_,_,_,rfl⟩) issue
  obtain ⟨_,read,absent,rfl⟩ := miss.missingSignature hc selected
  exact ⟨atLoc,_,read,absent⟩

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
