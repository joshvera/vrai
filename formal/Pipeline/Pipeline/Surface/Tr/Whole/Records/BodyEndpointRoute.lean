import Pipeline.Surface.Tr.Whole.Records.BodyEndpointLiteral

/-! F0019, #440. Descend from a first writer to an arbitrary failing
job. Stay in the recorded interval until a constant, another bound or
a call changes source. The final job need not be a value in this unit. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface NamedDispatch
open BodyLimits (ScanCx Problem RequestRoots roots)

variable {g : Graph} {m : String} {c : ScanCx} {rs : RequestRoots c.st}
  {i j k n : Nat} {leaf child : Child} {err : Problem}
  {e : Expr} {kind : ExprKind} {s : Span}

def EndpointStep (g : Graph) (m : String) (c : ScanCx) (i j : Nat) (leaf : Child) :=
  (∃ k f y, k < i ∧ EndpointValue c c.st y ∧ ChildPath k (.job c f (.value y)) j leaf) ∨
    NameBoundary g m c i j leaf

theorem MemberChild.next (next : MemberChild c i j leaf) : EndpointStep g m c i j leaf := by
  rcases next with input | ⟨_,_,lt,body,rest⟩
  · exact .inl input
  exact .inr (.callee lt body rest)

theorem EndpointValue.binderStep (seen : EndpointValue c c.st e)
    (hc : Check.checkModel g m true = .ok c.st)
    (route : Requirements.BinderChild c e child)
    (path : ChildPath k child j leaf) (gap : Frontier err j leaf) :
    EndpointStep g m c (k+1) j leaf := by
  rcases seen.binderPath hc route path gap with ⟨_,_,_,le,input,tail⟩ |
      ⟨_,_,_,_,_,_,_,_,_,stored,writer,tail⟩
  · exact .inl ⟨_,_,_,Nat.lt_succ_of_le le,input,tail⟩
  exact .inr (.bound (Nat.lt_succ_self _) stored writer tail)

theorem EndpointValue.advance (seen : EndpointValue c c.st (.mk kind s))
    (hc : Check.checkModel g m true = .ok c.st) (selected : roots c.st = .ok rs)
    (edge : ChildEdge i (.job c n (.value (.mk kind s))) k child)
    (path : ChildPath k child j leaf) (gap : Frontier err j leaf) :
    EndpointStep g m c i j leaf := by
  have down : ChildPath i (.job c n (.value (.mk kind s))) j leaf := .down edge path
  have lt : j < i := by cases edge <;> exact Nat.lt_succ_of_le path.depthLE
  cases edge with
  | branch step =>
    cases step with
    | block => exact .inl (seen.branchPath .block down gap)
    | test | yes | no => exact .inl (seen.branchPath .branch down gap)
    | scrutinee | selected => exact .inl (seen.matchDescent down gap)
  | entry => exact .inl (seen.collection down gap)
  | operand form step =>
    cases form with
    | digits => cases step
    | projection | unary =>
      obtain ⟨_,_,less,hit,tail⟩ := seen.single (by constructor) down gap
      exact .inl ⟨_,_,_,less,hit,tail⟩
    | index => exact .inl (seen.paired (.inl rfl) down gap)
    | range => exact .inl (seen.paired (.inr ⟨_,rfl⟩) down gap)
    | binary => exact .inl (seen.operator down gap)
  | member => exact .inl (seen.operator down gap)
  | path _ step => exact .inr (step.nameBoundary hc path gap)
  | record step =>
    obtain ⟨_,_,_,hit,tail⟩ := seen.recordPath (.record step) path gap
    exact .inl ⟨_,_,_,Nat.lt_succ_self _,hit,tail⟩
  | compound form need _ =>
    cases form with
    | field | method =>
      rcases seen.memberPath hc selected (by constructor) down gap with next | ⟨eq,_⟩
      · exact next.next
      exact (Nat.ne_of_lt lt eq).elim
    | call =>
      rcases seen.callPath hc selected down gap with next | ⟨eq,_⟩
      · exact next.next
      exact (Nat.ne_of_lt lt eq).elim
    | setOf => exact seen.binderStep hc (Requirements.projectChildren (seq := false) need) path gap
    | seqOf => exact seen.binderStep hc (Requirements.projectChildren (seq := true) need) path gap
    | mapOf => exact seen.binderStep hc (Requirements.mapChildren need) path gap
    | quant => exact seen.binderStep hc (Requirements.quantChildren need) path gap

theorem EndpointValue.route (seen : EndpointValue c c.st e)
    (hc : Check.checkModel g m true = .ok c.st) (selected : roots c.st = .ok rs)
    (path : ChildPath i (.job c n (.value e)) j leaf) (gap : Frontier err j leaf) :
    (∃ fuel x, leaf = .job c fuel (.value x) ∧ EndpointValue c c.st x) ∨
      NameBoundary g m c i j leaf := by
  induction i using Nat.strongRecOn generalizing e n with
  | ind i ih =>
    cases path with
    | here => exact .inl ⟨_,_,rfl,seen⟩
    | down edge rest =>
      obtain ⟨kind,s⟩ := e
      rcases seen.advance hc selected edge rest gap with ⟨_,_,_,lt,hit,tail⟩ | out
      · exact (ih _ lt hit tail).imp_right (fun out => out.weaken (Nat.le_of_lt lt))
      exact .inr out

/-- Local missing records left after descent. The binder cases carry
the exact syntax and diagnostic, including the pattern or range key. -/
inductive EndpointGap (c : ScanCx) (s loc : Span) : ExprKind → Prop where
  | record {kind : ExprKind} (why : RecordVisit.DeclarationGap c s kind) : EndpointGap c s loc kind
  | collection (seq : Bool) (why : Requirements.BinderGap c bs loc) :
      EndpointGap c s loc (BinderVisit.collect seq x bs filter)
  | map (why : Requirements.BinderGap c bs loc) : EndpointGap c s loc (.mapOf key x bs)
  | quantified (why : Requirements.BinderGap c bs loc) : EndpointGap c s loc (.quant q bs body)

theorem EndpointGap.noRoot {loc} (why : EndpointGap c s loc kind)
    (hc : Check.checkModel g m true = .ok c.st) (root : RootRecording c (.mk kind s)) : False := by
  have entry := BinderPath.entryOfRoot root
  cases why with
  | record miss => exact RecordVisit.noDeclarationGap root miss
  | collection seq miss =>
    obtain ⟨_,_,_,_,path,known,later⟩ := BinderPath.Entry.comprehensionPath (seq := seq) entry
    exact (path.loop known later).checkedPatterns.noGap hc miss
  | map miss => exact entry.checkedMap.noGap hc miss
  | quantified miss =>
    obtain ⟨_,_,_,_,path,known,later⟩ := entry.quantifierPath
    exact (path.loop known later).checkedPatterns.noGap hc miss

theorem EndpointGap.onlyRecord {cut loc} (why : EndpointGap c s loc kind)
    (hc : Check.checkModel g m true = .ok c.st) (seen : EndpointValue c cut (.mk kind s)) :
    RecordVisit.DeclarationGap c s kind := by
  obtain ⟨_,entry,keep⟩ := seen.patternEntry
  cases why with
  | record miss => exact miss
  | collection seq miss =>
    obtain ⟨_,_,_,_,path,known,later⟩ := BinderPath.Entry.comprehensionPath (seq := seq) entry
    exact (checkedEndpointBinders (path.loop known later).checkedPatterns keep hc miss).elim
  | map miss => exact (checkedEndpointBinders entry.checkedMap keep hc miss).elim
  | quantified miss =>
    obtain ⟨_,_,_,_,path,known,later⟩ := entry.quantifierPath
    exact (checkedEndpointBinders (path.loop known later).checkedPatterns keep hc miss).elim

theorem EndpointValue.localFailure (seen : EndpointValue c c.st (.mk kind s))
    (hc : Check.checkModel g m true = .ok c.st) (selected : roots c.st = .ok rs)
    (gap : Frontier err j (.job c n (.value (.mk kind s))))
    (bad : Child.run j (.job c n (.value (.mk kind s))) = .error err) :
    (∃ pos, DispatchSite kind pos) ∨ ∃ loc, Located c loc err ∧ EndpointGap c s loc kind := by
  have stop := gap
  cases gap with
  | missing _ _ why =>
    cases why <;> obtain ⟨_,hit⟩ := seen.matching.1.checked.recorded <;> exact (stop.matchRecorded hit).elim
  | path form miss _ why => exact (seen.pathComplete form hc bad miss why).elim
  | record _ loc why => exact .inr ⟨_,loc,.record (seen.recordGap hc why)⟩
  | emptyType => exact (seen.checked.noLiteral stop).elim
  | nonValue form => exact (seen.checked.isValue form).elim
  | compound form _ loc why =>
    cases form with
    | field => exact .inl ⟨_,.member .field⟩
    | method => exact .inl ⟨_,.member .method⟩
    | call =>
      rcases seen.callPath hc selected .here stop with next | ⟨_,_,_,_,_,rfl,_⟩
      · exact (Nat.lt_irrefl _ next.strict).elim
      exact .inl ⟨_,.call⟩
    | setOf => exact .inr ⟨_,loc,.collection false (Requirements.projectGap (s := s) (seq := false) why)⟩
    | seqOf => exact .inr ⟨_,loc,.collection true (Requirements.projectGap (s := s) (seq := true) why)⟩
    | mapOf => exact .inr ⟨_,loc,.map (Requirements.mapGap why)⟩
    | quant => exact .inr ⟨_,loc,.quantified (Requirements.quantGap why)⟩

open BodyHistory

/-- At a change of source, both the depth and the recording interval
change. Resolve callee blocks and nested bound writers before returning
a remaining obligation. -/
inductive RemainingSite (g : Graph) (m : String) (st : Check.St)
    (j : Nat) (leaf : Child) (err : Problem) : Prop where
  | name {w : History g m st} {idx q kind sp n} {a : ScanCx} {pos}
      (caller : At w idx q) (state : a.st = st) (key : a.key = q.key)
      (same : leaf = .job a n (.value (.mk kind sp)))
      (lookup : CompoundLookup a n kind sp err)
      (plain : MemberSite kind pos ∨ ∃ p site args, kind = .call (.mk (.path p) site) args ∧ pos = p.span)
      (address : Located a pos err) (read : UnsignedRead a pos)
      (overlap : ¬ HeaderName.Lookup.Separate a.st a.unit pos) (unframed : ¬ Framed a (.mk kind sp)) :
      RemainingSite g m st j leaf err
  | inherited {a : ScanCx} {key x u adj kind s f pos}
      (state : a.st = st) (stored : st.boundExprs.get? key = some (x,u,adj))
      (same : leaf = .job (endpoint a key u) f (.value (.mk kind s))) (site : DispatchSite kind pos)
      (failure : Inherited (endpoint a key u) key x pos err) : RemainingSite g m st j leaf err
  | input {a : ScanCx} {k u adj key x n d b z v f kind s loc}
      (state : a.st = st) (stored : st.boundExprs.get? key = some (x,u,adj))
      (writer : EndpointRun (endpoint a key u) key x d b z v)
      (path : ChildPath k (.job (endpoint a key u) n (.value x)) j leaf)
      (same : leaf = .job (endpoint a key u) f (.value (.mk kind s)))
      (seen : EndpointValue (endpoint a key u) st (.mk kind s))
      (address : Located (endpoint a key u) loc err)
      (issue : EmptyForward (endpoint a key u) s kind) : RemainingSite g m st j leaf err
  | constant {a : ScanCx} {k key row x f code root d b z v} {hist : History g m a.st} {phase : Phases hist}
      (state : a.st = st) (writer : EndpointRun a code root d b z v)
      (outside : ∀ {idx q}, At hist idx q → a.key ≠ q.key)
      (found : a.st.consts.get? key = some row) (assigned : row.value = some x)
      (visit : ConstantRows.Visit a.st phase.declared key row x)
      (path : ChildPath k (.job (PathVisit.home a key row) f (.value x)) j leaf) :
      RemainingSite g m st j leaf err

theorem RecursiveSite.route {st : Check.St} {chosen : RequestRoots st}
    (site : RecursiveSite g m st i j leaf err)
    (hc : Check.checkModel g m true = .ok st) (selected : roots st = .ok chosen)
    (gap : Frontier err j leaf) (bad : leaf.run j = .error err) :
    RemainingSite g m st j leaf err := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    cases site.residual hc selected gap bad with
    | name caller state key same lookup plain address read overlap unframed =>
      exact .name caller state key same lookup plain address read overlap unframed
    | @bound a k code u x adj f d b z v le state stored writer path dispatch =>
      subst st
      have again (out : NameBoundary g m (endpoint a code u) k j leaf) :
          RemainingSite g m a.st j leaf err := by
        cases out with
        | @callee depth child lt target tail =>
          have next := (target.follow hc selected (Nat.lt_succ_self _) tail gap bad).site hc selected gap bad
          exact ih depth (Nat.lt_of_lt_of_le lt le) next
        | @constant depth _ name row _ hist phase lt found assigned visit tail =>
          by_cases live : ∃ idx q, At hist idx q ∧ (endpoint a code u).key = q.key
          · obtain ⟨_,_,caller,owner⟩ := live
            let home := PathVisit.home (endpoint a code u) name row
            have framed := constantFrame (c := home) visit selected assigned caller rfl owner rfl
            have less := Nat.lt_of_lt_of_le lt le
            rcases framed.exit hc selected caller owner (visit.location assigned).1 tail gap bad with
              ⟨_,_,down,target,rest⟩ | ⟨_,_,_,_,_,_,_,down,state,_,hit,run,rest⟩
            · have next := (target.follow hc selected (Nat.lt_succ_self _) rest gap bad).site hc selected gap bad
              exact ih _ (Nat.lt_trans down less) next
            · exact ih _ (Nat.lt_trans down less) (.bound (Nat.le_refl _) state hit run rest)
          exact .constant (phase := phase) rfl writer
            (fun atQ eq => live ⟨_,_,atQ,eq⟩) found assigned visit tail
        | bound lt hit _ tail =>
          exact ih _ (Nat.lt_of_lt_of_le lt le)
            (.bound (Nat.le_refl _) rfl hit (tail.boundSource hc hit gap) tail)
      rcases (writer.selectedValue selected).route hc selected path gap with ⟨f',⟨kind,s⟩,same,seen⟩ | out
      · subst leaf
        rcases seen.localFailure hc selected gap bad with ⟨pos,head⟩ | ⟨_,address,issue⟩
        · exact (dispatch head rfl).elim again (fun failed => .inherited rfl stored rfl head failed)
        have clean := StatementSlot.cleanBeforeMissing (c := endpoint a code u)
          (d := j) (n := f') (x := .mk kind s) hc gap.missingRecord (.inl bad)
        exact .input rfl stored writer path rfl seen address
          (seen.recordMissing hc selected clean (issue.onlyRecord hc seen))
      exact again out

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
