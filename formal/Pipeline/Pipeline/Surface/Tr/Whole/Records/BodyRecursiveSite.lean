import Pipeline.Surface.Tr.Whole.Records.BodyReplayDescent

/-! F0019, #440. From a failed selected root, follow all recursive
children through committed checker visits. The only remaining work
is at a local lookup or in the declaration that recorded a bound. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open BodyHistory (History At)
open BodyLimits (ScanCx RequestRoots roots Problem stateScope)

variable {g : Graph} {m : String} {st : Check.St} {rs : RequestRoots st}
  {i j : Nat} {start leaf : Child} {err : Problem}

/-- No constructor delegates to another callable, statement or action.
A bound switches to its declaration scope, including its substitution. -/
inductive RecursiveSite (g : Graph) (m : String) (st : Check.St)
    (cap j : Nat) (leaf : Child) (err : Problem) : Prop where
  | compound {w : History g m st} {idx q kind sp n} {a : ScanCx}
      (caller : At w idx q) (state : a.st = st) (key : a.key = q.key)
      (same : leaf = .job a n (.value (.mk kind sp)))
      (recording : CompoundLookup a n kind sp err)
      (source : ∃ loc, Located a loc err ∧ LookupSource a loc kind) :
      RecursiveSite g m st cap j leaf err
  | choice {w : History g m st} {idx q bs body sp n} {a : ScanCx}
      (caller : At w idx q) (state : a.st = st) (key : a.key = q.key)
      (same : leaf = .job a n (.action (.mk (.any bs body) sp)))
      (trace : Choices.Trace a bs body sp)
      (missing : ∃ loc, Located a loc err ∧ Requirements.BinderGap a bs loc) :
      RecursiveSite g m st cap j leaf err
  | bound {a : ScanCx} {k code u x adj fuel}
      (le : k ≤ cap) (state : a.st = st)
      (stored : st.boundExprs.get? code = some (x,u,adj))
      (writer : CheckedEndpoint (endpoint a code u) x)
      (path : ChildPath k (.job (endpoint a code u) fuel (.value x)) j leaf) :
      RecursiveSite g m st cap j leaf err

theorem ValueFrontier.site (result : ValueFrontier g m st (i+1) j leaf err)
    (hc : Check.checkModel g m true = .ok st) (selected : roots st = .ok rs)
    (gap : Frontier err j leaf) (bad : leaf.run j = .error err) :
    RecursiveSite g m st i j leaf err := by
  cases result.afterProbes hc selected gap bad with
  | lookup caller state key same hit => exact .compound caller state key same hit hit.source
  | choice caller state key same trace miss => exact .choice caller state key same trace miss
  | bound _ lt state _ hit writer more => exact .bound (Nat.le_of_lt_succ lt) state hit writer more
  | callee _ _ impossible => exact False.elim impossible

variable (init : st.callables.get? rs.initial.key = some (.action [] rs.state))
  (next : st.callables.get? rs.next.key = some (.action [rs.state] rs.state))

include init next in
theorem VisitStart.descend (source : VisitStart rs err i start)
    (hc : Check.checkModel g m true = .ok st) (selected : roots st = .ok rs)
    (path : ChildPath i start j leaf) (gap : Frontier err j leaf) (bad : leaf.run j = .error err) :
    RecursiveSite g m st i j leaf err := by
  cases source with
  | bound source _ =>
    exact .bound (Nat.le_refl _) rfl source.hit (path.boundSource hc source.hit gap) path
  | statement first body _ _ plan need _ =>
    have seen := first.member.recordedSuffix init next hc selected body
    have checked := seen.statement selected body
    obtain ⟨_,_,_,_,_,_,_,caller,key,_⟩ := seen
    apply ValueFrontier.site _ hc selected gap bad
    rcases checked.descend selected plan need path gap with ⟨rfl,_⟩ | ⟨_,_,input,more⟩
    · exact checked.follow hc selected caller key.symm (Nat.lt_succ_self _) plan need path gap bad
    exact input.afterCalls hc selected caller rfl key.symm (Nat.le_succ _) more gap bad
  | @tail _ step _ _ _ _ first body _ =>
    have seen := first.member.recordedSuffix init next hc selected body
    have owner := seen
    obtain ⟨_,_,_,_,_,_,_,caller,key,_⟩ := owner
    apply ValueFrontier.site _ hc selected gap bad
    cases step with
    | false =>
      exact (seen.valueRecording selected body (by simp)).afterCalls hc selected caller rfl
        key.symm (Nat.le_succ _) path gap bad
    | true =>
      exact (seen.actionSlot selected body).flow.descend hc selected caller key.symm
        (Nat.lt_succ_self _) path gap bad

def Localized (g : Graph) (m : String) (rs : RequestRoots st) (err : Problem) :=
  ∃ i start j leaf, VisitStart rs err i start ∧ start.run i = .error err ∧
    ChildPath i start j leaf ∧ Frontier err j leaf ∧ leaf.run j = .error err ∧
    RecursiveSite g m st i j leaf err

include init next in
theorem Pending.localize (pending : Pending rs err)
    (hc : Check.checkModel g m true = .ok st) (selected : roots st = .ok rs) :
    Localized g m rs err := by
  obtain ⟨_,_,_,_,source,fail,path,_,gap,bad,_⟩ := pending
  exact ⟨_,_,_,_,source,fail,path,gap,bad,source.descend init next hc selected path gap bad⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
