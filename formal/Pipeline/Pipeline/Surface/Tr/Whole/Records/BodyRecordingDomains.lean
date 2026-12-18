import Pipeline.Surface.Tr.Whole.Records.BodyRecordingChoices

/-! F0019, #440. Domains and the binder loop contribute checker calls
at different depths. Pattern notes go to a distinct table, including
when the binder and an expression have the same coordinates. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.RecordingFrame
open _root_.Surface
open _root_.Surface.Check (St M)
open Slots (Focus Good)

variable {policy : Policy} {k : Focus} {d : Nat} {seq : Bool} {bs : List SBinder}

/-- Pattern notes can change the clash flag. The expression tables and
the recording mode survive in ordinary, keyed and synthetic contexts. -/
theorem Walks.notePat (ok : Passive policy) (sp : Span) (t : Check.Ty) :
    Walks policy k (Check.notePat sp t) := by
  intro s x z run h
  unfold Check.notePat at run
  rw [StateT.run_bind,StateT.run_get,pure_bind] at run
  split at run
  · cases run; exact ⟨h,.empty⟩
  split at run
  · split at run
    · rename_i key _
      cases run
      refine ⟨⟨h.sources.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,h.mode⟩,?_⟩
      exact ok.change (fun b => {b with
        monoPat := b.monoPat.insertIfNew (key,b.cur,sp.lo,sp.hi) t
        typeClash := b.afterType .pattern (some key) sp t}) (fun _ => ⟨rfl,rfl,rfl⟩) s
    · cases run; exact ⟨h,.empty⟩
  · cases run
    refine ⟨⟨h.sources.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,h.mode⟩,?_⟩
    exact ok.change (fun b => {b with
      patTy := b.patTy.insert (b.cur,sp.lo,sp.hi) t
      typeClash := b.afterType .pattern none sp t}) (fun _ => ⟨rfl,rfl,rfl⟩) s

private theorem allTypes {ts : List Check.Ty} {f : Check.Ty → M Bool}
    (each : ∀ t, Walks policy k (f t)) : Walks policy k (ts.allM f) := by
  induction ts with
  | nil => exact Walks.pure _
  | cons t ts ih =>
    rw [List.allM_cons]
    apply Walks.bind (each t)
    intro _
    split
    · exact ih
    · exact Walks.pure _

private theorem finiteGo (t : Check.Ty) (seen : List Nat) (n : Nat) :
    Walks policy k (Check.finite.go t seen n) := by
  induction n generalizing t seen with
  | zero => rw [Check.finite.go.eq_def]; exact Walks.failure _
  | succ n ih =>
    rw [Check.finite.go.eq_def]
    dsimp only
    cases t <;> dsimp only <;> first | exact Walks.pure _ | exact ih _ _ | skip
    case map a b =>
      exact (ih a seen).bind fun _ => (ih b seen).bind fun _ => Walks.pure _
    case tuple => exact allTypes (fun t => ih t seen)
    case def_ id =>
      split
      · exact Walks.pure _
      · unfold Check.defOf
        apply Walks.bind (Walks.read (fun _ _ => Walks.pure _))
        intro _
        exact allTypes (fun t => ih t (id :: seen))

theorem Walks.domainWantAt {dom : Domain} {want : Option Check.Ty}
    (child : match dom with
      | .in_ e => Walks policy k (Check.valueDomainAt d e want false)
      | .type t => Walks policy k (Check.tyAt d t)) :
    Walks policy k (Check.domainWantAt (d+1) dom want) := by
  rw [Check.domainWantAt.eq_def]
  cases dom with
  | in_ e => exact child
  | type t =>
    apply Walks.bind child
    intro a
    split
    · intro _ _ _ run; cases run
    · apply Walks.bind (finiteGo a [] checkDepth)
      intro _
      split
      · exact Walks.pure _
      · intro _ _ _ run
        obtain ⟨_,_,_,bad⟩ := bindRun run
        contradiction

/-- Each successful binder first checks its own domain, records the
pattern type, then installs the names used by the next iteration.
A value domain takes the sequence flag directly. -/
theorem Walks.bindersAtBy (ok : Passive policy)
    (value : ∀ p e s, .mk p (.in_ e) s ∈ bs →
      Walks policy k (Check.valueDomainAt d e none seq))
    (listed : ∀ p t s, .mk p (.type t) s ∈ bs →
      Walks policy k (Check.domainWantAt d (.type t) none))
    (tuple : ∀ p t, Walks policy k (Check.letPatternAt d p t .none)) :
    Walks policy k (Check.bindersAt (d+1) bs seq) := by
  rw [Check.bindersAt.eq_def]
  dsimp only
  apply Walks.bind
  · apply Walks.loop
    rintro ⟨pat,dom,pos⟩ mem ⟨tys,parts⟩
    cases dom <;> dsimp only
    case' in_ e => apply Walks.bind (value pat e pos mem)
    case' type t => apply Walks.bind (listed pat t pos mem)
    all_goals
      intro t
      apply Walks.bind (Walks.notePat ok _ _)
      intro _
    case' in_ =>
      split
      · intro _ _ _ run; cases run
    all_goals
      split
      · split
        · exact (Walks.bindName ok _ _ _).bind fun _ => Walks.pure _
        · intro _ _ _ run; cases run
      · apply Walks.bind (Walks.bindName ok _ _ _)
        intro _
        exact (tuple _ _).bind fun _ => Walks.pure _
      · intro _ _ _ run; cases run
  · rintro ⟨_,_⟩
    exact Walks.pure _

theorem Walks.bindersAt (ok : Passive policy) (src : Good k bs)
    (value : ∀ e, Good k e → Walks policy k (Check.valueDomainAt d e none seq))
    (listed : ∀ t, Good k t → Walks policy k (Check.domainWantAt d (.type t) none))
    (tuple : ∀ p t, Walks policy k (Check.letPatternAt d p t .none)) :
    Walks policy k (Check.bindersAt (d+1) bs seq) :=
  Walks.bindersAtBy ok
    (fun _ e _ mem => value e (src _ mem).takeBinder_mk.2.takeDomain_in_)
    (fun _ t _ mem => listed t (src _ mem).takeBinder_mk.2.takeDomain_type)
    tuple

theorem Walks.namesAt {whose : String}
    (children : Walks policy k (Check.bindersAt d bs false)) :
    Walks policy k (Check.namesAt (d+1) bs whose) := by
  rw [Check.namesAt.eq_def]
  apply Walks.bind children
  rintro ⟨tys,parts⟩
  dsimp only
  split
  · exact Walks.pure _
  · intro _ _ _ run; cases run

/-- A typed binder calls the type checker one step below domainWantAt.
An expression binder reaches exprAt at that same depth, without a
destination hint even when sequences are allowed. -/
theorem Walks.binderDomains (ok : Passive policy) (src : Good k bs)
    (expr : ∀ e, Good k e → Walks policy k (Check.exprAt d e none))
    (ty : ∀ t, Good k t → Walks policy k (Check.tyAt d t))
    (tuple : ∀ p t, Walks policy k (Check.letPatternAt (d+1) p t .none)) :
    Walks policy k (Check.bindersAt (d+2) bs seq) := by
  refine Walks.bindersAt ok src ?_ ?_ tuple
  · intro e good
    apply Walks.valueDomainAt
    simp only [Option.map_none,ite_self]
    exact expr e good
  · intro t good
    exact Walks.domainWantAt (dom := .type t) (ty t good)

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.RecordingFrame
