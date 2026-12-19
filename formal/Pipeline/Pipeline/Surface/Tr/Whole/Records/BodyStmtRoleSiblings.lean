import Pipeline.Surface.Tr.Whole.Records.BodyStmtRoleChildren

/-! F0019, #440. A payload binder's recording prefix includes earlier
siblings. Its suffix includes the remaining checks before the parent
writes its role. Wildcards have no role slot. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Guard.Observed
open _root_.Surface
open _root_.Surface.Check (St)
open BodyHistory (bindRun)

variable {c : Cx} {b a v z : St} {d n : Nat} {sp pos : Span}
  {t : Check.Ty} {q : Pattern} {p : _root_.Surface.Path} {pat : Check.IPat}
  {qs : List (Pattern × Check.Ty)} {pats : List Check.IPat}

inductive Simple : Pattern → Prop where
  | wild {pos : Span} : Simple (.mk .wild pos)
  | path {pos : Span} {p : _root_.Surface.Path} (short : p.segments.length ≤ 1) : Simple (.mk (.path p) pos)

def probes (qs : List (Pattern × Check.Ty)) : List Span :=
  qs.filterMap fun (q,_) => match q with
    | .mk (.path _) s => some s
    | _ => none

theorem siblings (checks : (checkList (d+2) qs).run b = .ok (pats,z))
    (simple : ∀ row ∈ qs, Simple row.1) (away : sp ∉ probes qs) :
    Interval c sp b z := by
  unfold checkList at checks
  induction qs generalizing b pats with
  | nil => cases checks; exact .empty
  | cons row qs ih =>
    obtain ⟨q,t⟩ := row
    rw [List.mapM_cons] at checks
    obtain ⟨pat,m,head,rest⟩ := bindRun checks
    obtain ⟨_,_,tail,last⟩ := bindRun rest
    cases last
    dsimp only at head
    have later := ih tail (fun r mem => simple r (.tail _ mem))
    have shape : Simple q := simple _ (.head _)
    cases shape with
    | wild =>
      rw [Check.patternAt.eq_def] at head
      cases head
      exact later away
    | @path pos p short =>
      have sep : sp ≠ pos ∧ sp ∉ probes qs := by simpa [probes] using away
      exact .seq (shortInterval short head (Safe.apart (.inr (Ne.symm sep.1)))) (later sep.2)

/-- At an actual path visit, split the recording around the probe.
Wildcards have no observation to protect. -/
def Window (c : Cx) (d : Nat) (b : St) (q : Pattern) (t : Check.Ty) : Prop :=
  match q with
  | .mk (.path p) s =>
    p.segments.length ≤ 1 ∧ b.record = true ∧ b.cur = c.unit ∧ b.within = some c.key ∧
    Interval c s (BodyEntry.recordingStart c.st) b ∧
    ∀ pat a, (Check.patternAt d q t none).run b = .ok (pat,a) → Interval c s a c.st
  | .mk .wild _ => True
  | _ => False

theorem siblingWindows (checks : (checkList (d+2) qs).run b = .ok (pats,z))
    (simple : ∀ row ∈ qs, Simple row.1) (distinct : (probes qs).Nodup)
    (active : b.record = true) (unit : b.cur = c.unit) (owner : b.within = some c.key)
    (before : ∀ s ∈ probes qs, Interval c s (BodyEntry.recordingStart c.st) b)
    (after : ∀ s ∈ probes qs, Interval c s z c.st) :
    Each (d+2) (Window c (d+2)) b qs := by
  unfold checkList at checks
  induction qs generalizing b pats with
  | nil => trivial
  | cons row qs ih =>
    obtain ⟨q,t⟩ := row
    rw [List.mapM_cons] at checks
    obtain ⟨pat,m,head,rest⟩ := bindRun checks
    obtain ⟨ps,_,tail,last⟩ := bindRun rest
    cases last
    dsimp only at head
    have eff := ((BodyHistory.Pass.step (d+2)).patternAt q t none).run (b := true) head
    have keep := (BodyExpr.Lexical.step (d+2)).patternAt q t none b ⟨rfl,rfl⟩ head
    have next : ∀ row ∈ qs, Simple row.1 := fun r mem => simple r (.tail _ mem)
    have more := ih tail next
    have shape : Simple q := simple _ (.head _)
    rw [Each]
    suffices Window c (d+2) b q t ∧ Each (d+2) (Window c (d+2)) m qs by
      refine ⟨this.1,?_⟩
      intro _ _ actual
      rw [head] at actual
      cases actual
      exact this.2
    cases shape with
    | wild =>
      rw [Check.patternAt.eq_def] at head
      cases head
      exact ⟨trivial,more distinct active unit owner before after⟩
    | @path pos p short =>
      have sep : pos ∉ probes qs ∧ (probes qs).Nodup := List.nodup_cons.mp distinct
      refine ⟨⟨short,active,unit,owner,before pos (.head _),?_⟩,
        more sep.2 (eff.record.trans active) (eff.cur.trans unit) (keep.owner.trans owner)
          ?_ (fun s mem => after s (.tail _ mem))⟩
      · intro _ _ actual
        rw [head] at actual
        cases actual
        exact .seq (siblings (pats := ps) tail next sep.1) (after pos (.head _))
      · intro s mem
        exact .seq (before s (.tail _ mem))
          (shortInterval short head (Safe.apart (.inr (fun eq => sep.1 (eq ▸ mem)))))

/-- A replay miss for a short path forces the original check to have
bound the name. In particular it cannot have been a nullary tag. -/
theorem Window.binding
    (window : Window c (d+2) b (.mk (.path p) sp) t)
    (run : (Check.patternAt (d+2) (.mk (.path p) sp) t none).run b = .ok (pat,z))
    (ok : BodyLimits.replayPattern c (n+1) t (.mk (.path p) sp) = none)
    (miss : c.lookupCtor t p = none) :
    pat = .bind ∧ Lookups c (d+2) b (.mk (.path p) sp) t := by
  obtain ⟨short,active,unit,owner,before,later⟩ := window
  have after := later pat z run
  obtain ⟨role,_,written,result⟩ := shortWrite short run
  have seen : read c sp = some (t,role) := by
    change slot c sp c.st = _
    rw [survives after]
    simpa only [slot,read,written] using first (a := c) (t := t) (role := role)
      active unit owner (vacant before)
  have same := (path ok).symm.trans seen
  rw [miss] at same
  cases role with
  | ctor => simp at same
  | binding =>
    have bound : pat = .bind := result
    subst pat
    exact ⟨rfl,bindingOfIntervals short run active unit owner before after ok⟩

theorem bindingChildren
    (windows : Each (d+2) (Window c (d+2)) b qs)
    (miss : ∀ p s t, (Pattern.mk (.path p) s,t) ∈ qs → c.lookupCtor t p = none) :
    Each (d+2) (ChildCase c (d+2) (n+1)) b qs := by
  induction qs generalizing b with
  | nil => trivial
  | cons row qs ih =>
    obtain ⟨⟨k,s⟩,t⟩ := row
    rw [Each] at windows ⊢
    obtain ⟨head,tail⟩ := windows
    refine ⟨?_,fun pat m run => ih (tail pat m run) (fun p pos u mem => miss p pos u (.tail _ mem))⟩
    intro pat z run ok
    cases k <;> try exact False.elim head
    case wild => rw [Lookups.eq_def]; trivial
    case path => exact (Window.binding head run ok (miss _ _ _ (.head _))).2

/-- Source conditions for a flat list of binders and wildcards.
The replay span belongs to the pattern, independently of the spelling
and the span of its path. -/
structure Binders (c : Cx) (qs : List (Pattern × Check.Ty)) : Prop where
  simple : ∀ row ∈ qs, Simple row.1
  distinct : (probes qs).Nodup
  miss : ∀ p s t, (Pattern.mk (.path p) s,t) ∈ qs → c.lookupCtor t p = none

theorem tupleBindings {ps : List Pattern} {us : List Check.Ty}
    (run : (Check.patternAt (d+3) (.mk (.tuple ps) sp) (.tuple us) none).run b = .ok (pat,z))
    (ok : BodyLimits.replayPattern c (n+2) (.tuple us) (.mk (.tuple ps) sp) = none)
    (sites : Binders c (ps.zip us))
    (active : b.record = true) (unit : b.cur = c.unit) (owner : b.within = some c.key)
    (before : ∀ s ∈ probes (ps.zip us), Interval c s (BodyEntry.recordingStart c.st) b)
    (after : ∀ s ∈ probes (ps.zip us), Interval c s z c.st) :
    Lookups c (d+3) b (.mk (.tuple ps) sp) (.tuple us) := by
  apply tupleLookups run ok
  rw [Check.patternAt.eq_def] at run
  simp only [Check.tupleTys?] at run
  split at run
  · contradiction
  obtain ⟨subs,m,checks,last⟩ := bindRun run
  cases last
  exact bindingChildren (siblingWindows (pats := subs) checks sites.simple sites.distinct
    active unit owner before after) sites.miss

variable {u : St} {i : Nat}

/-- Both payload orders provide the same checked list. A disjoint
parent write closes the suffix for each binder. The same list extends
the parent's own vacancy proof up to the write. -/
theorem payloadWindows
    (hit : (Check.resolveCtorAt (d+2) p (some t)).run b = .ok (some (t,i),u))
    (checks : (checkList (d+2) qs).run u = .ok (pats,v))
    (write : z = { v with patternRoles := v.observePattern sp t (.ctor t i) })
    (sites : Binders c qs) (apart : sp ∉ probes qs)
    (active : b.record = true) (unit : b.cur = c.unit) (owner : b.within = some c.key)
    (before : ∀ s ∈ sp :: probes qs, Interval c s (BodyEntry.recordingStart c.st) u)
    (after : ∀ s ∈ sp :: probes qs, Interval c s z c.st) :
    Interval c sp (BodyEntry.recordingStart c.st) v ∧
    Each (d+2) (Window c (d+2)) u qs := by
  have lex := resolvedScope hit
  refine ⟨.seq (before sp (.head _)) (siblings checks sites.simple apart),
    siblingWindows checks sites.simple sites.distinct
      (lex.record.trans active) (lex.unit.trans unit) (lex.owner.trans owner)
      (fun s mem => before s (.tail _ mem)) ?_⟩
  intro s mem
  have sep : sp ≠ s := by rintro rfl; exact apart mem
  exact throughParent write sep .empty (after s (.tail _ mem))

theorem payloadChildren
    (hit : (Check.resolveCtorAt (d+2) p (some t)).run b = .ok (some (t,i),u))
    (checks : (checkList (d+2) qs).run u = .ok (pats,v))
    (write : z = { v with patternRoles := v.observePattern sp t (.ctor t i) })
    (sites : Binders c qs) (apart : sp ∉ probes qs)
    (active : b.record = true) (unit : b.cur = c.unit) (owner : b.within = some c.key)
    (before : ∀ s ∈ sp :: probes qs, Interval c s (BodyEntry.recordingStart c.st) u)
    (after : ∀ s ∈ sp :: probes qs, Interval c s z c.st) :
    Interval c sp (BodyEntry.recordingStart c.st) v ∧
    Each (d+2) (ChildCase c (d+2) (n+1)) u qs := by
  obtain ⟨start,windows⟩ := payloadWindows hit checks write sites apart active unit owner before after
  exact ⟨start,bindingChildren windows sites.miss⟩

abbrev selectedFields (u : St) (t : Check.Ty) (i : Nat) :=
  ((variants u t).getD [])[i]!.fields

theorem positionalBindings {ps : List Pattern}
    (run : (Check.patternAt (d+3) (.mk (.positional p ps) sp) t none).run b = .ok (pat,z))
    (atSite : PositionalVisit (d+2) b p ps sp t i u v z)
    (ok : BodyLimits.replayPattern c (n+2) t (.mk (.positional p ps) sp) = none)
    (clear : c.st.opaqueTys = [])
    (payload : ∀ name fs, c.lookupCtor t p = some (i,name,fs) → fs = selectedFields u t i)
    (active : b.record = true) (unit : b.cur = c.unit) (owner : b.within = some c.key)
    (fields : ps.zip ((selectedFields u t i).map (·.ty)) = qs)
    (sites : Binders c qs) (apart : sp ∉ probes qs)
    (before : ∀ s ∈ sp :: probes qs, Interval c s (BodyEntry.recordingStart c.st) u)
    (after : ∀ s ∈ sp :: probes qs, Interval c s z c.st) :
    Lookups c (d+3) b (.mk (.positional p ps) sp) t := by
  subst qs
  obtain ⟨_,checks⟩ := atSite.checks
  obtain ⟨start,children⟩ := payloadChildren (n := n) atSite.hit checks atSite.write
    sites apart active unit owner before after
  exact positionalOfIntervals run atSite active unit owner start (after sp (.head _))
    ok clear payload children

theorem namedBindings {xs : Named} {rest : Bool}
    (run : (Check.patternAt (d+3) (.mk (.named p xs rest) sp) t none).run b = .ok (pat,z))
    (miss : (Check.structFields t).run b = .ok (none,b))
    (atSite : NamedVisit (d+2) b p xs sp t i u v z)
    (ok : BodyLimits.replayPattern c (n+2) t (.mk (.named p xs rest) sp) = none)
    (clear : c.st.opaqueTys = []) (variant : (c.structFields t).isOk = false)
    (payload : ∀ name fs, c.lookupCtor t p = some (i,name,fs) → fs = selectedFields u t i)
    (active : b.record = true) (unit : b.cur = c.unit) (owner : b.within = some c.key)
    (fields : namedSites (selectedFields u t i) xs = qs)
    (sites : Binders c qs) (apart : sp ∉ probes qs)
    (before : ∀ s ∈ sp :: probes qs, Interval c s (BodyEntry.recordingStart c.st) u)
    (after : ∀ s ∈ sp :: probes qs, Interval c s z c.st) :
    Lookups c (d+3) b (.mk (.named p xs rest) sp) t := by
  subst qs
  obtain ⟨_,checks⟩ := atSite.checks
  obtain ⟨start,children⟩ := payloadChildren (n := n) atSite.hit checks atSite.write
    sites apart active unit owner before after
  exact namedOfIntervals run miss atSite active unit owner start (after sp (.head _))
    ok clear variant payload children

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Guard.Observed
