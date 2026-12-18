import Pipeline.Surface.Tr.Whole.Records.BodyRecordingLoop

/-! F0019, #440. Recording intervals at a scope boundary. A selected
action can change its own slot between entry and exit. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.RecordingFrame
open _root_.Surface
open _root_.Surface.Check (St M)
open Slots (Focus Good Address Mode quiet localMode home)

variable {s t b z st : St} {g : Graph} {m : String} {w : History g m st} {p : Phases w}
  {r : Address} {k : Focus} {policy : Policy} {α : Type} {v : Visit} {q : Block}

theorem Walks.inUnit {u} {f : M α} (ok : Passive policy)
    (inner : Walks policy {k with mode.cur := u} f) :
    Walks policy k (Check.inUnit u f) := by
  intro s x t run h
  obtain ⟨a,call,rfl⟩ := Pass.inUnitEffect run
  have unit : s.cur = k.mode.cur := congrArg Mode.cur h.mode
  have start : Active {k with mode.cur := u} {s with cur := u} := by
    refine ⟨h.sources.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,?_⟩
    change {Mode.ofState s with cur := u} = _
    rw [h.mode]
  obtain ⟨out,walk⟩ := inner call start
  refine ⟨⟨out.sources.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,?_⟩,
    .seq (ok.change (fun c => { c with cur := u }) (fun _ => ⟨rfl,rfl,rfl⟩) s)
      (.seq walk (ok.change (fun c => { c with cur := s.cur }) (fun _ => ⟨rfl,rfl,rfl⟩) a))⟩
  change {Mode.ofState a with cur := s.cur} = _
  rw [out.mode,unit]

theorem Walks.enter (ok : Passive policy) : Walks policy k Check.enter := by
  unfold Check.enter
  apply Walks.edit ok
  · exact fun _ => ⟨rfl,rfl,rfl⟩
  · exact fun _ h => ⟨h.sources.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,h.mode⟩

theorem Walks.leave (ok : Passive policy) : Walks policy k Check.leave := by
  unfold Check.leave
  apply Walks.edit ok
  · exact fun _ => ⟨rfl,rfl,rfl⟩
  · exact fun _ h => ⟨h.sources.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,h.mode⟩

theorem Walks.scope {f : M α} (ok : Passive policy) (inner : Walks policy k f) :
    Walks policy k (Check.scope f) := by
  intro s x t run
  obtain ⟨_,_,first,call,last⟩ := scopeRun run
  exact (Walks.enter ok first).trans ((inner call).trans (Walks.leave ok last))

/-- End the prefix after entry, and start the suffix before leave.
This rule requires no preservation of the observation across the
step loop. Its input and output are pinned by the checker equations. -/
theorem Rules.action {rs : BodyLimits.RequestRoots st} {site pos : Span}
    {xs : List SStmt} {tail : SExpr} {name : Option String}
    (rules : Rules policy r) (p : Phases w)
    (selected : BodyLimits.roots st = .ok rs)
    (mem : v ∈ w.visits) (hit : blockAt v = some q)
    (cost : Slots.Cost site (Slots.bodySites q.item) 1)
    (addr : r = ⟨home v.job,name,site,none,none⟩)
    (owner : name = none ∨ name = some q.key)
    (indexed : Slots.generated v.job = true → name = some q.key)
    (action : q.sig.action = true) (body : q.item.body = .mk xs tail pos)
    (enter : Check.enter.run q.start = .ok ((),b))
    (loop : (BodyStmt.steps (checkDepth-1) q.sig.result xs tail).run b = .ok ((),z)) :
    Active ⟨r,localMode v.job q.key⟩ b ∧ CommittedInterval policy w.source b ∧
    (((⟨r,localMode v.job q.key⟩ : Focus).live → Active ⟨r,localMode v.job q.key⟩ z) →
      CommittedInterval policy z st) := by
  have row := Slots.lines p (Pass.unique (BodyLimits.roots_distinctDeclarations selected)) mem
  have spent := (Slots.chosenFacts row hit cost).2
  subst r
  have gaps := rules.selected p selected rfl (by
    intro plain
    apply spent
    apply Bool.eq_false_iff.mpr
    intro gen
    change name = none at plain
    rw [indexed gen] at plain
    contradiction)
  obtain ⟨start,pre,finish,call,post⟩ := gaps.block rules.passive rules.named rules.blocks
    selected mem hit cost rfl owner indexed
  have inactive : ¬(⟨⟨home v.job,name,site,none,none⟩,localMode v.job q.key⟩ : Focus).live →
      Active ⟨⟨home v.job,name,site,none,none⟩,localMode v.job q.key⟩ finish := by
    intro off
    exact (rules.blocks (j := v.job) (q := q) start (.inl fun live => (off live).elim) call).1
  simp only [checkBlock,action,↓reduceIte,body] at call
  rw [Check.stepBlock,show checkDepth = (checkDepth-1)+1 from rfl,BodyStmt.stepBlockRun] at call
  obtain ⟨_,_,entered,steps,left⟩ := scopeRun call
  rw [enter] at entered
  cases entered
  rw [loop] at steps
  cases steps
  obtain ⟨inside,first⟩ := Walks.enter rules.passive enter start
  refine ⟨inside,.seq pre first,fun final => ?_⟩
  by_cases live : (⟨⟨home v.job,name,site,none,none⟩,localMode v.job q.key⟩ : Focus).live
  · obtain ⟨done,last⟩ := Walks.leave rules.passive left (final live)
    exact .seq last (post done)
  · have done := inactive live
    cases left
    exact .seq (rules.passive.change
      (fun a => { a with body := {a.body with scopes := a.body.scopes.tail} })
      (fun _ => ⟨rfl,rfl,rfl⟩) z) (post done)

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.RecordingFrame
