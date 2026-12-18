import Pipeline.Surface.Tr.Whole.Records.BodyStmtLocalWrite
import Pipeline.Surface.Tr.Whole.Records.BodyStmtLogChain

/-! F0019, #440. Recover the committed declaration indexes and the
source of every registered impl at a candidate ordinary write. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Sites
open _root_.Surface
open _root_.Surface.Check (St)
open BodyHistory

variable {st s t : St} {g : Graph} {m : String} {w : History g m st} {v : Visit}
  {q : BodyHistory.Block}

/-- Impl lists may grow as the checker works. Every entry still
comes from a source file, including during the second drain. -/
structure Ready (st s : St) : Prop where
  tables : Log.indexes true s = Log.indexes true st
  sources : Pass.Located s

theorem Ready.along (h : Ready st s) (path : Flow s t) : Ready st t :=
  ⟨path.history.tables.trans h.tables,path.checker.located h.sources⟩

private theorem drainSources {n vs} (run : (queue n).run s = .ok (vs,t))
    (all : ∀ v ∈ vs, Completed v) (start : Pass.Located s) :
    Pass.Located t ∧ ∀ v ∈ vs, Pass.Located v.before := by
  suffices Pass.Located t ∧ ∀ v ∈ [] ++ vs, Pass.Located v.before from this
  refine (drain (xs := []) (P := fun b prev => Pass.Located b ∧ ∀ v ∈ prev, Pass.Located v.before)
    (Q := Completed) ?_ run ⟨start,by simp⟩ all).2
  intro b prev mb ms z pop prior done
  have here : Pass.Located {b with pending := ms} :=
    ⟨prior.1.1,prior.1.2.1,fun j mem => prior.1.2.2 j (by rw [pop]; exact .tail _ mem)⟩
  have progress : Pass.Progress true {b with pending := ms} z :=
    (Pass.Safe.job (.instanceOf mb)).progress done
  refine ⟨progress.located here,
    List.forall_mem_append.mpr ⟨prior.2,?_⟩⟩
  intro v mem
  cases List.mem_singleton.mp mem
  exact here

private theorem visitSources (p : Phases w) :
    Pass.Located p.defined ∧ Pass.Located p.drained ∧ ∀ v ∈ w.visits, Pass.Located v.before := by
  have init : Pass.Located w.source := by
    rw [recordingStartOfStable (w := w) (resolvedInputStability w)]
    simp [Pass.Located,BodyEntry.recordingStart]
  have first := (Pass.setupRun p.setup).2.2.2.1 init
  have direct := Pass.direct p.calls
  have all := w.completed
  rw [p.visits] at all ⊢
  obtain ⟨pre,late⟩ := List.forall_mem_append.mp all
  have early := drainSources p.first (List.forall_mem_append.mp pre).2 (direct.effect.located first)
  have model : Pass.Progress true p.defined p.lowered :=
    (show Pass.Safe (Check.inUnit 0 (Check.lowerModel false)) by checker_effect).progress p.model
  have last := drainSources p.second late (model.located early.1)
  refine ⟨early.1,last.1,?_⟩
  exact List.forall_mem_append.mpr ⟨List.forall_mem_append.mpr
    ⟨fun v h => (direct.steps v h).1.located first,early.2⟩,
    last.2⟩

theorem Ready.final (p : Phases w) : Ready st st := by
  refine ⟨rfl,?_⟩
  rw [w.output,p.finished]
  exact (visitSources p).2.1

theorem Ready.visit (mem : v ∈ w.visits) : Ready st (v.job.localState v.before) := by
  obtain ⟨p⟩ := phases w
  have located := (visitSources p).2.2 v mem
  obtain ⟨xs,ys,eq⟩ := List.append_of_mem mem
  have chain := Log.sequence p
  have all := w.completed
  rw [eq] at chain all
  have after := chain.cut.2.history (fun v h => all v (List.mem_append_right _ (.tail _ h)))
  have same := ((Log.visitLog (w.completed v mem)).toHistory.trans after).tables.symm
  cases v.job <;> exact ⟨same,located⟩

theorem Ready.block (h : Ready st (v.job.localState v.before))
    (hit : blockAt v = some q) : Ready st q.start := by
  cases read : lookup v with
  | error => rw [blockAt,read] at hit; contradiction
  | ok a =>
    obtain ⟨k,_|sig,b⟩ := a
    · rw [blockAt,read] at hit; contradiction
    rw [blockAt,read] at hit
    change (enter v.job k sig b).toOption = some q at hit
    unfold lookup at read
    obtain ⟨⟨_,y⟩,key,last⟩ := bindResult read
    have eq := (Prod.mk.inj (Prod.mk.inj (Except.ok.inj last)).2).2
    subst b
    have before := h.along (t := y)
      ⟨(show Log.Safe v.job.key by cases v.job <;> unfold Job.key <;> check_log).run key,
       (show Pass.Safe v.job.key by cases v.job <;> unfold Job.key <;> checker_effect).progress key,
       Ordinary.carry key fun _ => by cases v.job <;> unfold Job.key <;> ordinary_writes⟩
    cases step : enter v.job k sig y with
    | error => rw [step] at hit; contradiction
    | ok r =>
      rw [step] at hit
      cases hit
      unfold enter at step
      obtain ⟨⟨o,z⟩,own,next⟩ := bindResult step
      obtain ⟨⟨args,u⟩,pars,last⟩ := bindResult next
      cases parametersUnchanged pars
      cases last
      have ready := before.along (t := z)
        ⟨(show Log.Safe v.job.owner by cases v.job <;> unfold Job.owner <;> check_log).run own,
         (show Pass.Safe v.job.owner by cases v.job <;> unfold Job.owner <;> checker_effect).progress own,
         Ordinary.carry own fun _ => by cases v.job <;> unfold Job.owner <;> ordinary_writes⟩
      cases v.job <;> exact ⟨ready.tables,ready.sources⟩

theorem Ready.model (p : Phases w) : Ready st p.defined := by
  have all := w.completed
  rw [p.visits] at all
  have model := (show Log.Safe (Check.inUnit 0 (Check.lowerModel false)) from
    fun b _ => Log.Safe.inUnit (Log.Safe.lowerModel _ b)).run p.model
  have later := (Log.chainQueue p.second).history (List.forall_mem_append.mp all).2
  have same := w.output
  rw [p.finished] at same
  refine ⟨?_,(visitSources p).1⟩
  exact (model.tables.symm.trans later.tables.symm).trans
    (congrArg (Log.indexes true) same).symm

/-- In an unselected block only an ordinary owner at the reserved unit
needs the syntactic exclusion. A generated body can reuse its syntax. -/
theorem Other.apart {u sp} (other : Other u sp v) (done : Completed v)
    (line : Slots.Line st v) (hit : blockAt v = some q)
    (ordinary : Log.owner q.start = none) (same : q.start.cur = u) :
    AtMost (resolution sp) (Slots.bodySites q.item) 0 := by
  obtain ⟨unit,mono,_⟩ := (Log.visitLog done).block _ hit
  rw [(line.block _ hit).2.1]
  apply other _ (unit.symm.trans same)
  cases gen : Slots.generated v.job with
  | false => rfl
  | true => rw [mono gen] at ordinary; contradiction

/-- The remaining checks that could have supplied an inherited ordinary
target. The receiver is checked before entering the body, even in a
visit whose own body runs in a different recording mode. -/
inductive OrdinaryWrite (p : Phases w) (u : Nat) (sp : Span) (k : String) : Prop where
  | setup : Installs u sp k w.source p.declared → OrdinaryWrite p u sp k
  | model : Ready st p.defined → Installs u sp k p.defined p.lowered → OrdinaryWrite p u sp k
  | receiver {s t : St} {owner : Ident} {ty : Check.Ty} : Ready st s → (Check.namedType owner).run s = .ok (ty,t) →
      Installs u sp k s t → OrdinaryWrite p u sp k
  | selected {s : St} : Ready st s → LocalWrite s u sp k → OrdinaryWrite p u sp k
  | other {q : BodyHistory.Block} {t : St} : Ready st q.start →
      (Log.owner q.start = none → q.start.cur = u →
        AtMost (resolution sp) (Slots.bodySites q.item) 0) →
      (checkBlock q.sig q.item).run q.start = .ok ((),t) →
      Installs u sp k q.start t → OrdinaryWrite p u sp k

theorem OrdinaryWrite.visit {u sp k} {p : Phases w} (mem : v ∈ w.visits)
    (change : Installs u sp k v.before v.after)
    (inside : ∀ q t, blockAt v = some q → Ready st q.start →
      (checkBlock q.sig q.item).run q.start = .ok ((),t) →
      Installs u sp k q.start t → OrdinaryWrite p u sp k) : OrdinaryWrite p u sp k := by
  have ready := Ready.visit mem
  obtain ⟨q,hit,receiver | block⟩ := change.atVisit (w.completed v mem)
  · obtain ⟨_,_,_,_,_,run,write⟩ := receiver
    exact .receiver ready run write
  · obtain ⟨t,run,write⟩ := block
    exact inside q t hit (ready.block hit) run write

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Sites
