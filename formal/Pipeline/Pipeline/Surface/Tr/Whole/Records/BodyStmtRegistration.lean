import Pipeline.Surface.Tr.Whole.Records.BodyStmtHeaders
import Pipeline.Surface.Tr.Whole.Records.BodyStmtEarly

/-! F0019, #440. Establish the classification invariant when the
checker actually registers each impl, before checking signatures. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Sites
open _root_.Surface
open _root_.Surface.Check (M St)
open BodyHistory BodyHistory.Slots BodyLimits.Occurrence

variable {s t st : St} {g : Graph} {m : String} {w : History g m st}
  {rs : BodyLimits.RequestRoots st} {v : Visit} {α β : Type}

private theorem members {xs : List α} {init out : β} {step : α → β → M (ForInStep β)}
    {P : St → Prop} (run : (forIn xs init step).run s = .ok (out,t)) (start : P s)
    (h : ∀ x ∈ xs, ∀ b a r z, P a → (step x b).run a = .ok (r,z) → P z) : P t := by
  induction xs generalizing init s with
  | nil => rw [List.forIn_nil] at run; cases run; exact start
  | cons x xs ih =>
    rw [List.forIn_cons] at run
    obtain ⟨r,z,first,rest⟩ := bindRun run
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp h
    have mid := head _ _ _ _ start first
    cases r with
    | done => cases rest; exact mid
    | yield => exact ih rest mid tail

private structure Valid (st s : St) : Prop where
  env : Classification s st
  src : Registry.Sources (InstanceSource st) s

private theorem Valid.progress (h : Valid st s) (p : Log.Progress true s t) : Valid st t := by
  have tables := p.tables
  simp only [Log.indexes,↓reduceIte,Option.some.injEq,Prod.mk.injEq] at tables
  exact ⟨⟨h.env.units.trans tables.1.symm,h.env.names.trans tables.2.2.1.symm,
    h.env.generic.trans tables.2.2.2.1.symm⟩,p.origins rfl _ h.src⟩

private theorem Valid.cur (h : Valid st s) (u : Nat) : Valid st {s with cur := u} :=
  ⟨⟨h.env.units,h.env.names,h.env.generic⟩,h.src.generic,h.src.builtin,h.src.pending⟩

set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

theorem declared (env : Pass.Env s st)
    (run : Check.declareCallables.run s = .ok ((),t))
    (src : Registry.Sources (InstanceSource st) s) :
    Registry.Sources (InstanceSource st) t := by
  unfold Check.declareCallables at run
  rw [StateT.run_bind,StateT.run_get,pure_bind] at run
  obtain ⟨⟨⟩,_,loop,last⟩ := bindRun run
  cases last
  refine (members (P := Valid st) loop ⟨⟨env.units,env.names,env.generic⟩,src⟩ ?_).src
  intro u hu acc a r b prior ok
  clear run loop
  dsimp only at ok
  obtain ⟨⟨⟩,_,inside,done⟩ := bindRun ok
  cases done
  obtain ⟨z,body,rfl⟩ := Pass.inUnitEffect inside
  obtain ⟨file,x,unit,afterUnit⟩ := bindRun body
  obtain ⟨returns,y,prep,checking⟩ := bindRun afterUnit
  cases unit
  have mid : Valid st y ∧ y.cur = u := by
    refine members (P := fun b => Valid st b ∧ b.cur = u) prep ⟨prior.cur u,rfl⟩ ?_
    intro item mem acc d res e start one
    obtain ⟨good,cur⟩ := start
    clear inside body afterUnit prep checking
    cases item <;> dsimp only at one <;> try (cases one; exact ⟨good,cur⟩)
    case trait tr =>
      split at one
      · obtain ⟨_,_,methods,last⟩ := bindRun one
        cases last
        refine members (P := fun b => Valid st b ∧ b.cur = u) methods ⟨good,cur⟩ ?_
        intros _ _ _ _ _ _ h eq
        cases eq; exact h
      · cases one; exact ⟨good,cur⟩
    case impl i =>
      have source : Pass.HasImpl d.units d.cur i := by
        rw [cur,← good.env.units]
        exact ⟨by rw [env.units]; exact List.mem_range.mp hu, by rw [prior.env.units]; exact mem⟩
      obtain ⟨flag,_,builtin,next⟩ := bindRun one
      cases builtinRead builtin
      cases flag
      · obtain ⟨mono,_,read,more⟩ := bindRun next
        cases monoRead read
        split at more
        · rename_i hit
          have yes := (Bool.and_eq_true _ _ |>.mp hit).2
          subst mono
          obtain ⟨_,_,key,rest⟩ := bindRun more
          cases key
          obtain ⟨_,_,update,last⟩ := bindRun rest
          cases update; cases last
          have reg : Registry.Methods (InstanceSource st) u i := by
            rw [← cur]
            exact fun _ h => instanceSource good.env source h (.inr read)
          exact ⟨⟨⟨good.env.units,good.env.names,good.env.generic⟩,good.src.addGeneric reg _⟩,cur⟩
        · cases more; exact ⟨good,cur⟩
      · obtain ⟨_,_,update,last⟩ := bindRun next
        cases update; cases last
        have reg : Registry.Methods (InstanceSource st) u i := by
          rw [← cur]
          exact fun _ h => instanceSource good.env source h (.inl builtin)
        exact ⟨⟨⟨good.env.units,good.env.names,good.env.generic⟩,good.src.addBuiltin reg⟩,cur⟩
  exact (mid.1.progress ((show Log.Safe _ from by check_log).run checking)).cur _

/-- The committed checker run starts with empty registries. Both
registration branches install source methods classified for stamping. -/
theorem sources (p : Phases w) : Registry.Sources (InstanceSource st) p.declared := by
  have start : Registry.Sources (InstanceSource st) w.source := by
    rw [recordingStartOfStable (w := w) (resolvedInputStability w)]
    exact .start _
  have run := p.setup
  unfold declarations at run
  obtain ⟨_,_,types,h⟩ := bindRun run
  obtain ⟨_,_,consts,h⟩ := bindRun h
  obtain ⟨_,_,givens,h⟩ := bindRun h
  obtain ⟨_,d,defs,h⟩ := bindRun h
  obtain ⟨⟨⟩,e,calls,h⟩ := bindRun h
  obtain ⟨_,_,derived,h⟩ := bindRun h
  obtain ⟨_,_,specs,finish⟩ := bindRun h
  have before := (((Registry.types types).trans (Registry.consts consts)).trans
      ((Log.Safe.checkGivens.run givens).origins rfl)).trans ((Log.Safe.defineTypes.run defs).origins rfl)
  have tail : Pass.Progress true e p.declared :=
    ((Pass.Safe.declareDerived.progress derived).trans (Pass.Safe.declareSpecs.progress specs)).trans
      (Pass.Safe.defineConsts.progress finish)
  have env := ((Pass.declare calls).trail.env.trans tail.toEffect.env).trans
    ((Pass.direct p.calls).effect.toEffect.env.trans (Pass.logs p).1.env)
  have middle := declared env calls (before _ start)
  have after := ((Log.Safe.declareDerived.run derived).trans (Log.Safe.declareSpecs.run specs)).trans
    (Log.Safe.defineConsts.run finish)
  exact after.origins rfl _ middle

theorem queuedSource (p : Phases w)
    (mem : v ∈ w.visits) (gen : Slots.generated v.job = true) :
    InstanceSource st (home v.job) v.job.item := by
  rw [p.visits,List.append_assoc] at mem
  rcases List.mem_append.mp mem with direct | queue
  · have pos := List.mem_map_of_mem (f := Visit.job) direct
    rw [(Pass.direct p.calls).jobs] at pos
    obtain ⟨_,_,job⟩ := List.mem_map.mp pos
    rw [← job] at gen
    contradiction
  · have steps : ∀ v ∈ w.visits, Registry.Keep v.before v.after :=
      fun v h => (Log.visitLog (w.completed v h)).origins
    have model := (show Log.Safe (Check.inUnit 0 (Check.lowerModel false)) from
      fun b _ => Log.Safe.inUnit (Log.Safe.lowerModel _ b)).run p.model
    obtain ⟨mb,eq,src⟩ := Registry.Sources.visits p (sources p) steps (model.origins rfl) v queue
    rw [eq]
    exact src

/-- In both scheduling modes any other direct visit is disjoint.
An instance visit can reuse the same syntax in its own table. -/
theorem neighbors {i q pre pat ann e s xs tail loc sp recv args}
    (selected : BodyLimits.roots st = .ok rs) (p : Phases w)
    (atQ : At w i q) (site : Calls.CallSite e sp recv args)
    (body : q.item.body = .mk (pre ++ .let_ pat ann e s :: xs) tail loc) :
    ∃ v, w.visits[i]? = some v ∧ blockAt v = some q ∧
      w.visits = w.visits.take i ++ v :: w.visits.drop (i+1) ∧
      ∀ u ∈ w.visits.take i ++ w.visits.drop (i+1),
        Slots.generated u.job = false → home u.job = home v.job →
        AtMost (resolution sp) (bodySites u.job.item) 0 := by
  obtain ⟨v,pos,hit,cut,ordinary⟩ := directNeighbors selected atQ site body
  refine ⟨v,pos,hit,cut,?_⟩
  cases gen : Slots.generated v.job with
  | false => exact ordinary gen
  | true =>
    have mem := List.mem_of_getElem? pos
    have src := queuedSource p mem gen
    have row := lines p (Pass.unique (BodyLimits.roots_distinctDeclarations selected)) mem
    rw [← (row.block _ hit).2.1] at src
    intro u other plain unit
    apply instanceNeighbor selected (reservedBody site body) src _ plain unit (w := w)
    rw [cut]
    exact List.mem_append.mpr ((List.mem_append.mp other).imp_right fun h => .tail _ h)

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Sites
