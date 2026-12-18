import Pipeline.Surface.Tr.Whole.Records.BodyBoundAlias
import Pipeline.Surface.Tr.Whole.Records.BodyExprRegistry

/-! F0019, #440. Trace generic declarations, explicit type aliases
and abstract types supplied by a use. A supplied target belongs to the
importer's file even when its lookup key belongs to a nested unit. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface BodyHistory
open _root_.Surface.Check (St M)
open BodyExpr.Lexical (Keeps)

namespace BoundOrigin
variable {g : Graph} {m : String} {s t st : St} {w : History g m st}
  {k : String} {u : Nat} {target : TypeExpr}

/-- Retain both the declaration key and the file containing the
expression. The prefix of a given includes the import name. -/
inductive AliasTarget (st : St) : String → Nat → TypeExpr → Prop where
  | direct {u : Nat} {a : TypeItem} {te} (lt : u < st.units.size)
      (mem : Item.type a ∈ st.units[u]!.file.items) (decl : a.def_ = .alias te) :
      AliasTarget st (st.units[u]!.pre ++ a.name.text) u te
  | supplied {u : Nat} {imp : UseItem} {n te sp} (lt : u < st.units.size)
      (mem : Item.use imp ∈ st.units[u]!.file.items) (arg : Given.type n te sp ∈ imp.givens) :
      AliasTarget st (st.units[u]!.pre ++ imp.name.text ++ "::" ++ n.text) u te

theorem AliasTarget.source (hit : AliasTarget st k u target) : DeclarationType st u target := by
  cases hit with
  | direct lt mem decl => exact .alias lt mem decl
  | supplied lt mem arg => exact .given lt mem arg

private theorem links (hist : History g m st) : ∃ f, Slots.Linked f st.units := by
  have source := hist.input
  rw [recordingStartOfStable (w := hist) (resolvedInputStability hist)] at source
  unfold resolve at source
  split at source <;> try contradiction
  obtain ⟨_,_,a⟩ := bindResult source
  obtain ⟨_,_,b⟩ := bindResult a
  obtain ⟨⟨f,plain⟩,_,c⟩ := bindResult b
  obtain ⟨_,_,d⟩ := bindResult c
  obtain ⟨us,units,last⟩ := bindResult d
  have link := Slots.linked units
  have eq : us = st.units := congrArg Check.St.units (Except.ok.inj last)
  exact ⟨f,eq ▸ link⟩

/-- Keep the key as well as the home unit. Two modules can each
declare a generic with the same unqualified name. -/
def GenericRows {α : Type} (st : St) (item : α → Item) (name : α → Ident)
    (rows : Std.HashMap String (α × Nat)) : Prop :=
  ∀ k r u, rows.get? k = some (r,u) →
    u < st.units.size ∧ item r ∈ st.units[u]!.file.items ∧ k = st.units[u]!.pre ++ (name r).text

private theorem GenericRows.insert {α : Type} {item : α → Item} {name : α → Ident}
    {rows : Std.HashMap String (α × Nat)} {r : α} (prior : GenericRows st item name rows)
    (lt : u < st.units.size) (mem : item r ∈ st.units[u]!.file.items) :
    GenericRows st item name (rows.insert (st.units[u]!.pre ++ (name r).text) (r,u)) := by
  intro key x i hit
  rw [Std.HashMap.get?_insert] at hit
  split at hit
  · rename_i eq
    cases Option.some.inj hit
    exact ⟨lt,mem,(eq_of_beq eq).symm⟩
  · exact prior _ _ _ hit

private def Rows (st s : St) :=
  (∀ k te u, s.names.get? k = some (.alias te u) → AliasTarget st k u te) ∧
  GenericRows st .type TypeItem.name s.genericTypes ∧
  GenericRows st .struct StructItem.name s.genericStructs

private theorem genericCheck {name params v}
    (run : (Check.declareGeneric name params).run s = .ok (v,t)) : t = s := by
  suffices Keeps (· = s) (Check.declareGeneric name params) from this rfl run
  unfold Check.declareGeneric Check.q Check.unit
  lexical_effect

private theorem install {x : Ident} {row : Check.TypeName} (prior : Rows st s)
    (new : ∀ te u, row = .alias te u → AliasTarget st (s.units[s.cur]!.pre ++ x.text) u te)
    (run : (Check.declareTypeName x row).run s = .ok ((),t)) : Rows st t := by
  unfold Check.declareTypeName at run
  split at run
  · contradiction
  simp only [Check.q,Check.unit,StateT.run_bind,StateT.run_get,pure_bind,StateT.run_pure] at run
  split at run
  · contradiction
  cases run
  refine ⟨?_,prior.2⟩
  intro k te u hit
  rw [Std.HashMap.get?_insert] at hit
  split at hit
  · rename_i eq; rw [← eq_of_beq eq]; exact new _ _ (Option.some.inj hit)
  · exact prior.1 _ _ _ hit

private theorem supplied {f name x} (link : Slots.Linked f st.units) (us : s.units = st.units)
    (lt : s.cur < st.units.size) (run : (Check.givenType name).run s = .ok (x,t)) :
    t = s ∧ AliasTarget st (s.units[s.cur]!.pre ++ name.text) x.2 x.1 := by
  obtain ⟨same,imp,n,sp,used,arg,eq⟩ := ConstantRows.givenTypeSource run
  rw [us] at used
  obtain ⟨valid,mem,pre⟩ := link.origin _ lt _ _ used
  rw [us,pre (List.ne_nil_of_mem arg),← eq]
  exact ⟨same,.supplied valid mem arg⟩

private theorem concrete (st : St) (x : Ident) (id : Nat) :
    Keeps (Rows st) (Check.declareTypeName x (.def_ id)) := by
  intro s prior v t run
  cases v
  exact install prior (by intros; contradiction) run

private theorem declared {f} (link : Slots.Linked f st.units)
    (run : Check.declareTypes.run (BodyEntry.recordingStart st) = .ok ((),t)) :
    Rows st t := by
  unfold Check.declareTypes at run
  rw [StateT.run_bind,StateT.run_get,pure_bind] at run
  obtain ⟨_,b,atoms,tail⟩ := bindRun run
  clear run
  have pass : Pass.Progress true (BodyEntry.recordingStart st) b := by
    refine (show Pass.Safe _ from ?_).progress atoms
    checker_effect
  rw [StateT.run_bind,StateT.run_get,pure_bind] at tail
  obtain ⟨gs,mid,loop,last⟩ := bindRun tail
  clear tail
  dsimp only at last loop
  split at last
  · contradiction
  cases last
  have start : b.units = st.units ∧ Rows st b := by
    refine ⟨(pass.tables rfl).units,?_⟩
    simp [Rows,GenericRows,(pass.tables rfl).names,(pass.tables rfl).generic,
      (pass.names rfl).2,BodyEntry.recordingStart]
  rw [start.1] at loop
  refine (BodyExpr.Registry.members (P := fun a => a.units = st.units ∧ Rows st a) ?_ start loop).2
  intro i inside acc a pre r z step
  obtain ⟨_,_,inner,last⟩ := bindRun step
  cases last
  obtain ⟨y,body,rfl⟩ := Pass.inUnitEffect inner
  obtain ⟨_,_,read,items⟩ := bindRun body
  cases read
  obtain ⟨_,_,rows,ret⟩ := bindRun items
  cases ret
  clear loop inner items body step atoms
  suffices h : y.units = st.units ∧ y.cur = i ∧ Rows st y from ⟨h.1,h.2.2⟩
  refine BodyExpr.Registry.members (P := fun w => w.units = st.units ∧ w.cur = i ∧ Rows st w)
    ?_ (s := {a with cur := i}) ⟨pre.1,rfl,pre.2⟩ rows
  intro item mem gs w prior v q hit
  have eff : Pass.Progress false w q := by
    refine (show ∀ p, Pass.From false p _ from ?_) w (.refl _) hit
    checker_effect
  refine ⟨(congrArg BodyLimits.Cache.Source.units eff.input).trans prior.1,eff.cur.trans prior.2.1,?_⟩
  change item ∈ a.units[i]!.file.items at mem
  rw [pre.1] at mem
  have keep := concrete st
  have lt := List.mem_range.mp inside
  cases item <;> dsimp only at hit
  all_goals try cases hit; exact prior.2.2
  · split at hit
    · obtain ⟨_,_,check,rest⟩ := bindRun hit
      cases genericCheck check
      cases rest
      refine ⟨prior.2.2.1,?_,prior.2.2.2.2⟩
      dsimp only
      rw [prior.1,prior.2.1]
      exact prior.2.2.2.1.insert lt mem
    split at hit
    · rename_i te decl
      obtain ⟨_,_,read,more⟩ := bindRun hit
      cases read
      obtain ⟨⟨⟩,_,put,done⟩ := bindRun more
      cases done
      refine install prior.2.2 ?_ put
      intro _ _ eq
      cases eq
      rw [prior.1,prior.2.1]
      exact .direct lt mem decl
    · refine (show Keeps (Rows st) _ from ?_) prior.2.2 hit
      unfold Check.pushType Check.q Check.unit
      lexical_effect
    · rw [StateT.run_bind,StateT.run_get,pure_bind] at hit
      split at hit
      · obtain ⟨⟨te,parent⟩,_,arg,more⟩ := bindRun hit
        obtain ⟨rfl,src⟩ := supplied link prior.1 (prior.2.1.symm ▸ lt) arg
        obtain ⟨⟨⟩,_,put,done⟩ := bindRun more
        cases done
        exact install prior.2.2 (by intro _ _ eq; cases eq; exact src) put
      · refine (show Keeps (Rows st) _ from ?_) prior.2.2 hit
        unfold Check.modelHasInductive Check.pushType Check.q Check.unit
        lexical_effect
  · split at hit
    · obtain ⟨_,_,check,rest⟩ := bindRun hit
      cases genericCheck check
      cases rest
      refine ⟨prior.2.2.1,prior.2.2.2.1,?_⟩
      dsimp only
      rw [prior.1,prior.2.1]
      exact prior.2.2.2.2.insert lt mem
    refine (show Keeps (Rows st) _ from ?_) prior.2.2 hit
    unfold Check.pushType Check.q Check.unit
    lexical_effect

/-- Filling reserved rows can extend the type and constructor tables.
All lookups of aliases still use the map installed by declareTypes. -/
private theorem definitionFrame (run : Check.defineTypes.run s = .ok ((),t)) :
    t.names = s.names ∧ t.genericTypes = s.genericTypes ∧ t.genericStructs = s.genericStructs := by
  let same := fun a : St => a.names = s.names ∧ a.genericTypes = s.genericTypes ∧
    a.genericStructs = s.genericStructs
  have locked {α} {work : M α} (safe : Pass.Safe work) : Keeps same work := by
    intro a prior v b check
    have step := safe.progress (b := true) check
    exact ⟨(step.names rfl).1.trans prior.1,(step.tables rfl).generic.trans prior.2.1,
      (step.names rfl).2.trans prior.2.2⟩
  have fields := fun fs => locked (Pass.Safe.fields fs)
  have ty := fun te => locked (Pass.Safe.ty te)
  have named := fun name => locked (Pass.Safe.namedType name)
  suffices Keeps same Check.defineTypes from this ⟨rfl,rfl,rfl⟩ run
  unfold Check.defineTypes Check.inUnit Check.setKind Check.q Check.unit
  lexical_effect

theorem definitionNames (run : Check.defineTypes.run s = .ok ((),t)) : t.names = s.names :=
  (definitionFrame run).1

/-- Both generic maps survive registration, ordinary checks and queue
drains. Env carries the struct map and Tables carries the type map. -/
private theorem finalRows (p : Phases w) : Rows st st := by
  obtain ⟨file,link⟩ := links w
  have start := p.setup
  rw [recordingStartOfStable (w := w) (resolvedInputStability w)] at start
  unfold declarations at start
  obtain ⟨⟨⟩,a,types,h⟩ := bindRun start
  obtain ⟨⟨⟩,b,consts,h⟩ := bindRun h
  obtain ⟨⟨⟩,c,givens,h⟩ := bindRun h
  obtain ⟨⟨⟩,z,defs,h⟩ := bindRun h
  obtain ⟨⟨⟩,e,calls,h⟩ := bindRun h
  obtain ⟨_,f,derived,h⟩ := bindRun h
  obtain ⟨_,_,specs,finish⟩ := bindRun h
  have post : Pass.Progress true e p.declared :=
    ((Pass.Safe.declareDerived.progress derived).trans (Pass.Safe.declareSpecs.progress specs)).trans
      (Pass.Safe.defineConsts.progress finish)
  have headers := Pass.declare calls
  have env := (headers.after post).trail.env.trans
    ((Pass.direct p.calls).effect.toEffect.env.trans (Pass.logs p).1.env)
  have tables := (headers.tables.trans (post.tables rfl)).trans (Pass.intervals p).total.toTables
  have supplied := Pass.Safe.checkGivens.progress (b := true) givens
  obtain ⟨ns,ts,ss⟩ := definitionFrame defs
  have rows := declared link types
  unfold Rows
  rw [env.names,tables.generic,env.generic,ns,ts,ss,(supplied.names rfl).1,
    (supplied.tables rfl).generic,(supplied.names rfl).2,(ConstantRows.install consts).1]
  exact rows

/-- Final name lookup implies source membership, independently of
whether the alias type was computed or retrieved from the cache. -/
theorem aliasTarget (p : Phases w) (found : st.names.get? k = some (.alias target u)) :
    AliasTarget st k u target := (finalRows p).1 _ _ _ found

theorem genericRows (p : Phases w) :
    GenericRows st .type TypeItem.name st.genericTypes ∧
    GenericRows st .struct StructItem.name st.genericStructs := (finalRows p).2

theorem AliasWrite.source {d key value ty} (hit : AliasWrite s d key value ty)
    (p : Phases w) (later : st.names = s.names) :
    ∃ name te home stack z, AliasTarget st name home te ∧ DeclarationType st home te ∧
      s.aliasTys.get? name = none ∧
      let start := declarationStart {s with aliasStack := name :: (stack ++ s.aliasStack)} home []
      (Check.tyAt d te).run start = .ok (ty,z) ∧ Inserted key value start z := by
  obtain ⟨name,te,home,stack,z,found,cold,_,checked,new⟩ := hit
  rw [← later] at found
  have origin := aliasTarget p found
  exact ⟨name,te,home,stack,z,origin,origin.source,cold,checked,new⟩

/-- When an owner lookup inserts a bound, its terminal target is
source syntax. The visit interval supplies name agreement. -/
theorem JobSource.locate {v : Visit} {key value} (site : JobSource v key value)
    (p : Phases w) (mem : v ∈ w.visits) :
    (∃ home te start ty z, DeclarationType st home te ∧ start.cur = home ∧
      (Check.tyAt (checkDepth - 2) te).run start = .ok (ty,z) ∧ Inserted key value start z) ∨
    ∃ q d, blockAt v = some q ∧ (checkBlock q.sig q.item).run q.start = .ok ((),d) ∧
      Inserted key value q.start d := by
  rcases site.resolve with ⟨ty,hit⟩ | body
  · have all := Pass.intervals p
    have same : st.names = (v.job.localState v.before).names := by
      have before := all.total.names.trans (all.cut v mem).1.names.symm
      cases v.job <;> exact before
    obtain ⟨_,te,u,_,z,_,src,_,run,write⟩ := hit.source p same
    exact .inl ⟨u,te,_,ty,z,src,rfl,run,write⟩
  · exact .inr body

end BoundOrigin

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
