import Pipeline.Surface.Tr.Whole.Records.BodyExprReach

/-! F0019, #440. Global constructor tables at selected expression visits. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
open _root_.Surface
open _root_.Surface.Check (St)
variable {st b a : St} {rs : BodyLimits.RequestRoots st} {c : Cx} {d n : Nat}

section
open BodyHistory (At History checkedAt phases blockAt enter lookup bindResult)
open BodyHistory.Pass (Tables intervals)

/-- Either registry can certify that the owner predates the visit.
Even an ambiguous constructor entry certifies allocation of its owners. -/
def ListedOwner (st : St) (id : Nat) : Prop :=
  (∃ key, st.names.get? key = some (.def_ id)) ∨
    ∃ key cs i, st.ctors.get? key = some cs ∧ (id,i) ∈ cs

structure GlobalCtors (b st : St) : Prop where
  globals : b.ctors = st.ctors
  listed : ∀ id, ListedOwner st id → id < b.types.size ∧ st.types[id]? = b.types[id]?

theorem GlobalCtors.later {z : St} (ready : GlobalCtors b st) (step : Tables b z) :
    GlobalCtors z st := by
  refine ⟨step.globals.trans ready.globals,?_⟩
  intro id hit
  obtain ⟨bound,row⟩ := ready.listed id hit
  exact ⟨Nat.lt_of_lt_of_le bound step.size,row.trans (step.rows _ bound).symm⟩

/-- At the beginning of a scheduled visit the entire job and the later
jobs preserve every allocated row. The snapshot bounds both registries. -/
private theorem beforeVisit {g m} {h : History g m st} {v}
    (mem : v ∈ h.visits) : GlobalCtors v.before st := by
  obtain ⟨ph⟩ := phases h
  have after := ((BodyHistory.Pass.Safe.job _).tables (h.completed v mem)).trans
    (((intervals ph).cut v mem).2.toTables)
  have snapshot := (BodyHistory.Index.snapshots h v mem).1
  refine ⟨after.globals.symm,?_⟩
  intro id listed
  have bound : id < v.before.types.size := by
    rcases listed with ⟨key,hit⟩ | ⟨key,cs,i,hit,mem⟩
    · rw [after.names] at hit
      exact snapshot.names key _ hit
    · rw [after.globals] at hit
      exact snapshot.ctors key _ hit _ mem
  exact ⟨bound,after.rows id bound⟩

/-- Use the interval before this visit, then account for lookup, owner
and parameter computations before entering its body. -/
theorem GlobalCtors.entry {g m i q} {h : History g m st} (visit : At h i q) :
    GlobalCtors q.start st := by
  obtain ⟨v,hv,pos⟩ := Option.bind_eq_some_iff.mp visit.position
  have ready := beforeVisit (h := h) (List.mem_of_getElem? hv)
  obtain ⟨k,sig,z,read,_⟩ := checkedAt h hv
  rw [blockAt,read] at pos
  cases sig with
  | none => contradiction
  | some a =>
    change (enter v.job k a z).toOption = some q at pos
    cases result : enter v.job k a z with
    | error _ => rw [result] at pos; contradiction
    | ok p =>
      rw [result] at pos; cases pos
      unfold lookup at read
      obtain ⟨⟨_,u⟩,key,last⟩ := bindResult read
      have state := (Prod.mk.inj (Prod.mk.inj (Except.ok.inj last)).2).2
      subst z
      unfold enter at result
      obtain ⟨⟨owner,y⟩,own,rest⟩ := bindResult result
      obtain ⟨⟨body,b⟩,args,last⟩ := bindResult rest
      have one := (show BodyHistory.Pass.Safe v.job.key by
        cases v.job <;> unfold BodyHistory.Job.key <;> checker_effect).tables key
      have two := (show BodyHistory.Pass.Safe v.job.owner by
        cases v.job <;> unfold BodyHistory.Job.owner <;> checker_effect).tables own
      have three := (show BodyHistory.Pass.Safe (BodyHistory.parameters v.job.item a owner) by
        unfold BodyHistory.parameters; checker_effect).tables args
      cases last
      have localState : Tables v.before (v.job.localState v.before) := by
        cases v.job <;> exact .same rfl rfl rfl rfl rfl rfl rfl
      apply (ready.later (localState.trans (one.trans (two.trans three)))).later
      cases v.job <;> exact .same rfl rfl rfl rfl rfl rfl rfl

theorem RootSite.globalCtors {g m r b c step d u x w fuel}
    (checked : Check.checkModel g m true = .ok st) (selected : BodyLimits.roots st = .ok rs)
    (entry : BodyEntry.Entry rs step r b c (.graph g m))
    (site : RootSite rs r b step d u x w fuel) : GlobalCtors u st := by
  obtain ⟨h⟩ := BodyHistory.checkedHistory checked
  obtain ⟨_,_,committed,_,_,_,_,entered,_⟩ := entry.block
  obtain ⟨_,found,_⟩ := BodySound.requestedArity entry.requested
  obtain ⟨_,_,pos,key⟩ := BodyHistory.callableCoverage h selected found
  obtain ⟨_,_,visit,_,first,_⟩ := (BodySound.dispatch pos).2
  rw [key] at first
  rw [BodyEntry.entryUnique committed first] at entered
  have ready := (GlobalCtors.entry visit).later (BodyHistory.Pass.Safe.enter.tables entered)
  cases site with
  | returned _ _ probe => exact ready.later (((BodyHistory.Pass.step _).actionCallAt _).tables probe)
  | _ => exact ready

private theorem bindingTables {b z : St} {stmt}
    (head : (BodyStmt.binding d stmt).run b = .ok ((),z)) : BodyHistory.Pass.Tables b z := by
  have safe : BodyHistory.Pass.Safe (BodyStmt.binding d stmt) := by
    have _ih := BodyHistory.Pass.step d
    cases stmt <;> unfold BodyStmt.binding <;> checker_effect
  exact safe.tables head

/-- Predicate bindings and action steps preserve the registry, including
when a previous statement allocated new types. -/
theorem GlobalCtors.statement {g m b tail step xs n Γ c}
    (h : History g m st) (selected : BodyLimits.roots st = .ok rs)
    (path : BodyStmt.StmtPath rs tail step d b xs n Γ c) : GlobalCtors b st := by
  induction path with
  | root entry _ =>
    obtain ⟨_,_,committed,_,_,_,_,entered,_⟩ := entry.block
    obtain ⟨_,found,_⟩ := BodySound.requestedArity entry.requested
    obtain ⟨_,_,pos,key⟩ := BodyHistory.callableCoverage h selected found
    have hit := (BodySound.dispatch pos).1
    rw [key] at hit
    obtain ⟨_,_,visit,_,first⟩ := BodyEntry.committedOfSource h (BodyStmt.replayInput h) hit
    rw [BodyEntry.entryUnique committed first] at entered
    exact (GlobalCtors.entry visit).later (BodyHistory.Pass.Safe.enter.tables entered)
  | @suffix d b m stmt rest j cost Γ c Δ cx parent head move ih =>
    apply ih.later
    cases step with
    | true => exact ((BodyHistory.Pass.step d).stepStmtAt stmt).tables head
    | false => exact bindingTables head

theorem GlobalCtors.atStatement {b tail step xs n Γ c}
    (site : BodyStmt.StmtReached rs step d b xs tail n Γ c)
    (selected : BodyLimits.roots st = .ok rs) : GlobalCtors b st := by
  obtain ⟨_,_,checked⟩ := site.checked
  obtain ⟨h⟩ := BodyHistory.checkedHistory checked
  exact GlobalCtors.statement h selected site.path

theorem NameVisit.tables {tail want c b ss fuel cx a y w k}
    (visit : NameVisit d tail want c b ss fuel cx a y w k) : BodyHistory.Pass.Tables b a := by
  induction visit with
  | tailValue => exact .refl _
  | rhs _ read =>
    have _ih := BodyHistory.Pass.step d
    refine BodyHistory.Pass.Safe.tables ?_ read
    checker_effect
  | later head _ ih => exact (bindingTables head).trans ih

end

section
open BodyHistory.Pass (Tables Safe step)

private theorem exprTables {x w v} (run : (Check.exprAt d x w).run b = .ok (v,a)) :
    Tables b a := ((step d).exprAt x w).tables run

private theorem IfPrefix.tables {w test yes other hint}
    (start : IfPrefix d b w test yes other a hint) : Tables b a := by
  obtain ⟨_,_,_,_,seed⟩ := start
  cases seed with
  | direct => exact .refl _
  | @search pick _ _ _ _ _ first =>
    cases pick with
    | some i =>
      obtain ⟨_,_,block,_⟩ := first
      exact ((step d).blockAt _ _).tables block
    | none =>
      obtain ⟨flag,_,fallback⟩ := first
      cases flag with
      | true =>
        obtain ⟨eq,_⟩ := fallback
        subst a
        exact .refl _
      | false =>
        obtain ⟨_,run,_⟩ := fallback
        exact exprTables run

private theorem IfFirst.tables {w test yes other hint y}
    (first : IfFirst d b w test yes other a hint y) : Tables b a := by
  obtain ⟨_,_,_,start,guard,_⟩ := first
  exact start.tables.trans (exprTables guard)

private theorem ElsePosition.tables {w test yes other u hint y t result}
    (pos : ElsePosition d b w yes other u hint y a t result)
    (first : IfFirst d b w test yes other u hint y) : Tables b a := by
  cases pos with
  | early => exact .refl _
  | later _ block _ => exact first.tables.trans (((step d).blockAt _ _).tables block)

private theorem Element.tables {xs ws e t m} (pos : Element d b xs ws n a e t m) : Tables b a := by
  induction pos with
  | here => exact .refl _
  | later run _ ih => exact (exprTables run).trans ih

private theorem RowPosition.tables {xs kw vw j e t} (pos : RowPosition d b xs kw vw j a e t) :
    Tables b a := by
  induction pos with
  | key => exact .refl _
  | value run => exact exprTables run
  | later key value _ ih => exact (exprTables key).trans ((exprTables value).trans ih)

private theorem StepPosition.tables {xs pre is w j t} (pos : StepPosition d xs pre b is w j a t) :
    Tables b a := by
  induction pos with
  | here => exact .refl _
  | next _ run _ ih => exact (exprTables run).trans ih
  | skip _ _ ih => exact ih

private theorem ListPosition.tables {xs w j t} (pos : ListPosition d xs b w j a t) :
    Tables b a := by
  cases pos with
  | first => exact .refl _
  | direct _ seen => exact seen.tables
  | later _ run seen => exact (exprTables run).trans seen.tables

private theorem PairPosition.tables {l r left e t} (pos : PairPosition d b l r left a e t) :
    Tables b a := by
  cases pos with
  | lhs | rhs => exact .refl _
  | inferred _ run | sibling _ run => exact exprTables run

private theorem MemberOrder.tables {l r j t u w} (order : MemberOrder d b l r j a t u w) :
    Tables b a ∧ Tables b u := by
  cases order with
  | bits _ run _ _ => exact ⟨.refl _,((step _).exprInnerAt _ _).tables run⟩
  | ints _ run _ | context _ _ run _ => exact ⟨.refl _,exprTables run⟩
  | container _ _ run _ _ => exact ⟨exprTables run,.refl _⟩

private theorem Slot.tables {sp i kind w e t m} (pos : Slot c sp i b kind w n d a e t m) :
    Tables b a := by
  cases pos with
  | initializer _ start _ pre _ _ _ => exact (recordStartTables start).trans pre.tables
  | spread _ start _ => exact recordEndTables start
  | fallback first _ pos => exact pos.tables first
  | entry seen => exact seen.tables
  | seq seen | set seen _ => exact seen.tables
  | member order _ seen => exact order.tables.2.trans seen.tables

private theorem Spine.tables {op j e} (tree : Spine op d j b e a) : Tables b a := by
  induction tree with
  | leaf _ run => exact exprTables run
  | branch _ _ run ih => exact ih.trans (exprTables run)

private theorem ArithSpine.tables {op t j e v} (tree : ArithSpine op d t j b e v a) : Tables b a := by
  induction tree with
  | leaf _ run _ => exact exprTables run
  | branch _ run _ _ ih => exact ih.trans (exprTables run)

private theorem TypedOp.Spine.tables {op w e v} (tree : TypedOp.Spine op d w b e v a) :
    Tables b a := by
  have _ih := step d
  induction tree with
  | start _ pair combine =>
    refine Tables.trans ?_ (((step d).binaryValuesAt _ _ _ _).tables combine)
    refine Safe.tables ?_ pair
    unfold TypedOp.first
    checker_effect
  | extend _ pair combine ih =>
    refine ih.trans (.trans ?_ (((step d).binaryValuesAt _ _ _ _).tables combine))
    refine Safe.tables ?_ pair
    unfold TypedOp.next
    checker_effect

private theorem Prefix.tables {arms input is w hint}
    (pre : Prefix d arms input b is w a hint) : Tables b a := by
  induction pre with
  | nil => exact .refl _
  | cons enter pat body leave _ ih =>
    exact (Safe.enter.tables enter).trans ((((step d).patternAt _ _ _).tables pat).trans
      ((exprTables body).trans ((Safe.leave.tables leave).trans ih)))

private theorem RowAt.tables {arms input target w p e u hint}
    (row : RowAt d arms input target b w p e u a hint) : Tables b a := by
  obtain ⟨_,_,_,_,_,_,pre,_,entered⟩ := row.start
  obtain ⟨_,run⟩ := row.pattern
  exact pre.tables.trans ((Safe.enter.tables entered).trans (((step d).patternAt _ _ _).tables run))

/-- The selected recording supplies each callable's initial registry.
Carry it to the child in checker order, even when that order differs
from expression syntax or a seed is checked early. -/
theorem VisitPath.globalCtors {actual e w} (path : VisitPath rs c actual d b e w n)
    (selected : BodyLimits.roots st = .ok rs) : GlobalCtors b st := by
  induction path with
  | root checked entry pos => exact pos.globalCtors checked selected entry
  | predicate site | guard site | guardLet site => exact GlobalCtors.atStatement site selected
  | returned site _ probe =>
    exact (GlobalCtors.atStatement site selected).later (((step _).actionCallAt _).tables probe)
  | seqFilter _ _ enter ih => exact ih.later (Safe.enter.tables enter)
  | seqValue _ _ enter guard _ _ _ ih =>
    have start := ih.later (Safe.enter.tables enter)
    cases guard with
    | absent => exact start
    | present checked => exact start.later (exprTables checked)
  | ifGuard _ _ start _ ih => exact ih.later start.tables
  | ifElseTail _ _ _ first pos ih => exact ih.later (pos.tables first)
  | ifThen _ _ _ first enter pos ih =>
    exact ((ih.later first.tables).later (Safe.enter.tables enter)).later pos.tables
  | blockChild _ _ enter pos ih => exact (ih.later (Safe.enter.tables enter)).later pos.tables
  | item _ _ pos ih => exact ih.later pos.tables
  | argument _ _ pos _ _ _ ih => exact ih.later pos.tables
  | heldField _ _ _ _ _ ih | guarded _ _ _ _ _ _ ih => exact ih
  | indexKey _ _ run _ _ _ ih => exact ih.later (exprTables run)
  | endpoint _ _ child ih =>
    rcases child with ⟨_,rfl⟩ | ⟨_,_,run⟩
    · exact ih
    · exact ih.later (exprTables run)
  | operand _ _ _ _ pos ih | compared _ _ _ _ pos ih
  | subset _ _ _ pos _ _ ih | typedOrder _ _ _ _ _ _ pos ih => exact ih.later pos.tables
  | probe _ _ order ih => exact ih.later order.tables.1
  | container _ _ order _ _ ih => exact ih.later order.tables.2
  | memberBound _ _ order pos ih =>
    have start := ih.later order.tables.2
    rcases pos with ⟨_,rfl⟩ | ⟨_,_,run⟩
    · exact start
    · exact start.later (exprTables run)
  | typedRight _ _ _ _ prev ih =>
    rcases prev with ⟨_,run⟩ | tree
    · exact ih.later (exprTables run)
    · exact ih.later tree.tables
  | typedSibling _ _ _ prev ih =>
    cases prev with
    | head _ _ _ run => exact ih.later (exprTables run)
    | later _ tree => exact ih.later tree.tables
  | arithRight _ _ _ _ tree ih | logicRight _ _ _ _ tree ih => exact ih.later tree.tables
  | arm _ _ child _ _ _ row _ _ _ _ _ ih =>
    exact (ih.later (exprTables child)).later row.tables
  | _ => assumption

end

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
