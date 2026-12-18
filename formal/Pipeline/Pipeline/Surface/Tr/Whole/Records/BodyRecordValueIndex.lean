import Pipeline.Surface.Tr.Whole.Records.BodyRecordRowChecks
import Pipeline.Surface.Tr.Whole.Records.BodyRecordArmSites

/-! F0019, #440. Bounds at the input of a checked value, before
inference or a later arm can allocate new types. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
open _root_.Surface TypedTLA
open _root_.Surface.Check (St)
open BodyHistory.Index
open BodyStmt (StmtReached)

set_option maxHeartbeats 1600000

variable {st b z : St} {rs : BodyLimits.RequestRoots st} {act : Bool}
  {Γ : TyEnv} {c : Cx} {d n : Nat} {e tail : SExpr} {ss : List SStmt}
  {want : Option Check.Ty}

private theorem bindingIndex {stmt : SStmt}
    (head : (if act then Check.stepStmtAt d stmt else BodyStmt.binding d stmt).run b =
      .ok ((),z)) (valid : State (extent b) b) :
    extent b ≤ extent z ∧ State (extent z) z := by
  have ok : BodyHistory.Index.Safe (extent b)
      (if act then Check.stepStmtAt d stmt else BodyStmt.binding d stmt) := by
    split
    · exact (step d).stepStmtAt _
    have _ih := step d
    cases stmt <;> unfold BodyStmt.binding <;> checker_index
  obtain ⟨le,after,_⟩ := ok (Extent.refl _) valid head
  exact ⟨le,after⟩

private theorem atStatement (selected : BodyLimits.roots st = .ok rs)
    (site : StmtReached rs act d b ss tail n Γ c) :
    State (extent b) b ∧ (act = true → Good (extent b) rs.state) := by
  obtain ⟨g,model,hc⟩ := site.checked
  have path := site.path
  clear site
  induction path with
  | root entry _ =>
    obtain ⟨sig,hit,_⟩ := BodySound.requestedArity entry.requested
    obtain ⟨w,i,q,atQ,_,_,_,same,_,_,entered⟩ := committedVisit hc selected entry hit
    obtain ⟨le,valid,_⟩ := Safe.enter (Extent.refl _) (stateAt atQ) entered
    refine ⟨valid,?_⟩
    rintro rfl
    have good := Bound.more le (resultAt atQ)
    rw [same] at good
    rcases entry.requested with ⟨_,init,_⟩ | ⟨_,next,_⟩
    · rw [init] at hit; cases hit; exact good
    · rw [next] at hit; cases hit; exact good
  | suffix _ head _ ih =>
    obtain ⟨le,valid⟩ := bindingIndex head ih.1
    exact ⟨valid,fun action => Bound.more le (ih.2 action)⟩

private theorem tupleIndex {xs : List SExpr} {k : Extent}
    (expected : Good k want) : Good k (componentChecks xs want) := by
  unfold componentChecks
  apply Good.zip (fun _ _ => trivial)
  split
  · split
    · exact Good.listMap (Good.tupleTy (Good.unsome expected)) fun _ h => Good.some h
    · exact Good.listMap (fun _ _ => trivial) fun _ _ => Good.none
  · exact Good.listMap (fun _ _ => trivial) fun _ _ => Good.none

private theorem prefixIndex {fs gs} (rows : RowChecks d fs b gs z)
    (valid : State (extent b) b) (fields : Good (extent b) fs) :
    extent b ≤ extent z ∧ State (extent z) z := by
  induction rows with
  | nil => exact ⟨Extent.refl _,valid⟩
  | cons lookup checked _ ih =>
    have good := Good.some (Good.field (fields _ (List.mem_of_find?_eq_some lookup)))
    cases checked with
    | explicit expr =>
      obtain ⟨le,ok,_⟩ := (step d).exprAt _ _ good (Extent.refl _) valid expr
      obtain ⟨more,last⟩ := ih ok (Bound.more le fields)
      exact ⟨Extent.trans le more,last⟩
    | shorthand path _ =>
      obtain ⟨le,ok,_⟩ := (step d).pathExprAt _ _ good (Extent.refl _) valid path
      obtain ⟨more,last⟩ := ih ok (Bound.more le fields)
      exact ⟨Extent.trans le more,last⟩

theorem RowStart.index {p args a} (start : RowStart d p args b a)
    (valid : State (extent b) b) : extent b ≤ extent a ∧ State (extent a) a := by
  rcases start with rfl | ⟨_,_,_,_,_,_,run⟩
  · exact ⟨Extent.refl _,valid⟩
  obtain ⟨le,ok,_⟩ := (step d).instGenericAt _ _ _ (Extent.refl _) valid run
  exact ⟨le,ok⟩

private theorem rowIndex {p args a id fs gs} (start : RowStart d p args b a)
    (decl : a.types[id]!.kind = .struct fs) (rows : RowChecks d fs a gs z)
    (valid : State (extent b) b) :
    State (extent z) z ∧ Good (extent z) fs ∧ Good (extent z) (Check.Ty.def_ id) := by
  have first := (start.index valid).2
  have kind := Good.kind (Good.arrayBang (i := id) first.types (by checker_index))
  rw [decl] at kind
  have fields := Good.records kind
  obtain ⟨le,after⟩ := prefixIndex rows first fields
  have allocated : id < a.types.size := by
    by_cases lt : id < a.types.size
    · exact lt
    rw [getElem!_def,Array.getElem?_eq_none (Nat.le_of_not_gt lt)] at decl
    contradiction
  exact ⟨after,Bound.more le fields,Bound.more le (Nominal.single allocated)⟩

private theorem writtenIndex {p args gs base s x g}
    (field : WrittenField d b p args gs base s want z x e g)
    (valid : State (extent b) b) (expect : Good (extent b) want) :
    State (extent z) z ∧ Good (extent z) (some g.ty) := by
  obtain @⟨_,_,a,fs,_,_,_,_,_,id,_,_,route,_,earlier,lookup,_,_⟩ := field
  have seen : State (extent z) z ∧ Good (extent z) fs := by
    cases route with
    | record start decl =>
      obtain ⟨after,fields,_⟩ := rowIndex start decl earlier valid
      exact ⟨after,fields⟩
    | @named _ i _ cs _ _ start ctor ctors =>
      obtain ⟨le,first⟩ := start.index valid
      obtain ⟨_,ok,hit⟩ := (step d).resolveCtorAt _ _ (Bound.more le expect)
        (Extent.refl _) first ctor
      obtain ⟨_,_,values⟩ := Safe.variantCtors (.def_ id) (by checker_index)
        (Extent.refl _) ok ctors
      have fields : Good (extent a) (cs.getD [])[i]!.fields :=
        Good.fields (Good.bang (Good.getD values Good.nil) (Good.makeCtor Good.nil))
      obtain ⟨more,after⟩ := prefixIndex earlier ok fields
      exact ⟨after,Bound.more more fields⟩
  exact ⟨seen.1,Good.some (Good.field (seen.2 _ (List.mem_of_find?_eq_some lookup)))⟩

theorem ValuePath.index (path : ValuePath rs Γ c d b e want n)
    (selected : BodyLimits.roots st = .ok rs) :
    State (extent b) b ∧ Good (extent b) want := by
  induction path with
  | predicate site | guard site =>
    exact ⟨(atStatement selected site).1,Good.some (by checker_index)⟩
  | @returned _ _ i b z _ e site _ probe =>
    obtain ⟨valid,ret⟩ := atStatement selected site
    obtain ⟨le,after,_⟩ := (step i).actionCallAt e (Extent.refl _) valid probe
    exact ⟨after,Good.some (Bound.more le (ret rfl))⟩
  | @rhs _ _ i b _ ann _ _ _ _ _ _ _ site annotation =>
    have ok : BodyHistory.Index.Safe (extent b) (ann.mapM (Check.tyAt i)) :=
      optMap (fun _ _ => trivial) fun _ _ => (step i).tyAt _
    exact (ok (Extent.refl _) (atStatement selected site).1 annotation).2
  | scrutinee _ _ ih | field _ _ _ ih | markedField _ _ _ ih
  | getter _ _ _ ih | markedGetter _ _ _ ih
  | component _ _ ih | markedComponent _ _ ih => exact ⟨ih.1,Good.none⟩
  | spread _ _ last ih =>
    obtain ⟨_,_,start,decl,rows,_⟩ := last
    obtain ⟨after,_,owner⟩ := rowIndex start decl rows ih.1
    exact ⟨after,Good.some owner⟩
  | written _ _ field ih | computed _ _ field _ ih => exact writtenIndex field ih.1 ih.2
  | firstField _ _ record _ lookup ih =>
    have row := ih.1.types _ (Array.mem_toList_iff.mpr (Array.mem_of_getElem? record))
    have fields := Good.records (Good.kind row)
    exact ⟨ih.1,Good.some (Good.field (fields _ (List.mem_of_find?_eq_some lookup)))⟩
  | @element _ _ i b xs s w n e a z vs pre rest _ _ _ _ position earlier ih =>
    have all := tupleIndex (xs := xs) ih.2
    rw [position] at all
    have before : Good (extent b) pre := fun _ mem => all _ (List.mem_append_left _ mem)
    have item : Good (extent b) (e,a) := all _ (List.mem_append_right _ (.head _))
    have ok : BodyHistory.Index.Safe (extent b)
        (pre.mapM fun p => Check.exprAt i p.1 p.2) :=
      listMap before fun _ _ _ h => (step i).exprAt _ _ h.2
    obtain ⟨le,valid,_⟩ := ok (Extent.refl _) ih.1 earlier
    exact ⟨valid,Bound.more le item.2⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
