import Pipeline.Surface.Tr.Whole.Records.BodyRecordValueIndex
import Pipeline.Surface.Tr.Whole.Records.BodyRecordValueSlot

/-! F0019, #440. Locate a value check before the remaining statements,
restored scope, and following visits in the selected recording. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V)
open BodyHistory
open BodyHistory.Pass (Tables)
open BodyStmt (Suffixes)

variable {st b z : St} {rs : BodyLimits.RequestRoots st} {act : Bool}
  {Γ : TyEnv} {c : Cx} {d n : Nat} {e tail : SExpr} {ss : List SStmt}
  {want : Option Check.Ty} {q : BodyHistory.Block} {s : Span}

private theorem rootEnd {g model i} {w : History g model st}
    (atQ : At w i q) (body : q.item.body = .mk ss tail s)
    (entered : Check.enter.run q.start = .ok ((),b))
    (ordinary : q.sig.action = true ∨ q.sig.result = .bool) :
    ∃ z out, Suffixes (checkDepth-1) q.sig.result tail z q.sig.action out b ss ∧
      Tables z st := by
  obtain ⟨v,hit,pos⟩ := Option.bind_eq_some_iff.mp atQ.position
  have mem := List.mem_of_getElem? hit
  obtain ⟨ph⟩ := phases w
  have later := ((Pass.intervals ph).cut _ mem).2.toTables
  obtain ⟨_,_,run,after⟩ := callableTables (w.completed v mem) pos
  obtain ⟨_,_,loop,leave⟩ := Slots.ordinarySuffixRun (BodyStmt.plainAt atQ)
    (Slots.ordinaryRoot ordinary) body entered run
  exact ⟨_,_,loop,(Pass.Safe.leave.tables leave).trans (after.trans later)⟩

theorem suffixTables (selected : BodyLimits.roots st = .ok rs)
    (site : BodyStmt.StmtReached rs act d b ss tail n Γ c) :
    ∃ z out, Suffixes d (if act then rs.state else .bool) tail z act out b ss ∧
      Tables z st := by
  obtain ⟨_,_,hc⟩ := site.checked
  have path := site.path
  clear site
  induction path with
  | root entry body =>
    obtain ⟨sig,hit,_⟩ := BodySound.requestedArity entry.requested
    obtain ⟨w,i,q,atQ,_,item,_,same,_,_,entered⟩ := committedVisit hc selected entry hit
    rw [← item] at body
    have signature : q.sig.action = act ∧
        q.sig.result = (if act then rs.state else .bool) := by
      rw [same]
      have req := entry.requested
      cases act with
      | true =>
        rcases req with ⟨_,init,_⟩ | ⟨_,next,_⟩
        · rw [init] at hit; cases hit; exact ⟨rfl,rfl⟩
        · rw [next] at hit; cases hit; exact ⟨rfl,rfl⟩
      | false =>
        obtain ⟨⟨_,test,_,rfl⟩,_⟩ := req
        have call := test.property
        unfold BodyLimits.BooleanAt at call
        rw [call] at hit
        cases hit
        exact ⟨rfl,rfl⟩
    rw [← signature.2,← signature.1]
    apply rootEnd atQ body entered
    rw [signature.1,signature.2]
    cases act <;> simp
  | suffix _ head _ ih =>
    obtain ⟨_,_,trace,post⟩ := ih
    cases trace with
    | cons first _ rest =>
      rw [head] at first
      cases first
      exact ⟨_,_,rest,post⟩

private theorem tailTables {α : Type} {f : Check.M α} {v : α}
    (run : f.run b = .ok (v,z)) (safe : Pass.Safe f) : Tables b z := safe.tables run

private theorem suffixFinish {ret out} (trace : Suffixes d ret tail z act out b ss) :
    Tables b z := by
  induction trace with
  | value run => exact ((Pass.step d).exprAt _ _).tables run
  | action run => exact ((Pass.step d).stepAt _ _).tables run
  | @cons step _ _ _ stmt _ head _ _ ih =>
    apply Tables.trans _ ih
    refine tailTables head ?_
    have _ih := Pass.step d
    split
    · exact _ih.stepStmtAt _
    cases stmt <;> unfold BodyStmt.binding <;> checker_effect

-- The checker first records the inferred type, then applies the
-- expected type. Neither continuation can invalidate a layout.
private theorem bodyTables {raw result : V} {mid : St}
    (trace : BodyExpr.Trace d b e want raw mid result z) : Tables mid z := by
  obtain ⟨_,inner,meet,_⟩ := trace.continuation
  rw [Check.exprInnerAt] at inner
  obtain ⟨_,_,head,rest⟩ := bindRun inner
  rw [trace.body] at head
  cases head
  exact (tailTables rest (by checker_effect)).trans ((Pass.Safe.expectedV _ _ _).tables meet)

private def Ends (st : St) (d : Nat) (b : St) (e : SExpr) (w : Option Check.Ty) : Prop :=
  ∃ v z, (Check.exprAt d e w).run b = .ok (v,z) ∧ Tables z st

private theorem Ends.body (done : Ends st (d+2) b e want) :
    ∃ v z, (Check.exprBodyAt d e want).run b = .ok (v,z) ∧ Tables z st := by
  obtain ⟨_,_,run,post⟩ := done
  obtain ⟨j,_,_,eq,trace⟩ := BodyExpr.traceExpr run
  have same : j = d := by omega
  subst j
  exact ⟨_,_,trace.body,(bodyTables trace).trans post⟩

private theorem pathEnd (path : ValuePath rs Γ c d b e want n)
    (selected : BodyLimits.roots st = .ok rs) : Ends st d b e want := by
  induction path with
  | predicate site =>
    obtain ⟨_,_,trace,post⟩ := suffixTables selected site
    cases trace with
    | value expr => exact ⟨_,_,expr,post⟩
  | returned site ordinary probe =>
    obtain ⟨_,_,trace,post⟩ := suffixTables selected site
    cases trace with
    | action run =>
      rw [Check.stepAt] at run
      split at run <;> try (rename_i kind; rw [kind] at ordinary; exact False.elim ordinary)
      all_goals try contradiction
      obtain ⟨_,_,check,rest⟩ := bindRun run
      rw [probe] at check
      cases check
      obtain ⟨_,_,expr,done⟩ := bindRun rest
      cases done
      exact ⟨_,_,expr,post⟩
  | @rhs i _ _ _ _ _ _ _ _ _ _ site annotation =>
    obtain ⟨_,_,trace,post⟩ := suffixTables selected site
    cases trace with
    | cons _ head rest =>
      cases head with
      | value read expr pat _ _ =>
        rw [annotation] at read
        cases read
        exact ⟨_,_,expr,(((Pass.step i).letPatternAt _ _ _).tables pat).trans
          ((suffixFinish rest).trans post)⟩
  | guard site =>
    obtain ⟨_,_,trace,post⟩ := suffixTables selected site
    cases trace with
    | cons _ head rest =>
      cases head with
      | guard expr => exact ⟨_,_,expr,(suffixFinish rest).trans post⟩
  | @scrutinee i _ _ _ _ _ _ _ _ ih | @field i _ _ _ _ _ _ _ _ _ ih
  | @component i _ _ _ _ _ _ _ _ _ ih =>
    obtain ⟨_,_,body,post⟩ := ih.body
    rw [Check.exprBodyAt.eq_def] at body
    dsimp only [Expr.k] at body
    obtain ⟨_,_,expr,tail⟩ := bindRun body
    have _ih := Pass.step i
    exact ⟨_,_,expr,(tailTables tail (by checker_effect)).trans post⟩
  | firstField _ _ record resolved lookup ih =>
    obtain ⟨_,_,body,post⟩ := ih.body
    obtain ⟨_,_,_,expr,tail,safe,_⟩ := firstFieldRun record resolved lookup body
    exact ⟨_,_,expr,(safe.tables tail).trans post⟩
  | @element i b xs s w n e a z vs pre rest _ _ position earlier ih =>
    obtain ⟨_,_,body,post⟩ := ih.body
    obtain ⟨_,_,_,expr,tail⟩ := tupleElementRun position earlier body
    have safe : Pass.Safe (rest.mapM fun p => Check.exprAt i p.1 p.2) :=
      fun flag r => Pass.listMap fun p _ => (Pass.step i).exprAt _ _ flag r
    exact ⟨_,_,expr,(safe.tables tail).trans post⟩

/-- The selected path fixes the actual checker output, including the
recording and coercion after the body and the rest of the block. -/
theorem Visit.tables {raw result : V} {mid : St} {τ : Ty}
    (here : BodyRecords.Visit rs d b e want raw mid result z n Γ c τ)
    (selected : BodyLimits.roots st = .ok rs) : Tables mid c.st := by
  obtain ⟨_,_,body,post⟩ := (pathEnd here.path selected).body
  rw [here.body] at body
  cases body
  rw [here.finalState]
  exact post

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
