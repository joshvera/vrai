import Pipeline.Surface.Tr.Whole.Records.BodySlotSuffix

/-! F0019, #440, ICR 6. Relate the post-expectedV recording at the
selected statement to the final lookup made under its caller. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records
open _root_.Surface TypedTLA
open _root_.Surface.Check (St)
open BodyStmt (TypeWrite.Survives)

namespace BodyHistory
open BodyStmt.TypeWrite

theorem Slots.Write.active {e : SExpr} {u : St} (h : Slots.Write e u) : u.record = true := by
  obtain ⟨d,_,_,_,record,run | run⟩ := h
  · exact (((Pass.step d).exprAt _ _).run (b := true) run).record.trans record
  · exact (((Pass.step d).exprInnerAt _ _).run (b := true) run).record.trans record

private theorem Slots.Committed.present {q : Block} {e : SExpr} {u st : St} {key : String}
    (h : Slots.Committed q e u st) (clean : Clean u key e.sp) :
    ∃ t, slot u key e.sp = some t := by
  have active := h.typed.active
  obtain ⟨d,w,b,v,_,visit⟩ := h.typed
  rcases visit with run | innerRun
  case inr =>
    cases d with
    | zero => rw [Check.exprInnerAt] at innerRun; contradiction
    | succ d =>
      obtain ⟨_,body⟩ := BodyExpr.innerRun innerRun
      exact ⟨_,inner body innerRun _ active clean⟩
  obtain ⟨_,_,_,_,trace⟩ := BodyExpr.traceExpr run
  obtain ⟨_,inside,meet,_⟩ := trace.continuation
  have write := inner trace.body inside
  cases w with
  | none => cases meet; exact ⟨_,write _ active clean⟩
  | some t =>
    rcases expected write (trace.accepts t rfl) meet with pre | post
    · exact ⟨_,pre _ active clean⟩
    · exact ⟨_,post _ active clean⟩

theorem Slots.Committed.survives {q : Block} {e : SExpr} {u st : St} {c : Cx}
    (h : Slots.Committed q e u st) (finalState : c.st = st)
    (unit : c.unit = u.cur) (owner : c.key = q.key) :
    Survives c u e.sp := by
  unfold Survives
  rw [Cx.tyAtRec,finalState,unit,owner]
  have clean : Clean u q.key e.sp := fun on => ⟨h.owner,(h.mono on).1⟩
  refine ⟨clean,?_⟩
  cases mode : (u.inMono || u.synthetic) with
  | false =>
    obtain ⟨miss,same⟩ := h.plain mode
    simp only [slot,mode,Bool.false_eq_true,↓reduceIte,miss,same]
    rfl
  | true =>
    obtain ⟨a,written⟩ := h.present clean
    simp only [slot,mode,↓reduceIte] at written ⊢
    rw [(h.mono mode).2,written]
    rfl

theorem Slots.Committed.read {q : Block} {e : SExpr} {u st : St} {c : Cx}
    (h : Slots.Committed q e u st) (stable : Survives c u e.sp) :
    ∃ t, c.tyAtRec c.unit e.sp = some t := by
  rw [stable.2]
  exact h.present stable.1

/-- Pick the actual visit instead of replaying a checker prefix in the
completed state. The scan is part of the shared statement. Selection
alone already gives the required source separation. -/
theorem committedExpressionSlot
    {g : Graph} {model : String} {st u : Check.St}
    {rs : BodyLimits.RequestRoots st}
    {r : BodyLimits.Root} {c : Cx}
    {i : Nat} {q : BodyHistory.Block} {e : SExpr}
    (w : BodyHistory.History g model st)
    (selected : BodyLimits.roots st = .ok rs)
    (scanned : BodyLimits.scan st = .ok ())
    (requested : BodyEntry.Requested rs q.sig.action r c)
    (picked : BodyHistory.pick w.source r.key = .ok q)
    (visit : BodyHistory.At w i q)
    (occurrence : BodyStmt.SlotInBlock q e u) :
    u.cur = r.unit ∧
    BodyStmt.TypeWrite.Survives c u e.sp := by
  clear scanned
  obtain ⟨_,hit,_⟩ := BodySound.requestedArity requested
  obtain ⟨_,_,pos,key⟩ := callableCoverage w selected hit
  have found := (BodySound.dispatch pos).1
  rw [key] at found
  obtain ⟨_,_,eq,_,owner⟩ := pickRun w found
  rw [picked] at eq
  cases eq
  have keep := declarationPreservation selected visit
  rw [owner] at keep
  have table := BodySound.selectedTables selected requested
  have home := (Prod.mk.inj (Option.some.inj (keep.item.symm.trans table))).2
  have mode : q.sig.action = true ∨ q.sig.result = .bool := by
    cases act : q.sig.action with
    | true => exact .inl rfl
    | false =>
      rw [act] at requested
      obtain ⟨⟨_,test,_,rfl⟩,_⟩ := requested
      have sig := test.property
      unfold BodyLimits.BooleanAt at sig
      have call := keep.callable
      rw [sig] at call
      right
      rw [← Option.some.inj call]
  obtain ⟨cost,localRun⟩ := Slots.fromSlot (BodyStmt.plainAt visit) mode occurrence
  have h := Slots.committed selected visit cost localRun
  obtain ⟨state,unit,key,_⟩ := BodySound.requestedContext requested
  have same := h.unit.trans home
  exact ⟨same,h.survives state (unit.trans same.symm) (key.trans owner.symm)⟩

end BodyHistory

namespace BodyStmt

/-- The path may extend locals, but the caller used for the lookup
is the caller of the committed root. -/
theorem StmtReached.survives {st b u : St} {rs : BodyLimits.RequestRoots st}
    {act : Bool} {d n : Nat} {tail e : SExpr} {ss : List SStmt} {Γ : TyEnv} {c : Cx}
    (selected : BodyLimits.roots st = .ok rs)
    (here : StmtReached rs act d b ss tail n Γ c)
    (slot : SlotInSuffix e u (if act then rs.state else .bool) tail act d b ss) :
    TypeWrite.Survives c u e.sp := by
  obtain ⟨_,_,hc⟩ := here.checked
  obtain ⟨w⟩ := BodyHistory.checkedHistory hc
  obtain ⟨_,_,_,_,req,pick,atBlock,occ,ctx⟩ := here.path.slot w selected slot
  have keep := (BodyHistory.committedExpressionSlot w selected here.scan req pick atBlock occ).2
  change TypeWrite.Survives (caller c) u e.sp
  rw [ctx]
  exact keep

end BodyStmt
end Pipeline.Surface.Tr.Fragment.Whole.Records
