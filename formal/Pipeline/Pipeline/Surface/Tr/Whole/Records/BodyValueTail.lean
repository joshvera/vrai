import Pipeline.Surface.Tr.Whole.Records.BodyMatchSlot
import Pipeline.Surface.Tr.Whole.Records.BodyStmtAction

/-! F0019, #440. A successful value check rules out syntax that the
scanner only encounters on unchecked inputs. A direct action result
has the same value recording, one checker step below the action. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open _root_.Surface.Check (St V)
open BodyHistory BodyHistory.Slots
open BodyLimits (ScanCx RequestRoots directValue roots)
open BodyStmt (Suffixes)

variable {d n : Nat} {b z : St} {e : Expr} {sp : Span} {r : Check.Ty} {v : V}

private theorem noElse {c t want}
    (run : (Check.ifExprAt d (.mk (.if_ c t none) sp) want).run b = .ok (v,z)) : False := by
  cases d with
  | zero => rw [Check.ifExprAt] at run; contradiction
  | succ d =>
    rw [Check.ifExprAt.eq_def] at run
    dsimp -zeta only at run
    obtain ⟨_,_,loop,_⟩ := bindRun run
    rw [Std.Legacy.Range.forIn_eq_forIn_range'] at loop
    rw [show [0:checkDepth].size = (checkDepth-1)+1 from rfl] at loop
    rw [List.range'_succ,List.forIn_cons] at loop
    obtain ⟨_,_,first,_⟩ := bindRun loop
    contradiction

theorem NonValue.bodyImpossible {kind want} (form : NonValue kind)
    (body : (Check.exprBodyAt d (.mk kind sp) want).run b = .ok (v,z)) : False := by
  cases d with
  | zero => rw [Check.exprBodyAt] at body; contradiction
  | succ i =>
    rw [Check.exprBodyAt.eq_def] at body
    cases form <;> try contradiction
    case any bs _ => cases bs <;> contradiction
    exact noElse body

theorem NonValue.impossible {kind want} (form : NonValue kind)
    (run : (Check.exprAt d (.mk kind sp) want).run b = .ok (v,z)) : False := by
  obtain ⟨_,_,_,_,trace⟩ := BodyExpr.traceExpr run
  exact form.bodyImpossible trace.body

namespace TailSlot

theorem result {act out} (plain : act = true → directValue e.k = true)
    (trace : Suffixes (d+1) r e z act out b []) :
    Inside (d+1) r act b e e z ∧
    ∃ depth val, (Check.exprAt depth e (some r)).run b = .ok (val,z) := by
  have checked : ∃ depth val, (Check.exprAt depth e (some r)).run b = .ok (val,z) := by
    cases trace with
    | value run => exact ⟨_,_,run⟩
    | action run => exact ⟨d,BodyStmt.directRun (plain rfl) run⟩
  refine ⟨⟨fun _ => costRoot _ _,?_⟩,checked⟩
  intro mode n u out' k h active room other
  obtain ⟨_,_,run⟩ := checked
  have saved := Slots.snapshot h active room run
  suffices z = u by subst u; exact ⟨saved.atNode,saved⟩
  cases trace with
  | value a =>
    cases other with
    | value a' => rw [a] at a'; cases a'; rfl
  | action a =>
    cases other with
    | action a' => rw [a] at a'; cases a'; rfl

end TailSlot

structure CheckedValue (c : ScanCx) (e : Expr) : Prop where
  checked : ∃ d b w v z, (Check.exprBodyAt d e w).run b = .ok (v,z)
  recorded : ∃ t, BodyLimits.typed c e.sp = some t

theorem RecordedSuffix.checkedValue {g m} {c : ScanCx} {f : FnItem}
    {rs : RequestRoots c.st} {act ss}
    (evidence : RecordedSuffix g m c f act ss e)
    (selected : roots c.st = .ok rs) (body : f.body = .mk ss e sp)
    (plain : act = true → directValue e.k = true) : CheckedValue c e := by
  obtain ⟨_,_,_,_,trace,_,_,_,_,_,_,keep⟩ := evidence.returned selected body
  obtain ⟨site,depth,val,run⟩ := TailSlot.result (d := checkDepth-2) plain trace
  obtain ⟨record,stable,_,_⟩ := keep site
  have active := (((Pass.step depth).exprAt _ _).run (b := true) run).record.symm.trans record
  obtain ⟨_,hit,_⟩ := BodyStmt.TypeWrite.agreement run active stable
  obtain ⟨_,_,_,_,t⟩ := BodyExpr.traceExpr run
  exact ⟨⟨_,_,_,_,_,t.body⟩,_,hit⟩

variable {c : ScanCx} {p : BodyLimits.Problem} {i j : Nat} {leaf : Child}

theorem CheckedValue.isValue {kind} (ok : CheckedValue c (.mk kind sp)) : ¬ NonValue kind := by
  obtain ⟨_,_,_,_,_,run⟩ := ok.checked
  exact fun form => form.bodyImpossible run

theorem CheckedValue.noLiteral {a : CollectionLiteral}
    (ok : CheckedValue c (.mk a.kind sp)) :
    ¬ Frontier p i (.job c n (.value (.mk a.kind sp))) := by
  intro gap
  obtain ⟨_,record⟩ := ok.recorded
  change BodyLimits.typed c sp = _ at record
  generalize eq : a.kind = k at gap
  cases gap with
  | emptyType _ _ why =>
    cases why with
    | missingType _ miss => rw [miss] at record; contradiction
  | missing _ _ why =>
    cases why <;> cases a with
    | values shape => cases shape <;> contradiction
    | pairs => contradiction
  | nonValue form =>
    exact ok.isValue (eq.symm ▸ form)
  | path form | compound form =>
    rw [← eq] at form
    cases a with
    | values shape => cases shape <;> cases form
    | pairs => cases form
  | record =>
    cases a with
    | values shape => cases shape <;> contradiction
    | pairs => contradiction

theorem ChildPath.directResult (plain : directValue e.k = true)
    (path : ChildPath i (.job c n (.action e)) j leaf) (gap : Frontier p j leaf) :
    ∃ a b, i = a+1 ∧ n = b+1 ∧ ChildPath a (.job c b (.value e)) j leaf := by
  cases path with
  | here =>
    cases gap with
    | action more => cases more <;> contradiction
  | down edge rest =>
    cases edge with
    | returned => exact ⟨_,_,rfl,rfl,rest⟩
    | call edge =>
      cases edge with
      | value form | inline form => cases form <;> contradiction
    | control edge => cases edge <;> contradiction

namespace CollectionLiteral
theorem direct (a : CollectionLiteral) : directValue a.kind = true := by
  cases a with
  | values shape => cases shape <;> rfl
  | pairs => rfl

theorem uniqueKind {a b : CollectionLiteral} (eq : a.kind = b.kind) : a = b := by
  cases a
  case' values s _ => cases s
  all_goals
    cases b
    case' values s _ => cases s
    all_goals simp [kind] at eq <;> cases eq <;> rfl

theorem next {a : CollectionLiteral} {y : Child}
    (edge : ChildEdge i (.job c n (.value (.mk a.kind sp))) j y) :
    i = j+1 ∧ a.Entry c (valueBudget c n sp) y := by
  generalize eq : a.kind = k at edge
  cases edge with
  | entry item => cases uniqueKind eq; exact ⟨rfl,item⟩
  | branch h | operand h | path h | compound h =>
    rw [← eq] at h
    cases a with
    | values shape => cases shape <;> cases h
    | pairs => cases h
  | record | member =>
    cases a with
    | values shape => cases shape <;> contradiction
    | pairs => contradiction
end CollectionLiteral


theorem CheckedValue.literalEntry {a : CollectionLiteral}
    (ok : CheckedValue c (.mk a.kind sp))
    (path : ChildPath i (.job c n (.value (.mk a.kind sp))) j leaf)
    (gap : Frontier p j leaf) :
    ∃ l y, i = l+1 ∧ a.Entry c (valueBudget c n sp) y ∧ ChildPath l y j leaf := by
  cases path with
  | here => exact False.elim (ok.noLiteral gap)
  | down edge rest =>
    obtain ⟨level,entry⟩ := CollectionLiteral.next edge
    exact ⟨_,_,level,entry,rest⟩

theorem RecordedSuffix.literalEntry {g m} {f : FnItem} {a : CollectionLiteral}
    {rs : RequestRoots c.st} {act ss s}
    (evidence : RecordedSuffix g m c f act ss (.mk a.kind sp))
    (selected : roots c.st = .ok rs) (body : f.body = .mk ss (.mk a.kind sp) s)
    (path : ChildPath i (.job c n (if act then .action (.mk a.kind sp)
      else .value (.mk a.kind sp))) j leaf) (gap : Frontier p j leaf) :
    ∃ l y, i = l+1+(if act then 1 else 0) ∧
      a.Entry c (valueBudget c (if act then n-1 else n) sp) y ∧ ChildPath l y j leaf := by
  have ok := evidence.checkedValue selected body (fun _ => a.direct)
  cases act with
  | false => exact ok.literalEntry path gap
  | true =>
    obtain ⟨_,_,rfl,rfl,more⟩ := ChildPath.directResult (e := .mk a.kind sp) a.direct path gap
    obtain ⟨_,_,rfl,entry,rest⟩ := ok.literalEntry more gap
    exact ⟨_,_,rfl,entry,rest⟩

theorem CollectionLiteral.Entry.notEmpty {a : CollectionLiteral} {y seq}
    (entry : a.Entry c n y) (empty : a.requiresType = some seq) : False := by
  cases a with
  | values shape xs =>
    cases xs with
    | nil => cases entry with | item hit => simp at hit
    | cons => cases shape <;> contradiction
  | pairs => contradiction

theorem RootAt.noEmptyTail {g m} {st : St} {rs : RequestRoots st}
    {idx act root ss s} {a : CollectionLiteral} {seq}
    (member : RootAt rs idx act root) (hc : Check.checkModel g m true = .ok st)
    (selected : roots st = .ok rs)
    (init : st.callables.get? rs.initial.key = some (.action [] rs.state))
    (next : st.callables.get? rs.next.key = some (.action [rs.state] rs.state))
    (body : root.fn.body = .mk ss (.mk a.kind sp) s) (empty : a.requiresType = some seq) :
    ¬ ChildRest i (.job (BodyLimits.Failure.rootCx st root) n
      (if act then .action (.mk a.kind sp) else .value (.mk a.kind sp))) p := by
  rintro ⟨_,_,path,gap,_⟩
  have trace := member.recordedSuffix init next hc selected body
  obtain ⟨_,_,_,entry,_⟩ := trace.literalEntry selected body path gap
  exact entry.notEmpty empty

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
