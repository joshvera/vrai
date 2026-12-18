import Pipeline.Surface.Tr.Whole.Records.BodyNestedValue

/-! F0019, #440. Select a checked statement by its position, then lift
a recording anywhere in its operands through the whole callable. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open _root_.Surface.Check (St V)
open BodyHistory BodyHistory.Slots
open BodyStmt (Suffixes Head binding)
open BodyLimits (ScanCx RequestRoots roots)

namespace StatementSlot
variable {d n : Nat} {act : Bool} {b a u z t : St} {ret : Check.Ty}
  {tail x : Expr} {ss before after : List Stmt} {stmt : Stmt} {out : Option V}

theorem splitAt (run : Suffixes d ret tail z act out b (before ++ stmt :: after)) :
    ∃ a t, TailSlot.Prefix d act a b before ∧ Head a t act d stmt ∧
      (if act then Check.stepStmtAt d stmt else binding d stmt).run a = .ok ((),t) ∧
      Suffixes d ret tail z act out t after := by
  induction before generalizing b with
  | nil =>
    cases run with
    | cons actual head rest => exact ⟨_,_,.here,head,actual,rest⟩
  | cons _ _ ih =>
    cases run with
    | cons first _ rest =>
      obtain ⟨_,_,pre,head,actual,last⟩ := ih rest
      exact ⟨_,_,.next first pre,head,actual,last⟩

theorem during (run : Suffixes d ret tail z act out b ss) : Pass.During b z := by
  induction run with
  | value check => exact (((Pass.step d).exprAt _ _).progress (b := true) check).during
  | action check => exact (((Pass.step d).stepAt _ _).progress (b := true) check).during
  | @cons mode _ _ _ x _ first _ _ ih =>
    have _ih := Pass.step d
    have ok : Pass.Safe (if mode then Check.stepStmtAt d x else binding d x) := by
      cases mode
      · cases x <;> simp only [Bool.false_eq_true,↓reduceIte,binding] <;> checker_effect
      exact _ih.stepStmtAt _
    exact (ok.progress (b := true) first).during.trans ih

structure Inside (d : Nat) (act : Bool) (a : St) (stmt : Stmt) (x : Expr) (u : St) : Prop where
  cost : ∀ n, Cost x.sp (statements n stmt) 1
  protect : ∀ {mode n t}, let k := focus mode x.sp
    State k a → a.record = true → Room x.sp (statements n stmt) 1 →
    (if act then Check.stepStmtAt d stmt else binding d stmt).run a = .ok ((),t) →
    State (save k u) t ∧ Recorded k x u

theorem Inside.costSuffix (site : Inside d act a stmt x u) :
    Cost x.sp (suffixSites n (before ++ stmt :: after) tail) 1 := by
  induction before with
  | nil => rw [List.nil_append,suffixCons]; exact Cost.seq (site.cost _) growsSuffix
  | cons _ _ ih => rw [List.cons_append,suffixCons]; exact Cost.seq growsStmt ih

theorem Inside.keep {mode} (site : Inside d act a stmt x u)
    (pre : TailSlot.Prefix d act a b before)
    (h : State (focus mode x.sp) b) (active : b.record = true)
    (room : Room x.sp (suffixSites n (before ++ stmt :: after) tail) 1)
    (trace : Suffixes d ret tail z act out b (before ++ stmt :: after)) :
    State (save (focus mode x.sp) u) z ∧ Recorded (focus mode x.sp) x u := by
  induction pre with
  | here =>
    rw [List.nil_append,suffixCons] at room
    obtain ⟨node,last⟩ := room.split (site.cost _) growsSuffix
    cases trace with
    | cons actual _ rest =>
      obtain ⟨held,saved⟩ := site.protect h active node actual
      exact ⟨afterSuffix rest (last.none growsSuffix) held,saved⟩
  | next first _ ih =>
    rw [List.cons_append,suffixCons] at room
    obtain ⟨front,rest⟩ := room.split growsStmt site.costSuffix
    obtain ⟨prior,flag⟩ := afterHead (child.stmt (k := focus mode x.sp) (d := n)
      fun _ => front.none growsStmt) h first
    cases trace with
    | cons check _ more =>
      rw [first] at check
      cases check
      exact ih prior (flag.trans active) rest more

theorem probesAt {rest : List Stmt}
    (pre : TailSlot.Prefix d true a b before)
    (start : Before d z ss b (before ++ rest)) : Before d z ss a rest := by
  induction pre with
  | here => exact start
  | next first _ ih => exact ih (.next start first)

def Probed (c : ScanCx) (act : Bool) (a : St) (stmt : Stmt) : Prop :=
  act = true → ∀ {p ann e sp want u call z}, stmt = .let_ p ann e sp →
    (ann.mapM (Check.tyAt (checkDepth-2))).run a = .ok (want,u) →
    (Check.actionCallAt (checkDepth-2) e).run u = .ok (some call,z) →
    ProbeAt c e call z

structure Checked (c : ScanCx) (act : Bool) (stmt : Stmt) : Prop where
  registry : BodyStmt.Guard.Registry c.st
  ready : c.unit < c.st.units.size ∧ c.st.opaqueTys = []
  head : ∃ a t, Head a t act (checkDepth-1) stmt ∧
    (if act then Check.stepStmtAt (checkDepth-1) stmt else binding (checkDepth-1) stmt).run a = .ok ((),t) ∧
    Index.State (Index.extent a) a ∧ a.cur = c.unit ∧ Pass.During t c.st ∧
    Probed c act a stmt ∧
    ∀ {x u}, Inside (checkDepth-1) act a stmt x u → Saved c u x.sp

end StatementSlot

theorem RecordedSuffix.statement {g m} {c : ScanCx} {f : FnItem}
    {rs : RequestRoots c.st} {act before stmt after tail sp}
    (evidence : RecordedSuffix g m c f act (before ++ stmt :: after) tail)
    (selected : roots c.st = .ok rs) (body : f.body = .mk (before ++ stmt :: after) tail sp) :
    StatementSlot.Checked c act stmt := by
  obtain ⟨_,_,_,_,loop,entry,result,loc,tables,reg,ready,_,probes,save⟩ := evidence.interval selected body
  obtain ⟨a,t,pre,head,actual,more⟩ := StatementSlot.splitAt loop
  obtain ⟨valid,_,home⟩ := pre.indices entry result
  refine ⟨reg,ready,a,t,head,actual,valid,home.trans loc,(StatementSlot.during more).trans tables,?_,?_⟩
  · intro action p ann e span want u call z shape read probe
    subst act stmt
    exact probes rfl (StatementSlot.probesAt pre .here) read probe
  intro x u site
  exact save (x := x) site.costSuffix fun _ h active room {_ _} trace =>
    site.keep pre h active room trace

namespace StatementSlot
variable {c : ScanCx} {act : Bool} {s : Span} {e : Expr} {p : Pattern}

theorem Checked.guard (checked : Checked c act (.require e s)) : ValueRecording c e := by
  obtain ⟨a,t,head,actual,valid,home,later,_,keep⟩ := checked.head
  cases head with
  | guard test =>
    obtain ⟨_,run⟩ := ValueRun.full test
    refine ⟨checked.registry,checked.ready,_,_,_,_,run,valid,
      Index.Good.some (Index.Nominal.scalar (by trivial)),home,later,?_⟩
    intro y u site
    apply keep
    refine ⟨site.cost,?_⟩
    intro mode n z k h active room other
    rw [actual] at other
    cases other
    exact site.protect h active room

theorem Checked.matching (checked : Checked c act (.requireLet p e s)) : ValueRecording c e := by
  obtain ⟨a,t,head,actual,valid,home,later,_,keep⟩ := checked.head
  cases head with
  | matching test pat miss =>
    obtain ⟨_,run⟩ := ValueRun.full test
    have patEff := ((Pass.step _).patternAt _ _ _).progress (b := true) pat
    have missEff := (Pass.Safe.missing _ _).progress (b := true) miss
    refine ⟨checked.registry,checked.ready,_,_,_,_,run,valid,Index.Good.none,home,
      patEff.during.trans (missEff.during.trans later),?_⟩
    intro y u site
    apply keep
    refine ⟨fun n => Cost.seq growsVisit (site.cost n),?_⟩
    intro mode n z k h active room other
    rw [actual] at other
    cases other
    rw [statements] at room
    obtain ⟨held,snap⟩ := site.protect h active (room.split growsVisit (site.cost n)).2
    have after := ((step _).patternAt _ _ _ held pat).1
    exact ⟨(Safe.missing _ _ after miss).1,snap⟩

end StatementSlot
end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
