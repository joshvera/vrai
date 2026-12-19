import Pipeline.Surface.Tr.Whole.Records.BodyRecordingSchedule
import Pipeline.Surface.Tr.Whole.Records.BodyStmtWant
import Pipeline.Surface.Tr.Whole.Records.BodyExprProjection
import Pipeline.Surface.Tr.Whole.Records.BodyStmtUnary
import Pipeline.Surface.Tr.Whole.Records.BodyStmtReads
import Pipeline.Surface.Tr.Whole.Records.BodyQuantWant

/-! F0019, #440. Destination frames needed at an initializer. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Want
open _root_.Surface
open _root_.Surface.Check (St V)
open BodyHistory.Slots (Address)

open BodyHistory.RecordingFrame (CommittedInterval)
open BodyQuant (wantPolicy wantFrame wantAddress wantSlot LiteralTree)

abbrev Interval (k : Address) := CommittedInterval (wantPolicy k)

open BodyHistory BodyHistory.Slots
open BodyHistory.RecordingFrame (localFocus Carries)
open BodyQuant (DirectResult)

def Separated (e : SExpr) : Prop := Good (localFocus e.sp) e.k

private theorem source {e tail : SExpr} {u ret act d b xs n}
    (slot : SlotInSuffix e u ret tail act d b xs)
    (room : Room e.sp (suffixSites n xs tail) 1) : Separated e := by
  refine Slots.children (k := localFocus e.sp) (e := e) (d := n) ?_ rfl
  induction slot with
  | next _ _ ih =>
    rw [suffixCons] at room
    exact ih (room.split growsStmt growsSuffix).2
  | result eq _ => rw [suffixNil,eq] at room; exact room
  | matching =>
    rw [suffixCons,statements] at room
    exact ((room.split (Cost.seq growsVisit (costRoot n e)) growsSuffix).1.split
      growsVisit (costRoot n e)).2
  | @value _ _ _ ann | @step _ _ _ ann =>
    rw [suffixCons,statements] at room
    have pair := Cost.seq (growsOpt (o := ann) (sp := e.sp) (f := fun t =>
      BodyLimits.Occurrence.visit n (.ty t)) (fun _ => growsVisit)) (costRoot n e)
    have head := (room.split (Cost.seq growsVisit pair) growsSuffix).1
    exact ((head.split growsVisit pair).2.split (growsOpt fun _ => growsVisit) (costRoot n e)).2

theorem separated {st : St} {rs : BodyLimits.RequestRoots st} {e b z d w v u p ann s xs tail n Γ c act}
    (selected : BodyLimits.roots st = .ok rs)
    (here : StmtReached rs act (if act then d+1 else d) b (.let_ p ann e s :: xs) tail n Γ c)
    (start : BeforeRhs (p := p) act d b ann e w z)
    (expr : (Check.exprAt d e w).run z = .ok (v,u)) : Separated e := by
  have slot : SlotInSuffix e u (if act then rs.state else .bool) tail act
      (if act then d+1 else d) b (.let_ p ann e s :: xs) := by
    cases act
    · exact .value start expr
    · obtain ⟨plain,_,read,probe⟩ := start
      exact .step (here.notChoice selected plain) read probe expr
  obtain ⟨_,_,hc⟩ := here.checked
  obtain ⟨witness⟩ := checkedHistory hc
  obtain ⟨_,_,_,q,_,_,visit,occ,_⟩ := here.path.slot witness selected slot
  obtain ⟨_,_,_,_,_,_,_,body,_,_,pos,_⟩ := occ
  obtain ⟨job,atJob,hit⟩ := Option.bind_eq_some_iff.mp visit.position
  obtain ⟨ph⟩ := phases witness
  have row := lines ph (Pass.unique (BodyLimits.roots_distinctDeclarations selected))
    (List.mem_of_getElem? atJob)
  have room := sourceRoom (BodyLimits.roots_spanInjective selected) row.unit row.source e.sp
  rw [← (row.block _ hit).2.1,bodySites,body,show checkDepth = (checkDepth-1)+1 from rfl,
    blockSites] at room
  exact source pos room

/-- These operations evaluate their operands, with at most a
resolution write after the last child. -/
inductive OperandBody (accept : SExpr → Prop) : SExpr → Prop where
  | unary {op x s} : accept x → OperandBody accept (.mk (.unary op x) s)
  | field {x f s} : accept x → OperandBody accept (.mk (.field x f) s)
  | component {x i p s} : accept x → OperandBody accept (.mk (.component x i p) s)
  | index {x y s} : accept x → accept y → OperandBody accept (.mk (.index x y) s)
  | range {x y inc s} : accept x → accept y → OperandBody accept (.mk (.range x y inc) s)

abbrev DirectBody := OperandBody DirectResult

private theorem operand {k : Address} {e : SExpr} {d w}
    (shape : DirectResult e) (source : Good (localFocus k.span) e) :
    BodyQuant.KeepsWant k (Check.exprAt d e w) := by
  refine shape.keeps (sp := k.span) ?_ ?_ source
  · intro x i w tree _ s v t run
    exact .checked run fun _ _ _ ok => tree.tables ok
  · intro _ _ _ _ _ ne hit
    exact False.elim (ne hit.2.2.1)

private theorem resolution {k : Address} {sp key b m}
    (note : (Check.noteRes sp (.fn key)).run b = .ok ((),m)) : Interval k b m := by
  refine .checked note ?_
  intro a u z run
  cases u
  unfold Check.noteRes at run
  obtain ⟨_,_,get,rest⟩ := bindRun run
  cases get
  repeat' first | (cases rest; exact ⟨rfl,rfl⟩) | split at rest

/-- The checker visits the same operands whether a direct-result
proof supplies their intervals or a block traversal threads its
source invariant through each operand. -/
theorem OperandBody.carries {accept : SExpr → Prop} {d x w b m v}
    {k : Focus} {r : Address} {ready : St → Prop}
    (shape : OperandBody accept x) (sep : Good k x.k)
    (child : ∀ {e i hint a y z}, i < d → accept e → Good k e →
      (Check.exprAt i e hint).run a = .ok (y,z) → Carries (wantPolicy r) ready a z)
    (note : ∀ {pos key a z}, (Check.noteRes pos (.fn key)).run a = .ok ((),z) →
      Carries (wantPolicy r) ready a z)
    (run : (Check.exprBodyAt d x w).run b = .ok (v,m)) :
    Carries (wantPolicy r) ready b m := by
  cases d with
  | zero => rw [Check.exprBodyAt] at run; contradiction
  | succ d =>
    have lt := Nat.lt_succ_self d
    cases shape with
    | @unary op _ _ x =>
      have sep := Good.takeExprKind_unary sep
      cases op with
      | not =>
        obtain ⟨_,_,hit,_⟩ := BodyExpr.notRun run
        cases notOperandRun run hit
        exact child lt x sep hit
      | neg =>
        rcases minusRun run with rfl | ⟨_,hit⟩
        · exact Carries.refl _
        exact child lt x sep hit
    | field x =>
      have sep := (Good.takeExprKind_field sep).1
      obtain ⟨_,_,_,_,hit,_,_,kind⟩ := BodyExpr.fieldRun run
      cases kind with
      | stored _ _ eq => subst m; exact child lt x sep hit
      | derived _ _ write => exact Carries.trans (child lt x sep hit) (note write)
    | component x =>
      have sep := Good.takeExprKind_component sep
      obtain ⟨_,_,hit,_⟩ := BodyExpr.componentRun run
      exact child lt x sep hit
    | index x y =>
      obtain ⟨_,_,_,_,base,_,arg⟩ := BodyExpr.indexRun run
      exact Carries.trans (child lt x sep.1 base) (child lt y sep.2 arg)
    | range x y =>
      obtain ⟨_,_,_,_,lo,hi⟩ := BodyExpr.intervalRun run
      exact Carries.trans (child lt x sep.1 lo) (child lt y sep.2 hi)

theorem DirectBody.interval {c : Cx} {owner d x w b m v}
    (shape : DirectBody x) (sep : Separated x)
    (run : (Check.exprBodyAt d x w).run b = .ok (v,m)) :
    Interval (wantAddress c x.sp owner) b m := by
  have frame := shape.carries (k := localFocus x.sp) (r := wantAddress c x.sp owner)
    (ready := fun _ => True) sep
    (fun _ leaf good checked _ => ⟨trivial,operand leaf good checked⟩)
    (fun write _ => ⟨trivial,resolution write⟩) run
  exact (frame trivial).2

/-- Leave out the initializer's own stamp and expected-type check.
Literal trees preserve both tables. Direct operands need only the
shared pointwise frame inside the initializer. -/
def Outside (c : Cx) (d : Nat) (b : St) (x : SExpr)
    (w : Option Check.Ty) (y : V) (z : St) : Prop :=
  ∃ start : St, start.wantAt = ∅ ∧ start.monoWant = ∅ ∧
    ∀ owner, owner = some c.key ∨ owner = none →
      let k := wantAddress c x.sp owner
      Interval k start b ∧ Interval k z c.st ∧
      (¬ RhsLeaf x → ¬ LiteralTree (fun _ => True) x → ¬ DirectBody x →
        ∀ {i v m}, d = i+2 → BodyExpr.Trace i b x w v m y z → Interval k b m)

private theorem read {c : Cx} {sp : Span} {b z : St}
    (runs : ∀ owner, owner = some c.key ∨ owner = none → Interval (wantAddress c sp owner) b z) :
    atState c sp z = atState c sp b := by
  change (wantSlot (wantAddress c sp (some c.key)) z).orElse (fun _ => wantSlot (wantAddress c sp none) z) =
    (wantSlot (wantAddress c sp (some c.key)) b).orElse (fun _ => wantSlot (wantAddress c sp none) b)
  rw [wantFrame (runs _ (.inl rfl)),wantFrame (runs _ (.inr rfl))]

theorem Outside.exclude {c : Cx} {d : Nat} {b z : St} {x : SExpr}
    {w : Option Check.Ty} {y : V} {dst : Check.Ty}
    (frames : Outside c d b x w y z) (sep : Separated x)
    (want : c.wantAtRec c.unit x.sp = some dst)
    (run : (Check.exprAt d x w).run b = .ok (y,z))
    (source : Origin c d b x w y z dst) : False := by
  obtain ⟨start,ordinary,keyed,runs⟩ := frames
  have prior : atState c x.sp b = none := by
    rw [read (b := start) (fun o h => (runs o h).1)]
    simp [atState,Cx.wantAtRec,ordinary,keyed]
  have after : atState c x.sp z = some dst :=
    (read (z := c.st) (fun o h => (runs o h).2.1)).symm.trans want
  by_cases tree : LiteralTree (fun _ => True) x
  · have same : atState c x.sp z = atState c x.sp b :=
      read fun _ _ => .checked run (fun _ _ _ ok => tree.tables ok)
    rw [same,prior] at after
    contradiction
  rcases source with later | ⟨_,earlier | ⟨_,nonleaf,i,v,m,depth,trace,hit⟩⟩
  · exact later after
  · rw [prior] at earlier; contradiction
  · have inside : ∀ o, o = some c.key ∨ o = none → Interval (wantAddress c x.sp o) b m := by
      intro o h
      by_cases direct : DirectBody x
      · exact direct.interval sep trace.body
      exact (runs o h).2.2 nonleaf tree direct depth trace
    rw [read inside,prior] at hit
    contradiction

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Want
