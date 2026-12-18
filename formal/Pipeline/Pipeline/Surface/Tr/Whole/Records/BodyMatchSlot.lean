import Pipeline.Surface.Tr.Whole.Records.BodyTailSlot
import Pipeline.Surface.Tr.Whole.Records.BodyValueArms
import Pipeline.Surface.Tr.Whole.Records.BodyActionArms

/-! F0019, #440. The span budget isolates the scrutinee from its
enclosing expression and from all arms, in either checker order. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open _root_.Surface.Check (St M V)
open BodyHistory BodyHistory.Slots
open BodyLimits.Occurrence
namespace MatchSlot
variable {d n : Nat} {b u z : St} {x : Expr} {xs : List Arm} {s : Span}
  {v sv : V} {want : Option Check.Ty} {state : Check.Ty} {k : Focus}

private theorem afterFirst {names : Bool} {k : FocusAt names} {α} [Support α] {f : M V} {g : V → M α} {a}
    (run : (f >>= g).run b = .ok (a,z)) (first : f.run b = .ok (sv,u))
    (h : State k u) (later : Slots.Safe k (g sv)) : State k z := by
  obtain ⟨_,_,hit,rest⟩ := bindRun run
  rw [first] at hit
  cases hit
  exact (later h rest).1

set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

theorem action (run : (Check.stepAt (d+1) (.mk (.match_ x xs) s) state).run b = .ok ((),z))
    (first : (Check.exprAt d x none).run b = .ok (sv,u))
    (h : State k u) (_arms : Good k xs) : State k z := by
  have _ih := step d
  rw [Check.stepAt.eq_def] at run
  dsimp only [_root_.Surface.Expr.k] at run
  refine afterFirst run first h ?_
  checker_slots

theorem valueAt {names : Bool} {k : FocusAt names}
    (run : (Check.exprBodyAt (d+1) (.mk (.match_ x xs) s) want).run b = .ok (v,z))
    (first : (Check.exprAt d x none).run b = .ok (sv,u))
    (h : State k u) (_arms : Good k xs) : State k z := by
  have _ih := step d
  rw [Check.exprBodyAt.eq_def] at run
  dsimp only [_root_.Surface.Expr.k] at run
  refine afterFirst run first h ?_
  checker_slots

theorem value (run : (Check.exprBodyAt (d+1) (.mk (.match_ x xs) s) want).run b = .ok (v,z))
    (first : (Check.exprAt d x none).run b = .ok (sv,u))
    (h : State k u) (_arms : Good k xs) : State k z :=
  valueAt run first h _arms

theorem wrapInner {e : Expr} {a : V}
    (run : (Check.exprInnerAt (d+1) e want).run b = .ok (a,z))
    (body : (Check.exprBodyAt d e want).run b = .ok (v,u))
    (h : State k u) (clear : k.clear e.sp) : State k z := by
  have _ih := step d
  rw [Check.exprInnerAt.eq_def] at run
  refine afterFirst run body h ?_
  checker_slots

local notation "walk" => BodyLimits.Occurrence.visit

theorem costOfAt {names : Bool} {sp : Span} (inside : ∀ m, ByRole.Cost sp (walk m (.expr x)) 1 (role names)) :
    ByRole.Cost sp (walk n (.expr (.mk (.match_ x xs) s))) 1 (role names) := by
  cases n with
  | zero => intro a b h; contradiction
  | succ n =>
    rw [BodyLimits.Occurrence.visit]
    exact ByRole.Cost.seq ByRole.growsAdd (ByRole.Cost.seq (inside n) (ByRole.growsList fun _ => ByRole.growsVisit))

theorem separateAt {names : Bool} {k : FocusAt names} {sp : Span} (same : k.key.span = sp)
    (inside : ∀ m, ByRole.Cost sp (walk m (.expr x)) 1 (role names))
    (room : ByRole.Room sp (walk (n+1) (.expr (.mk (.match_ x xs) s))) 1 (role names)) :
    ByRole.Room sp (walk n (.expr x)) 1 (role names) ∧ Good k xs ∧ k.clear s := by
  rw [BodyLimits.Occurrence.visit] at room
  have arms := ByRole.growsList (sp := sp) (role := role names) (l := xs) (f := fun a => walk n (.arm a))
    fun _ => ByRole.growsVisit
  obtain ⟨parent,rest⟩ := room.split ByRole.growsAdd (ByRole.Cost.seq (inside n) arms)
  obtain ⟨node,others⟩ := rest.split (inside n) arms
  refine ⟨node,fun a mem => child.arm (d := n) ?_,?_⟩
  · intro _
    rw [same]
    exact (others.none arms).each (fun _ => ByRole.growsVisit) _ mem
  cases names
  case true => trivial
  intro _ eq
  obtain ⟨l,r,hit,apart⟩ := parent.none ByRole.growsAdd
  cases hit
  rw [eq,same] at apart
  change (pin sp :: l).count (pin sp) = l.count (pin sp) at apart
  simp at apart

theorem costOf {sp : Span} (inside : ∀ m, Cost sp (walk m (.expr x)) 1) :
    Cost sp (walk n (.expr (.mk (.match_ x xs) s))) 1 :=
  costOfAt (names := false) inside

theorem separate {sp : Span} (same : k.key.span = sp)
    (inside : ∀ m, Cost sp (walk m (.expr x)) 1)
    (room : Room sp (walk (n+1) (.expr (.mk (.match_ x xs) s))) 1) :
    Room sp (walk n (.expr x)) 1 ∧ Good k xs ∧ k.clear s :=
  separateAt same inside room

theorem cost : Cost x.sp (walk n (.expr (.mk (.match_ x xs) s))) 1 :=
  costOf (fun m => costRoot m x)

variable {mode : Mode}

private theorem beginMatch
    (h : State (focus mode x.sp) b) (active : b.record = true)
    (room : Room x.sp (walk n (.expr (.mk (.match_ x xs) s))) 1)
    (first : (Check.exprAt d x none).run b = .ok (sv,u)) :
    Recorded (focus mode x.sp) x u ∧ Good (save (focus mode x.sp) u) xs ∧
      (save (focus mode x.sp) u).clear s := by
  cases n with
  | zero => obtain ⟨_,_,bad,_⟩ := room; contradiction
  | succ n =>
    obtain ⟨node,arms,clear⟩ := separate (k := save (focus mode x.sp) u) rfl (fun m => costRoot m x) room
    exact ⟨Slots.snapshot h active node first,arms,clear⟩

theorem actionSnapshot
    (h : State (focus mode x.sp) b) (active : b.record = true)
    (room : Room x.sp (walk n (.expr (.mk (.match_ x xs) s))) 1)
    (run : (Check.stepAt (d+1) (.mk (.match_ x xs) s) state).run b = .ok ((),z))
    (first : (Check.exprAt d x none).run b = .ok (sv,u)) :
    State (save (focus mode x.sp) u) z ∧ Recorded (focus mode x.sp) x u := by
  obtain ⟨node,arms,_⟩ := beginMatch h active room first
  exact ⟨action run first node.atNode arms,node⟩

theorem valueSnapshot
    (h : State (focus mode x.sp) b) (active : b.record = true)
    (room : Room x.sp (walk n (.expr (.mk (.match_ x xs) s))) 1)
    (run : (Check.exprAt (d+3) (.mk (.match_ x xs) s) want).run b = .ok (v,z))
    (first : (Check.exprAt d x none).run b = .ok (sv,u)) :
    State (save (focus mode x.sp) u) z ∧ Recorded (focus mode x.sp) x u := by
  obtain ⟨node,arms,clear⟩ := beginMatch h active room first
  rw [Check.exprAt] at run
  obtain ⟨_,_,inner,last⟩ := bindRun run
  have body := inner
  rw [Check.exprInnerAt] at body
  obtain ⟨_,_,checked,_⟩ := bindRun body
  have post := wrapInner inner checked (value checked first node.atNode arms) clear
  exact ⟨(Slots.Safe.expectedV _ _ _ clear post last).1,node⟩

open BodyStmt (Suffixes)

theorem insideAction (first : (Check.exprAt d x none).run b = .ok (sv,u)) :
    TailSlot.Inside (d+1) state true b (.mk (.match_ x xs) s) x u := by
  refine ⟨fun _ => cost,?_⟩
  intro mode n z out k h active room trace
  cases trace with
  | action run => exact actionSnapshot h active room run first

theorem insideValue (first : (Check.exprAt d x none).run b = .ok (sv,u)) :
    TailSlot.Inside (d+3) state false b (.mk (.match_ x xs) s) x u := by
  refine ⟨fun _ => cost,?_⟩
  intro mode n z out k h active room trace
  cases trace with
  | value run => exact valueSnapshot h active room run first

theorem read {c : BodyLimits.ScanCx}
    (first : (Check.exprAt d x none).run b = .ok (sv,u))
    (keep : Saved c u x.sp) :
    BodyLimits.typed c x.sp = some sv.ty := by
  have active := (((Pass.step d).exprAt _ _).run (b := true) first).record.symm.trans keep.active
  obtain ⟨_,hit,_,same⟩ := BodyStmt.TypeWrite.agreement first active keep.stable
  rw [same rfl] at hit
  exact hit

end MatchSlot

namespace MatchSlot
variable {d : Nat} {b u z : St} {x : Expr} {xs : List Arm} {s : Span}
  {v sv : V} {want : Option Check.Ty} {state : Check.Ty}

private theorem later {α} {f : M V} {g : V → M α} {a}
    (run : (f >>= g).run b = .ok (a,z)) (first : f.run b = .ok (sv,u))
    (safe : Pass.Safe (g sv)) : Pass.During u z := by
  obtain ⟨_,_,checked,rest⟩ := bindRun run
  rw [first] at checked
  cases checked
  exact (safe.progress (b := true) rest).during

theorem actionAfter (run : (Check.stepAt (d+1) (.mk (.match_ x xs) s) state).run b = .ok ((),z))
    (first : (Check.exprAt d x none).run b = .ok (sv,u)) : Pass.During u z := by
  have _ih := Pass.step d
  rw [Check.stepAt.eq_def] at run
  dsimp only [Expr.k] at run
  exact later run first (by checker_effect)

theorem valueAfter (run : (Check.exprBodyAt (d+1) (.mk (.match_ x xs) s) want).run b = .ok (v,z))
    (first : (Check.exprAt d x none).run b = .ok (sv,u)) : Pass.During u z := by
  have _ih := Pass.step d
  rw [Check.exprBodyAt.eq_def] at run
  dsimp only [Expr.k] at run
  exact later run first (by checker_effect)
end MatchSlot

/-- Move the final table comparison back through the two recording
steps surrounding an expression body. -/
theorem expressionInterval {b z : St} {d : Nat} {e : Expr} {want v}
    (run : (Check.exprAt (d+2) e want).run b = .ok (v,z)) :
    ∃ raw a, (Check.exprBodyAt d e want).run b = .ok (raw,a) ∧ Pass.During a z := by
  rw [Check.exprAt] at run
  obtain ⟨_,_,inner,last⟩ := bindRun run
  rw [Check.exprInnerAt.eq_def] at inner
  dsimp -zeta only at inner
  obtain ⟨raw,a,body,rest⟩ := bindRun inner
  refine ⟨raw,a,body,Pass.During.trans ?_
    ((Pass.Safe.expectedV _ _ _).progress (b := true) last).during⟩
  exact (Pass.Safe.progress (b := true) (by checker_effect) rest).during

theorem expressionTables {b z : St} {d : Nat} {e : Expr} {want v}
    (run : (Check.exprAt (d+2) e want).run b = .ok (v,z)) :
    ∃ raw a, (Check.exprBodyAt d e want).run b = .ok (raw,a) ∧ Pass.Tables a z := by
  obtain ⟨raw,a,body,post⟩ := expressionInterval run
  exact ⟨raw,a,body,post.toTables⟩

theorem RecordedSuffix.noMatchGap {g m} {c : BodyLimits.ScanCx} {f : FnItem}
    {rs : BodyLimits.RequestRoots c.st} {act ss sp} {x : Expr} {xs : List Arm} {s : Span}
    {p i n} (evidence : RecordedSuffix g m c f act ss (.mk (.match_ x xs) s))
    (selected : BodyLimits.roots c.st = .ok rs)
    (body : f.body = .mk ss (.mk (.match_ x xs) s) sp) :
    ¬ Frontier p i (.job c n (if act then .action (.mk (.match_ x xs) s)
      else .value (.mk (.match_ x xs) s))) := by
  intro bad
  obtain ⟨a,r,z,out,trace,valid,ret,home,tables,reg,ready,keep⟩ := evidence.returned selected body
  cases trace with
  | action run =>
    obtain ⟨_,_,first,_,gap⟩ := ActionArms.scrutineeGap (d := checkDepth-2)
      reg ready run valid ret home tables.toTables bad
    exact gap (MatchSlot.read first (keep (MatchSlot.insideAction first)))
  | value run =>
    obtain ⟨_,_,expr,post⟩ := expressionTables (d := checkDepth-3) run
    obtain ⟨_,_,first,_,gap⟩ := ValueArms.scrutineeGap (d := checkDepth-4)
      reg ready expr valid (Index.Good.some ret) home (post.trans tables.toTables) bad
    exact gap (MatchSlot.read first (keep (MatchSlot.insideValue first)))

open BodyLimits.Failure (rootCx)

namespace MatchSlot

def SourceChild (c : BodyLimits.ScanCx) (act : Bool) (x : Expr) (xs : List Arm) (child : Child) :=
  (∃ n, child = .job c n (.value x)) ∨
  ∃ n e q site, Arm.mk q e site ∈ xs ∧
    child = if act then .job c n (.action e) else .expected c n e

theorem source {c : BodyLimits.ScanCx} {act : Bool} {x : Expr} {xs : List Arm} {s : Span}
    {i n j child} (edge : ChildEdge i (.job c n (if act then .action (.mk (.match_ x xs) s)
      else .value (.mk (.match_ x xs) s))) j child) :
    i = j+1 ∧ SourceChild c act x xs child := by
  cases act <;> simp only [Bool.false_eq_true,↓reduceIte] at edge
  · generalize eq : ExprKind.match_ x xs = kind at edge
    cases edge with
    | branch h =>
      subst kind
      refine ⟨rfl,?_⟩
      rcases h.armSource with eq | ⟨_,_,_,_,eq,mem⟩
      · exact .inl ⟨_,eq⟩
      exact .inr ⟨_,_,_,_,mem,eq⟩
    | compound form | operand form | path form => subst kind; cases form
    | entry =>
      rename_i lit _
      cases lit with
      | values shape => cases shape <;> contradiction
      | pairs => contradiction
    | member | record => contradiction
  · cases edge with
    | control h =>
      refine ⟨rfl,?_⟩
      rcases h.armSource with eq | ⟨_,_,_,_,eq,mem⟩
      · exact .inl ⟨_,eq⟩
      exact .inr ⟨_,_,_,_,mem,eq⟩
    | call edge =>
      cases edge with
      | value form | inline form => cases form
    | returned plain => contradiction

end MatchSlot

theorem RootAt.matchDescent {st : St} {g m} {rs : BodyLimits.RequestRoots st}
    {j act r ss sp p i leaf n} {x : Expr} {xs : List Arm} {s : Span}
    (member : RootAt rs j act r) (hc : Check.checkModel g m true = .ok st)
    (selected : BodyLimits.roots st = .ok rs)
    (init : st.callables.get? rs.initial.key = some (.action [] rs.state))
    (next : st.callables.get? rs.next.key = some (.action [rs.state] rs.state))
    (body : r.fn.body = .mk ss (.mk (.match_ x xs) s) sp)
    (path : ChildPath 1000 (.job (rootCx st r) n (if act then .action (.mk (.match_ x xs) s)
      else .value (.mk (.match_ x xs) s))) i leaf) (gap : Frontier p i leaf) :
    ∃ child, MatchSlot.SourceChild (rootCx st r) act x xs child ∧ ChildPath 999 child i leaf := by
  cases path with
  | here => exact False.elim ((member.recordedSuffix init next hc selected body).noMatchGap
      selected body gap)
  | down edge rest =>
    obtain ⟨depth,src⟩ := MatchSlot.source edge
    cases depth
    exact ⟨_,src,rest⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
