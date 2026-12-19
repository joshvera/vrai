import Pipeline.Surface.Tr.Whole.Records.BodyRecordOrder

/-! F0019, #440. An explicit literal field or spread has a committed
value visit. Adjacent shorthand paths and generic type arguments
preserve its slot, even when the checker resolves a variant. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open _root_.Surface.Check (St)
open BodyHistory BodyHistory.Slots Operand
open BodyLimits (ScanCx)
open BodyLimits.Occurrence (Collect add)
local notation "walk" => BodyLimits.Occurrence.visit

namespace RecordVisit
variable {b z a : St} {xs ys rows : List Row} {e : Expr} {name : Ident}
  {p : _root_.Surface.Path} {ts : List TypeExpr} {base : Option Expr} {s : Span} {c : ScanCx}

theorem Visits.progress (order : Visits b xs z) : Pass.Progress true b z := by
  induction order with
  | nil => exact .refl _
  | short step _ ih => exact step.frame.progress.trans ih
  | value run _ dest _ ih => exact (interval run dest).progress.trans ih

theorem Visits.safeAt {names} {k : FocusAt names} (order : Visits b xs z) (ok : Good k xs) :
    State k b → State k z := by
  induction order with
  | nil => exact id
  | short step _ ih =>
    obtain ⟨d,_,_,run⟩ := step.1
    exact fun h => ih (fun _ mem => ok _ (.tail _ mem))
      ((Slots.step d).pathExprAt _ _ (ok _ (.head _)).1 h run).1
  | value run _ _ _ ih =>
    exact fun h => ih (fun _ mem => ok _ (.tail _ mem))
      ((Slots.step _).exprAt _ _ ((ok _ (.head _)).2 _ rfl) h run).1

theorem Visits.safe {k : Focus} (order : Visits b xs z) (ok : Good k xs) : State k b → State k z :=
  order.safeAt ok

theorem Visits.select (order : Visits b (xs ++ (name,some e) :: ys) z) :
    ∃ a u d w v, Visits b xs a ∧ (Check.exprAt d e w).run a = .ok (v,u) ∧
      Index.State (Index.extent a) a ∧ Index.Good (Index.extent a) w ∧ Visits u ys z := by
  induction xs generalizing b with
  | nil =>
    cases order with
    | value run valid dest rest => exact ⟨_,_,_,_,_,.nil,run,valid,dest,rest⟩
  | cons x xs ih =>
    cases order with
    | short step rest =>
      obtain ⟨_,_,_,_,_,before,hit,good,last⟩ := ih rest
      exact ⟨_,_,_,_,_,.short step before,hit,good,last⟩
    | value run valid dest rest =>
      obtain ⟨_,_,_,_,_,before,hit,good,last⟩ := ih rest
      exact ⟨_,_,_,_,_,.value run valid dest before,hit,good,last⟩

private def rowSites (m : Nat) : Row → Collect
  | (_,some e) => walk m (.expr e)
  | (id,none) => do add .resolution id.span; add .expression id.span

private theorem growsRow {sp m role} (r : Row) : ByRole.Grows sp (rowSites m r) role := by
  obtain ⟨_,_|_⟩ := r
  · exact ByRole.Grows.seq ByRole.growsAdd ByRole.growsAdd
  exact ByRole.growsVisit

private def head (p : _root_.Surface.Path) (ts : List TypeExpr) (m : Nat) : Collect := do
  add .resolution p.span
  ts.forM fun t => walk m (.ty t)

private theorem walks (m : Nat) :
    walk (m+1) (.expr (.mk (.struct p ts rows base) s)) = (do
      add .expression s
      head p ts m
      (inputs rows base).forM (rowSites m)) := by
  rw [BodyLimits.Occurrence.visit]
  dsimp only
  rw [Slots.loop (g := rowSites m) (by rintro ⟨i,_|e⟩ <;> simp only [rowSites,bind_assoc])]
  unfold inputs head
  have append : (rows ++ base.toList.map (fun e => (default,some e))).forM (rowSites m) =
      (rows.forM (rowSites m) >>= fun _ =>
        (base.toList.map (fun e => (default,some e))).forM (rowSites m)) := List.forM_append
  rw [append,bind_assoc]
  cases base <;> simp [rowSites]

/-- Isolate a field or spread using the source position, including
all shorthand and generic argument sites on either side. -/
private theorem protect {ls rs : List Row} {u : St} {names}
    (eq : inputs rows base = ls ++ (name,some e) :: rs)
    (before : ∀ {k : FocusAt names}, Good k ts → Good k ls → State k b → State k a)
    (after : ∀ {k : FocusAt names}, k.named p.span → Good k rs → State k u → State k z) :
    Conditions.PartFrame names b z (.mk (.struct p ts rows base) s) a u (.expr e) := by
  intro pos cost
  have grow (m) : ByRole.Grows pos (head p ts m) (role names) :=
    ByRole.Grows.seq ByRole.growsAdd (ByRole.growsList fun _ => ByRole.growsVisit)
  have perm : (inputs rows base).Perm ((name,some e) :: (ls ++ rs)) := eq.symm ▸ List.perm_middle
  have cut := fun m => focusByRole (role := role names) (f := rowSites m) perm growsRow (cost m)
  constructor
  · intro m
    cases m with
    | zero => intro _ _ bad; contradiction
    | succ m =>
      rw [walks]
      exact ByRole.Cost.seq ByRole.growsAdd (ByRole.Cost.seq (grow m) (cut m).1)
  intro m room
  cases m with
  | zero => obtain ⟨_,_,bad,_⟩ := room; contradiction
  | succ m =>
    rw [walks] at room
    obtain ⟨parent,rest⟩ := room.split ByRole.growsAdd (ByRole.Cost.seq (grow m) (cut m).1)
    obtain ⟨front,items⟩ := rest.split (grow m) (cut m).1
    obtain ⟨here,away⟩ := (cut m).2 items
    refine ⟨?_,⟨m,here⟩,?_⟩
    · rintro rfl same
      obtain ⟨prior,_,hit,apart⟩ := parent.none ByRole.growsAdd
      cases hit
      change s = pos at same
      rw [same] at apart
      change (pin pos :: prior).count (pin pos) = prior.count (pin pos) at apart
      simp at apart
    intro k same
    have clear : child k (head p ts m) := by
      intro _; rw [same]; exact front.none (grow m)
    obtain ⟨path,types⟩ := clear.split ByRole.growsAdd (ByRole.growsList fun _ => ByRole.growsVisit)
    have clean : Good k (ls ++ rs) := by
      rintro ⟨id,val⟩ mem
      have one : child k (rowSites m (id,val)) := by
        intro _; rw [same]; exact away _ mem
      cases val with
      | none => exact ⟨(one.split ByRole.growsAdd ByRole.growsAdd).1.name,by intro _ bad; contradiction⟩
      | some x => exact ⟨trivial,by intro y hit; cases Option.some.inj hit; exact one.expr⟩
    exact ⟨before (fun t i => (types.each (fun _ => ByRole.growsVisit) t i).ty)
      (fun x i => clean x (List.mem_append_left _ i)),
      after path.name (fun x i => clean x (List.mem_append_right _ i))⟩

/-- Transport the precise visit selected by the checker state, including
the synthetic last input for a spread, into the source occurrence walk. -/
theorem inputWindow {ls rs first last u}
    (eq : inputs rows base = ls ++ (name,some e) :: rs)
    (start : Pass.Progress true b first)
    (keep : ∀ {names} {k : FocusAt names}, Good k ts → State k b → State k first)
    (pre : Visits first ls a) (valid : Index.State (Index.extent a) a)
    (post : Visits u rs last) (finish : Finish p.span last z) :
    Conditions.Window b z (.expr (.mk (.struct p ts rows base) s)) a u (.expr e) ∧
      Conditions.PartFrame true b z (.mk (.struct p ts rows base) s) a u (.expr e) := by
  have frame : ∀ names, Conditions.PartFrame names b z (.mk (.struct p ts rows base) s)
      a u (.expr e) :=
    fun _ => protect eq (fun types left h => pre.safeAt left (keep types h))
      (fun path right h => finish.safeAt path (post.safeAt right h))
  refine ⟨⟨start.trans pre.progress,(post.progress.trans finish.progress).during,
    ?_,valid,?_⟩,frame true⟩
  · intro k off state
    refine pre.safe ?_ (keep (fun _ _ => .source (fun on => (off on).elim)) state)
    rintro ⟨_,val⟩ _
    exact ⟨by cases val <;> trivial,fun _ _ => Or.inr (fun on => (off on).elim)⟩
  intro y cost
  obtain ⟨whole,cut⟩ := frame false (pos := y.sp) cost
  refine ⟨whole,?_,fun n room => (cut n room).2⟩
  intro parent eq
  cases eq
  exact fun n room => (cut n room).1 rfl
theorem enteredFramed {d w v}
    (body : (Check.exprBodyAt (d+1) (.mk (.struct p ts rows base) s) w).run b = .ok (v,z))
    (initial : Index.State (Index.extent b) b) (expect : Index.Good (Index.extent b) w)
    (hit : (name,some e) ∈ inputs rows base) :
    ∃ a u d w v, Conditions.Window b z (.expr (.mk (.struct p ts rows base) s)) a u (.expr e) ∧
      (Check.exprAt d e w).run a = .ok (v,u) ∧ Index.Good (Index.extent a) w ∧
      Conditions.PartFrame true b z (.mk (.struct p ts rows base) s) a u (.expr e) := by
  rw [Check.exprBodyAt.eq_def] at body
  dsimp only [_root_.Surface.Expr.k] at body
  cases d with
  | zero => rw [Check.structExprAt] at body; contradiction
  | succ d =>
    obtain ⟨_,_,start,keep,order,finish⟩ := traceAt body initial expect
    obtain ⟨ls,rs,eq⟩ := List.mem_iff_append.mp hit
    rw [eq] at order
    obtain ⟨a,u,_,_,_,pre,run,valid,dest,post⟩ := order.select
    obtain ⟨window,frame⟩ := inputWindow (s := s) (p := p) eq start keep pre valid post finish
    exact ⟨_,_,_,_,_,window,run,dest,frame⟩

theorem entered {d w v}
    (body : (Check.exprBodyAt (d+1) (.mk (.struct p ts rows base) s) w).run b = .ok (v,z))
    (initial : Index.State (Index.extent b) b) (expect : Index.Good (Index.extent b) w)
    (hit : (name,some e) ∈ inputs rows base) :
    Conditions.Entered b z (.expr (.mk (.struct p ts rows base) s)) e := by
  obtain ⟨_,_,_,_,_,window,run,good,_⟩ := enteredFramed body initial expect hit
  exact ⟨_,_,_,_,_,window,run,good⟩

theorem recorded (ok : ValueRecording c (.mk (.struct p ts rows base) s))
    (hit : (name,some e) ∈ inputs rows base) : ValueRecording c e := by
  obtain ⟨_,_,_,_,_,body,expect,reg⟩ := Region.body ok
  exact (entered body reg.valid expect hit).fromBody reg

theorem edgeOf {i k n child}
    (edge : ChildEdge i (.job c n (.value (.mk (.struct p ts rows base) s))) k child) :
    i = k+1 ∧ Edge c (valueBudget c n s) s p rows base child := by
  generalize eq : ExprKind.struct p ts rows base = kind at edge
  cases edge with
  | record step => cases eq; exact ⟨rfl,step⟩
  | compound other | branch other | operand other | path other => cases other <;> contradiction
  | entry =>
    rename_i lit _
    cases lit with
    | values shape => cases shape <;> contradiction
    | pairs => contradiction
  | member => contradiction

/-- Only explicit fields and the optional final spread have a
recursive value edge. Shorthand issues stop at the literal. -/
theorem Edge.input {i j n child leaf problem}
    (edge : Edge c n s p rows base child)
    (path : ChildPath i child j leaf) (gap : Frontier problem j leaf) :
    ∃ name x f, (name,some x) ∈ inputs rows base ∧ ChildPath i (.job c f (.value x)) j leaf := by
  cases edge with
  | field _ _ mem item =>
    cases item with
    | explicit _ =>
      cases path with
      | here => cases gap
      | down step rest =>
        cases step
        obtain ⟨_,tail⟩ := Operand.expected rest gap
        exact ⟨_,_,_,List.mem_append_left _ mem,tail⟩
  | spread =>
    obtain ⟨_,tail⟩ := Operand.expected path gap
    exact ⟨default,_,_,by simp [inputs],tail⟩

theorem descend {i j n child leaf problem}
    (ok : ValueRecording c (.mk (.struct p ts rows base) s))
    (edge : Edge c n s p rows base child)
    (path : ChildPath i child j leaf) (gap : Frontier problem j leaf) :
    ∃ x f, ValueRecording c x ∧ ChildPath i (.job c f (.value x)) j leaf := by
  obtain ⟨_,_,_,hit,tail⟩ := edge.input path gap
  exact ⟨_,_,recorded ok hit,tail⟩

end RecordVisit
end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
