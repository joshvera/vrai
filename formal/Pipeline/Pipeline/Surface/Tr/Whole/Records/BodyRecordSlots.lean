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

theorem Visits.safe {k : Focus} (order : Visits b xs z) (ok : Good k xs) : State k b → State k z := by
  induction order with
  | nil => exact id
  | short step _ ih => exact ih (fun _ mem => ok _ (.tail _ mem)) ∘ step.frame.safe
  | value run _ dest _ ih =>
    exact ih (fun _ mem => ok _ (.tail _ mem)) ∘ (interval run dest).safe ((ok _ (.head _)).2 _ rfl)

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

private theorem growsRow {sp m} (r : Row) : Grows sp (rowSites m r) := by
  obtain ⟨_,_|_⟩ := r
  · exact Grows.seq growsAdd growsAdd
  exact growsVisit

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

private theorem region {full : Bool} {ls rs : List Row} {u : St}
    (reg : Region c b z (.mk (.struct p ts rows base) s) full)
    (eq : inputs rows base = ls ++ (name,some e) :: rs)
    (valid : Index.State (Index.extent a) a)
    (pre : Pass.Progress true b a) (post : Pass.Progress true u z)
    (before : ∀ {k : Focus} {m}, child k (head p ts m) → Good k ls → State k b → State k a)
    (after : ∀ {k : Focus}, Good k rs → State k u → State k z) :
    Region c a u e true := by
  refine ⟨reg.registry,reg.ready,valid,pre.cur.trans reg.home,post.during.trans reg.tables,?_⟩
  intro y t site _
  have grow (m) : Grows y.sp (head p ts m) := Grows.seq growsAdd (growsList fun _ => growsVisit)
  have perm : (inputs rows base).Perm ((name,some e) :: (ls ++ rs)) := eq.symm ▸ List.perm_middle
  have cut := fun m => focusItem (f := rowSites m) perm growsRow (site.cost m)
  apply reg.keep
  · refine ⟨site.later.trans post.during,?_,?_⟩
    · intro m
      cases m with
      | zero => intro _ _ bad; contradiction
      | succ m => rw [walks]; exact Cost.seq growsAdd (Cost.seq (grow m) (cut m).1)
    intro mode m k h active room
    cases m with
    | zero => obtain ⟨_,_,bad,_⟩ := room; contradiction
    | succ m =>
      rw [walks] at room
      have rest := (room.split growsAdd (Cost.seq (grow m) (cut m).1)).2
      obtain ⟨front,items⟩ := rest.split (grow m) (cut m).1
      obtain ⟨here,away⟩ := (cut m).2 items
      have clean : Good k (ls ++ rs) := by
        rintro ⟨id,v⟩ mem
        refine ⟨by cases v <;> trivial,?_⟩
        rintro x rfl
        exact child.expr (d := m) fun _ => away _ mem
      have prior := before (k := k) (m := m) (fun _ => front.none (grow m))
        (fun x i => clean x (List.mem_append_left _ i)) h
      obtain ⟨held,snap⟩ := site.protect prior (pre.record.trans active) here
      exact ⟨after (fun x i => clean x (List.mem_append_right _ i)) held,snap⟩
  · intro _ m room same
    cases m with
    | zero => obtain ⟨_,_,bad,_⟩ := room; contradiction
    | succ m =>
      rw [walks] at room
      obtain ⟨before,_,hit,apart⟩ :=
        (room.split growsAdd (Cost.seq (grow m) (cut m).1)).1.none growsAdd
      cases hit
      change s = y.sp at same
      rw [same] at apart
      change (pin y.sp :: before).count (pin y.sp) = _ at apart
      simp at apart

theorem recorded (ok : ValueRecording c (.mk (.struct p ts rows base) s))
    (hit : (name,some e) ∈ inputs rows base) : ValueRecording c e := by
  obtain ⟨d,_,_,_,_,body,expect,reg⟩ := Region.body ok
  rw [Check.exprBodyAt.eq_def] at body
  dsimp only [_root_.Surface.Expr.k] at body
  cases d with
  | zero => rw [Check.structExprAt] at body; contradiction
  | succ d =>
    obtain ⟨_,_,start,keep,order,finish⟩ := trace body reg.valid expect
    obtain ⟨ls,rs,eq⟩ := List.mem_iff_append.mp hit
    rw [eq] at order
    obtain ⟨_,_,_,_,_,pre,run,valid,dest,post⟩ := order.select
    refine Region.checked ?_ run dest
    refine region reg eq valid (start.trans pre.progress) (post.progress.trans finish.progress) ?_ ?_
    · intro k m clean left h
      have types := (clean.split growsAdd (growsList fun _ => growsVisit)).2
      exact pre.safe left (keep (fun t i => (types.each (fun _ => growsVisit) t i).ty) h)
    · intro k right h
      exact finish.safe (post.safe right h)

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

theorem descend {i j n child leaf problem}
    (ok : ValueRecording c (.mk (.struct p ts rows base) s))
    (edge : Edge c n s p rows base child)
    (path : ChildPath i child j leaf) (gap : Frontier problem j leaf) :
    ∃ x f, ValueRecording c x ∧ ChildPath i (.job c f (.value x)) j leaf := by
  cases edge with
  | field _ _ mem item =>
    cases item with
    | explicit _ =>
      cases path with
      | here => cases gap
      | down step rest =>
        cases step
        obtain ⟨_,tail⟩ := Operand.expected rest gap
        exact ⟨_,_,recorded ok (List.mem_append_left _ mem),tail⟩
  | spread =>
    obtain ⟨_,tail⟩ := Operand.expected path gap
    exact ⟨_,_,recorded (name := default) ok (by simp [inputs]),tail⟩

end RecordVisit
end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
