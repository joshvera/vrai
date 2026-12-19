import Pipeline.Surface.Tr.Whole.Records.BodyBinderVisits

/-! F0019, #440. Separate the order in the occurrence walk from the
checker visits. A selected domain, filter, result or quantifier block
keeps its own recording through all the other visits. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open _root_.Surface.Check (St V)
open BodyHistory BodyHistory.Slots Operand
open BodyLimits (ScanCx)
open BodyLimits.Occurrence (Node add)
open Conditions (Part)
local notation "walk" => BodyLimits.Occurrence.visit

namespace BinderVisit
variable {b a u z : St} {n : Node} {p : Part} {xs ls rs : List Node}
  {c : ScanCx} {k : Focus} {m : Nat} {y : Expr}

inductive Uses : Node → Part → Prop where
  | expr : Uses (.expr e) (.expr e)
  | block : Uses (.block t) (.block t)
  | domain : Uses (.binder (.mk q (.in_ e) s)) (.expr e)

theorem Step.progress (step : Step b n a) : Pass.Progress true b a := by
  cases step with
  | @part _ d _ x _ run _ _ =>
    cases x with
    | expr => exact ((Pass.step d).exprAt _ _).progress run
    | block => exact ((Pass.step d).blockAt _ _).progress run
  | value run _ dest => exact (interval run dest).progress
  | @type _ d _ _ _ _ _ run _ _ => exact ((Pass.step d).domainWantAt _ _).progress run

theorem Step.safeAt {names} {k : FocusAt names} (step : Step b n a)
    (off : child k (walk m n)) (h : State k b) : State k a := by
  cases step with
  | @part _ d _ x _ run _ _ =>
    cases x with
    | expr => exact ((Slots.step d).exprAt _ _ (child.expr (d := m) off) h run).1
    | block => exact ((Slots.step d).blockAt _ _ (child.block (d := m) off) h run).1
  | @value _ d _ _ _ _ _ run _ _ => exact ((Slots.step d).exprAt _ _ off.binder.2 h run).1
  | @type _ d _ _ _ _ _ run _ _ => exact ((Slots.step d).domainWantAt _ _ off.binder.2 h run).1

theorem Step.safe (step : Step b n a)
    (off : child k (walk m n)) (h : State k b) : State k a :=
  step.safeAt off h

theorem Visits.progress (visits : Visits b xs z) : Pass.Progress true b z := by
  induction visits with
  | nil => exact .refl _
  | skip pass _ ih => exact pass.frame.progress.trans ih
  | cons step _ ih => exact step.progress.trans ih

theorem Visits.safeAt {names} {k : FocusAt names} (visits : Visits b xs z)
    (off : ∀ n ∈ xs, child k (walk m n)) : State k b → State k z := by
  induction visits with
  | nil => exact id
  | skip frame _ ih =>
    apply Function.comp (ih off)
    cases names
    · exact frame.frame.safe
    · exact frame.names
  | cons step _ ih =>
    exact ih (fun n h => off n (.tail _ h)) ∘ step.safeAt (off _ List.mem_cons_self)

theorem Visits.safe (visits : Visits b xs z)
    (off : ∀ n ∈ xs, child k (walk m n)) : State k b → State k z :=
  visits.safeAt off

theorem Visits.select (visits : Visits b (ls ++ n :: rs) z) :
    ∃ a u, Visits b ls a ∧ Step a n u ∧ Visits u rs z := by
  generalize eq : ls ++ n :: rs = ns at visits
  induction visits generalizing ls with
  | nil => simp at eq
  | skip frame _ ih =>
    obtain ⟨_,_,first,hit,last⟩ := ih eq
    exact ⟨_,_,.skip frame first,hit,last⟩
  | cons step rest ih =>
    cases ls with
    | nil => cases eq; exact ⟨_,_,.nil,step,rest⟩
    | cons x xs =>
      cases eq
      obtain ⟨_,_,first,hit,last⟩ := ih rfl
      exact ⟨_,_,.cons step first,hit,last⟩

theorem Step.extract (step : Step b n z) (use : Uses n p) :
    ∃ d w v, (Part.run d w p).run b = .ok (v,z) ∧ Index.State (Index.extent b) b ∧
      Index.Good (Index.extent b) w := by
  cases step with
  | @part _ _ _ x _ run valid dest =>
    cases x <;> cases use <;> exact ⟨_,_,_,run,valid,dest⟩
  | value run valid dest => cases use; exact ⟨_,_,_,run,valid,dest⟩
  | type => cases use

theorem Uses.costAt {role : BodyLimits.Occurrence.Role} {pos : Span} (use : Uses n p)
    (cost : ∀ i, ByRole.Cost pos (walk i p.node) 1 role) :
    ByRole.Cost pos (walk m n) 1 role := by
  cases use with
  | expr | block => exact cost _
  | domain =>
    cases m with
    | zero => intro _ _ bad; contradiction
    | succ m => rw [BodyLimits.Occurrence.visit]; exact ByRole.Cost.seq ByRole.growsVisit (cost m)

theorem Uses.roomAt {role : BodyLimits.Occurrence.Role} {pos : Span} (use : Uses n p)
    (cost : ∀ i, ByRole.Cost pos (walk i p.node) 1 role)
    (room : ByRole.Room pos (walk m n) 1 role) : ∃ d, ByRole.Room pos (walk d p.node) 1 role := by
  cases use with
  | expr | block => exact ⟨m,room⟩
  | domain =>
    cases m with
    | zero => obtain ⟨_,_,bad,_⟩ := room; contradiction
    | succ m =>
      rw [BodyLimits.Occurrence.visit] at room
      exact ⟨m,(room.split ByRole.growsVisit (cost m)).2⟩

theorem Uses.cost (use : Uses n p) (cost : ∀ i, Cost y.sp (walk i p.node) 1) :
    Cost y.sp (walk m n) 1 :=
  use.costAt (role := .expression) (pos := y.sp) cost

theorem Uses.room (use : Uses n p) (cost : ∀ i, Cost y.sp (walk i p.node) 1)
    (room : Room y.sp (walk m n) 1) : ∃ d, Room y.sp (walk d p.node) 1 :=
  use.roomAt (role := .expression) (pos := y.sp) cost room

structure Schedule (b z : St) (root : Expr) (xs : List Node) : Prop where
  checked : Visits b xs z
  order : ∃ source extra : List Node, source.Perm (xs ++ extra) ∧ ∀ m,
    walk (m+1) (.expr root) = (do add .expression root.sp; source.forM (walk m))

variable {root : Expr}

/-- The order proof and the surrounding visits refer to the very
same interval as the type window, including reordered projections. -/
def Surrounds (b z : St) (root : Expr) (a u : St) (p : Part) : Prop :=
  ∃ ls n rs source extra, Visits b ls a ∧ Uses n p ∧ Visits u rs z ∧
    List.Perm source ((ls ++ n :: rs) ++ extra) ∧ ∀ m,
      walk (m+1) (.expr root) = (do add .expression root.sp; source.forM (walk m))

/-- Retain the actual interval so a second visit can be paired
with it before committing to a final recording. -/
def Selected (b z : St) (root : Expr) (p : Part) : Prop :=
  ∃ a u d w v, Conditions.Window b z (.expr root) a u p ∧ (Part.run d w p).run a = .ok (v,u) ∧
    Index.Good (Index.extent a) w ∧ Surrounds b z root a u p

/-- The siblings of a selected node may include action visits. Only
their progress and preservation away from the selected slot matter. -/
structure Segment (b : St) (xs : List Node) (z : St) : Prop where
  progress : Pass.Progress true b z
  safe : ∀ {k : Focus} {m}, (∀ n ∈ xs, child k (walk m n)) → State k b → State k z

theorem Visits.segment (v : Visits b xs z) : Segment b xs z :=
  ⟨v.progress,fun away => v.safe away⟩

theorem Segment.window {source extra : List Node} (pre : Segment b ls a) (post : Segment u rs z)
    (valid : Index.State (Index.extent a) a) (use : Uses n p)
    (perm : source.Perm ((ls ++ n :: rs) ++ extra)) (order : ∀ m,
      walk (m+1) (.expr root) = (do add .expression root.sp; source.forM (walk m))) :
    Conditions.Window b z (.expr root) a u p := by
  refine ⟨pre.progress,post.progress.during,?_,valid,?_⟩
  · intro k off
    exact pre.safe (m := 0) (fun _ _ on => (off on).elim)
  intro y cost
  have reorder : source.Perm (n :: ((ls ++ rs) ++ extra)) :=
    perm.trans (List.perm_middle.append_right extra)
  have cut := fun m => focusItem (f := walk m) reorder (fun _ => growsVisit) (use.cost (y := y) cost)
  refine ⟨?_,?_,?_⟩
  · intro m
    cases m with
    | zero => intro _ _ bad; contradiction
    | succ m =>
      simp only [Part.node,order]
      exact Cost.seq growsAdd (cut m).1
  · intro e eq
    cases eq
    intro m room same
    cases m with
    | zero => obtain ⟨_,_,bad,_⟩ := room; contradiction
    | succ m =>
      rw [order] at room
      obtain ⟨before,_,hit,apart⟩ := (room.split growsAdd (cut m).1).1.none growsAdd
      cases hit
      rw [same] at apart
      change (pin y.sp :: before).count (pin y.sp) = _ at apart
      simp at apart
  intro m room
  cases m with
  | zero => obtain ⟨_,_,bad,_⟩ := room; contradiction
  | succ m =>
    simp only [Part.node,order] at room
    obtain ⟨here,away⟩ := (cut m).2 (room.split growsAdd (cut m).1).2
    refine ⟨use.room (y := y) cost here,?_⟩
    intro k same
    have other : ∀ x ∈ ls ++ rs, child k (walk m x) := by
      intro x i _
      rw [same]
      exact away x (List.mem_append_left _ i)
    exact ⟨pre.safe (m := m) (fun x i => other x (List.mem_append_left _ i)),
      post.safe (m := m) (fun x i => other x (List.mem_append_right _ i))⟩

theorem Schedule.select (schedule : Schedule b z root xs) (hit : n ∈ xs) (use : Uses n p) :
    Selected b z root p := by
  obtain ⟨visits,source,extra,perm,order⟩ := schedule
  obtain ⟨ls,rs,rfl⟩ := List.mem_iff_append.mp hit
  obtain ⟨a,u,pre,step,post⟩ := visits.select
  obtain ⟨d,w,v,run,valid,dest⟩ := step.extract use
  exact ⟨a,u,d,w,v,pre.segment.window post.segment valid use perm order,run,dest,
    _,_,_,_,_,pre,use,post,perm,order⟩

/-- The same source part is visited in every successful run, even
when the destination type or remaining checker depth changes. -/
def CheckedPart (root : Expr) (p : Part) : Prop :=
  ∀ {d b v w z}, Index.State (Index.extent b) b → Index.Good (Index.extent b) w →
    (Check.exprBodyAt (d+1) root w).run b = .ok (v,z) → Selected b z root p

theorem CheckedPart.recorded (hit : CheckedPart root p) (ok : ValueRecording c root) :
    match p with
    | .expr e => ValueRecording c e
    | .block t => Conditions.BlockRecording c t := by
  obtain ⟨_,_,_,_,_,body,dest,reg⟩ := Region.body ok
  obtain ⟨_,_,_,_,_,part,run,good,_⟩ := hit reg.valid dest body
  cases p with
  | expr => exact (part.operand reg).checked run good
  | block =>
    refine ⟨_,_,_,_,_,⟨reg.registry,reg.ready,part.valid,part.pre.cur.trans reg.home,
      part.post.trans reg.tables,?_⟩,run,good⟩
    intro y t site
    obtain ⟨inside,proper⟩ := part.inside site
    exact reg.keep ⟨inside.later,inside.cost,inside.protect⟩ (fun _ => proper _ rfl)

def Domains (root : Expr) (bs : List Binder) :=
  ∀ {p e s}, Binder.mk p (.in_ e) s ∈ bs → CheckedPart root (.expr e)

theorem Schedule.domains {bs q e s} (schedule : Schedule b z root (inputs bs ++ xs))
    (hit : Binder.mk q (.in_ e) s ∈ bs) : Selected b z root (.expr e) :=
  schedule.select (List.mem_append_left _ (List.mem_map_of_mem hit)) .domain

variable {bs : List Binder} {s : Span} {e : Expr} {g : Option Expr}
    {seq : Bool} {q : Quant} {body : _root_.Surface.Block}

theorem collectionSchedule {d w v} (valid : Index.State (Index.extent b) b)
    (dest : Index.Good (Index.extent b) w)
    (run : (Check.exprBodyAt (d+1) (.mk (collect seq e bs g) s) w).run b = .ok (v,z)) :
    Schedule b z (.mk (collect seq e bs g) s) (inputs bs ++ result g e) := by
  refine ⟨comprehension valid dest run,
    .expr e :: (inputs bs ++ g.toList.map Node.expr),[],?_,?_⟩
  · simp only [result,List.append_nil,← List.append_assoc]
    exact List.perm_append_comm (l₁ := [Node.expr e])
  intro m
  cases seq <;> cases g <;> simp only [collect,Bool.false_eq_true,↓reduceIte] <;> rw [BodyLimits.Occurrence.visit] <;>
    simp [Expr.sp,inputs,List.forM_append,List.forM_map]

theorem collection :
    let root := Expr.mk (collect seq e bs g) s
    Domains root bs ∧ CheckedPart root (.expr e) ∧ ∀ f, g = some f → CheckedPart root (.expr f) := by
  refine ⟨?_,?_,?_⟩
  · intro p x loc hit d b v w z valid dest run
    exact (collectionSchedule valid dest run).domains hit
  · intro d b v w z valid dest run
    exact (collectionSchedule valid dest run).select (List.mem_append_right _ (by simp [result])) .expr
  rintro f rfl d b v w z valid dest run
  exact (collectionSchedule valid dest run).select (List.mem_append_right _ (by simp [result])) .expr

theorem quantifiedSchedule {d w v} (valid : Index.State (Index.extent b) b)
    (run : (Check.exprBodyAt (d+1) (.mk (.quant q bs body) s) w).run b = .ok (v,z)) :
    Schedule b z (.mk (.quant q bs body) s) (inputs bs ++ [.block body]) := by
  refine ⟨quantifier valid run,inputs bs ++ [.block body],[],by simp,?_⟩
  intro m
  rw [BodyLimits.Occurrence.visit]
  simp [Expr.sp,inputs,List.forM_append,List.forM_map]

theorem quantified :
    let root := Expr.mk (.quant q bs body) s
    Domains root bs ∧ CheckedPart root (.block body) := by
  constructor
  · intro p x loc hit d b v w z valid _ run
    exact (quantifiedSchedule valid run).domains hit
  intro d b v w z valid _ run
  exact (quantifiedSchedule valid run).select (List.mem_append_right _ List.mem_cons_self) .block

end BinderVisit
end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
