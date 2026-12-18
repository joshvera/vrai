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
open Conditions (Part Inside)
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
  | @type _ d _ _ _ _ _ run => exact ((Pass.step d).domainWantAt _ _).progress run

theorem Step.safe (step : Step b n a) (off : child k (walk m n)) (h : State k b) : State k a := by
  cases step with
  | @part _ d _ x _ run _ _ =>
    cases x with
    | expr => exact ((Slots.step d).exprAt _ _ (child.expr (d := m) off) h run).1
    | block => exact ((Slots.step d).blockAt _ _ (child.block (d := m) off) h run).1
  | value run _ dest => exact (interval run dest).safe off.binder h
  | @type _ d _ _ _ _ _ run => exact ((Slots.step d).domainWantAt _ _ off.binder h run).1

theorem Visits.progress (visits : Visits b xs z) : Pass.Progress true b z := by
  induction visits with
  | nil => exact .refl _
  | skip frame _ ih => exact frame.progress.trans ih
  | cons step _ ih => exact step.progress.trans ih

theorem Visits.safe (visits : Visits b xs z) (off : ∀ n ∈ xs, child k (walk m n)) :
    State k b → State k z := by
  induction visits with
  | nil => exact id
  | skip frame _ ih => exact ih off ∘ frame.safe
  | cons step _ ih =>
    exact ih (fun n h => off n (.tail _ h)) ∘ step.safe (off _ List.mem_cons_self)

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

theorem Uses.cost (use : Uses n p) (site : Inside b z p y u) :
    Cost y.sp (walk m n) 1 := by
  cases use with
  | expr | block => exact site.cost _
  | domain =>
    cases m with
    | zero => intro _ _ bad; contradiction
    | succ m => rw [BodyLimits.Occurrence.visit]; exact Cost.seq growsVisit (site.cost m)

theorem Uses.room (use : Uses n p) (site : Inside b z p y u)
    (room : Room y.sp (walk m n) 1) : ∃ d, Room y.sp (walk d p.node) 1 := by
  cases use with
  | expr | block => exact ⟨m,room⟩
  | domain =>
    cases m with
    | zero => obtain ⟨_,_,bad,_⟩ := room; contradiction
    | succ m =>
      rw [BodyLimits.Occurrence.visit] at room
      exact ⟨m,(room.split growsVisit (site.cost m)).2⟩

structure Schedule (c : ScanCx) (root : Expr) (xs : List Node) : Prop where
  checked : ∃ b z, Region c b z root false ∧ Visits b xs z
  order : ∃ source extra : List Node, source.Perm (xs ++ extra) ∧ ∀ m,
    walk (m+1) (.expr root) = (do add .expression root.sp; source.forM (walk m))

variable {root : Expr}

theorem Schedule.select (schedule : Schedule c root xs) (hit : n ∈ xs) (use : Uses n p) :
    ∃ a u d w v, Conditions.Region c a u p ∧ (Part.run d w p).run a = .ok (v,u) ∧
      Index.Good (Index.extent a) w := by
  obtain ⟨⟨b,z,reg,visits⟩,source,extra,perm,order⟩ := schedule
  obtain ⟨ls,rs,rfl⟩ := List.mem_iff_append.mp hit
  obtain ⟨a,u,pre,step,post⟩ := visits.select
  obtain ⟨d,w,v,run,valid,dest⟩ := step.extract use
  refine ⟨a,u,d,w,v,⟨reg.registry,reg.ready,valid,pre.progress.cur.trans reg.home,
    post.progress.during.trans reg.tables,?_⟩,run,dest⟩
  intro y t site
  have reorder : source.Perm (n :: ((ls ++ rs) ++ extra)) :=
    perm.trans (List.perm_middle.append_right extra)
  have cut := fun m => focusItem (f := walk m) reorder (fun _ => growsVisit) (use.cost site)
  apply reg.keep
  · refine ⟨site.later.trans post.progress.during,?_,?_⟩
    · intro m
      cases m with
      | zero => intro _ _ bad; contradiction
      | succ m => rw [order]; exact Cost.seq growsAdd (cut m).1
    intro mode m k h active room
    cases m with
    | zero => obtain ⟨_,_,bad,_⟩ := room; contradiction
    | succ m =>
      rw [order] at room
      obtain ⟨here,away⟩ := (cut m).2 (room.split growsAdd (cut m).1).2
      obtain ⟨j,part⟩ := use.room site here
      have other := fun x (i : x ∈ ls ++ rs) => away x (List.mem_append_left _ i)
      have prior := pre.safe (k := k) (m := m) (fun x i _ => other x (List.mem_append_left _ i)) h
      obtain ⟨held,snap⟩ := site.protect prior (pre.progress.record.trans active) part
      exact ⟨post.safe (m := m) (fun x i _ => other x (List.mem_append_right _ i)) held,snap⟩
  · intro _ m room same
    cases m with
    | zero => obtain ⟨_,_,bad,_⟩ := room; contradiction
    | succ m =>
      rw [order] at room
      obtain ⟨before,_,hit,apart⟩ := (room.split growsAdd (cut m).1).1.none growsAdd
      cases hit
      rw [same] at apart
      change (pin y.sp :: before).count (pin y.sp) = _ at apart
      simp at apart

theorem Schedule.value {e} (schedule : Schedule c root xs) (hit : n ∈ xs) (use : Uses n (.expr e)) :
    ValueRecording c e := by
  obtain ⟨_,_,_,_,_,reg,run,dest⟩ := schedule.select hit use
  exact reg.value run dest

theorem Schedule.block {t} (schedule : Schedule c root xs) (hit : .block t ∈ xs) :
    Conditions.BlockRecording c t := schedule.select hit .block

def Recorded (c : ScanCx) (bs : List Binder) :=
  ∀ {p e s}, Binder.mk p (.in_ e) s ∈ bs → ValueRecording c e

theorem Schedule.domains {bs} (schedule : Schedule c root (inputs bs ++ xs)) : Recorded c bs :=
  fun hit => schedule.value (List.mem_append_left _ (List.mem_map_of_mem hit)) .domain

variable {bs : List Binder} {s : Span} {e : Expr} {g : Option Expr}
    {seq : Bool} {q : Quant} {body : _root_.Surface.Block}

theorem collection (ok : ValueRecording c (.mk (collect seq e bs g) s)) :
    Recorded c bs ∧ ValueRecording c e ∧ ∀ f, g = some f → ValueRecording c f := by
  obtain ⟨_,_,_,_,_,run,dest,reg⟩ := Region.body ok
  have schedule : Schedule c (.mk (collect seq e bs g) s) (inputs bs ++ result g e) := by
    refine ⟨⟨_,_,reg,comprehension reg.valid dest run⟩,
      .expr e :: (inputs bs ++ g.toList.map Node.expr),[],?_,?_⟩
    · simp only [result,List.append_nil,← List.append_assoc]
      exact List.perm_append_comm (l₁ := [Node.expr e])
    intro m
    cases seq <;> cases g <;> simp only [collect,Bool.false_eq_true,↓reduceIte] <;> rw [BodyLimits.Occurrence.visit] <;>
      simp [Expr.sp,inputs,List.forM_append,List.forM_map]
  refine ⟨schedule.domains,schedule.value (List.mem_append_right _ (by simp [result])) .expr,?_⟩
  rintro f rfl
  exact schedule.value (List.mem_append_right _ (by simp [result])) .expr

theorem quantified (ok : ValueRecording c (.mk (.quant q bs body) s)) :
    Recorded c bs ∧ Conditions.BlockRecording c body := by
  obtain ⟨_,_,_,_,_,run,_,reg⟩ := Region.body ok
  have schedule : Schedule c (.mk (.quant q bs body) s) (inputs bs ++ [.block body]) := by
    refine ⟨⟨_,_,reg,quantifier reg.valid run⟩,inputs bs ++ [.block body],[],by simp,?_⟩
    intro m
    rw [BodyLimits.Occurrence.visit]
    simp [Expr.sp,inputs,List.forM_append,List.forM_map]
  exact ⟨schedule.domains,schedule.block (List.mem_append_right _ List.mem_cons_self)⟩

end BinderVisit
end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
