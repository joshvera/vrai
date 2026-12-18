import Pipeline.Surface.Tr.Whole.Records.BodyIfOrder

/-! F0019, #440. The checker can reorder branches and stamp nested
spans at the end. A selected child still has the only copy of its
expression slot in the original occurrence walk. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open _root_.Surface.Check (St M V)
open BodyHistory BodyHistory.Slots
open BodyLimits (ScanCx)
namespace Conditions
local notation "walk" => BodyLimits.Occurrence.visit

def Part.node : Part → BodyLimits.Occurrence.Node
  | .expr x => .expr x
  | .block t => .block t

variable {sp : Span} {p : Part} {m : Nat} {rows : List Row} {sites : List Span}
    {root last : Expr} {ps : List Part}

open Classical in
/-- Only counts zero, one, and at least two matter for a single slot.
Quantifying over depth lets each nested branch use its own subwalk. -/
noncomputable def count (sp : Span) (p : Part) : Nat :=
  if ∃ m, Room sp (walk m p.node) 0 then 0
  else if ∃ m, Room sp (walk m p.node) 1 then 1 else 2

open Classical in
noncomputable def stamp (sp : Span) (sites : List Span) := if sp ∈ sites then 1 else 0

theorem countCost : Cost sp (walk m p.node) (count sp p) := by
  unfold count
  split
  · exact growsVisit
  intro x y run
  split
  · rename_i no _
    by_cases eq : y.count (pin sp) ≤ x.count (pin sp) + 0
    · exact False.elim (no ⟨m,x,y,run,eq⟩)
    omega
  · rename_i no
    by_cases eq : y.count (pin sp) ≤ x.count (pin sp) + 1
    · exact False.elim (no ⟨m,x,y,run,eq⟩)
    omega

theorem countPositive (cost : ∀ m, Cost sp (walk m p.node) 1) : 1 ≤ count sp p := by
  unfold count
  split
  · rename_i h
    obtain ⟨n,room⟩ := h
    have := room.bound (cost n)
    contradiction
  · split <;> decide

theorem countRoom (le : count sp p ≤ 1) : ∃ n, Room sp (walk n p.node) 1 := by
  unfold count at le
  split at le
  · rename_i h
    obtain ⟨n,x,y,r,lt⟩ := h
    exact ⟨n,x,y,r,by omega⟩
  split at le
  · assumption
  · contradiction

private theorem finalCost : Cost sp (walk m (.expr last)) (count sp (.expr (finish last))) := by
  unfold finish
  split
  · rename_i t s eq
    obtain ⟨k,pos⟩ := last
    change k = _ at eq
    subst k
    cases m with
    | zero => intro _ _ h; contradiction
    | succ n =>
      rw [BodyLimits.Occurrence.visit]
      dsimp only
      rw [← Nat.zero_add (count sp (.expr t))]
      refine Cost.seq growsAdd ?_
      cases n with
      | zero => intro _ _ h; contradiction
      | succ j =>
        rw [blockSites,← Nat.zero_add (count sp (.expr t))]
        exact Cost.seq (i := 0) (growsList fun _ => growsStmt) (countCost (p := .expr t))
  · exact countCost (p := .expr last)

theorem Chain.cost (chain : Chain root rows sites last) (sp : Span) (m : Nat) :
    Cost sp (walk m (.expr root))
      (stamp sp sites + ((parts rows ++ [Part.expr last]).map (count sp)).sum) := by
  induction chain generalizing m with
  | last =>
    simp only [stamp,List.not_mem_nil,↓reduceIte,parts,List.flatMap_nil,List.nil_append,
      List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,Nat.zero_add]
    exact finalCost
  | @more x t e s rows sites y tail ih =>
    cases m with
    | zero => intro _ _ h; contradiction
    | succ m =>
      have head : Cost sp (BodyLimits.Occurrence.add .expression s) (stamp sp [s]) := by
        unfold stamp
        split
        · rename_i mem
          obtain rfl := List.mem_singleton.mp mem
          intro a b run
          cases run
          change a.count (pin sp) + 1 ≤ (pin sp :: a).count (pin sp)
          simp
        · exact growsAdd
      have tests := countCost (p := .expr x) (m := m) (sp := sp)
      have yes := countCost (p := .block t) (m := m) (sp := sp)
      have all := head.seq (tests.seq (yes.seq (ih m)))
      rw [BodyLimits.Occurrence.visit]
      dsimp only
      apply all.weaker
      have le : stamp sp (s :: sites) ≤ stamp sp [s] + stamp sp sites := by
        unfold stamp
        split
        · rename_i mem
          rcases List.mem_cons.mp mem with rfl | h
          · rw [ite_eq_left List.mem_cons_self]; omega
          · rw [ite_eq_left h]; omega
        · exact Nat.zero_le _
      simp only [parts,List.flatMap_cons,List.cons_append,List.nil_append,List.map_cons,List.sum_cons]
      omega

variable {a b u z : St} {ls rs : List Part} {w : Option Check.Ty} {v : V}
  {d : Nat} {c : ScanCx}

theorem Visits.progress (h : Visits b ps z) : Pass.Progress true b z := by
  induction h with
  | nil => exact .refl _
  | @cons b p w d v a ps z run _ _ ih =>
    cases p with
    | expr => exact (((Pass.step d).exprAt _ _).progress run).trans ih
    | block => exact (((Pass.step d).blockAt _ _).progress run).trans ih

theorem Visits.indices (h : Visits b ps z) (valid : Index.State (Index.extent b) b) :
    Index.State (Index.extent z) z := by
  induction h with
  | nil => exact valid
  | @cons b p w d v a ps z run dest _ ih =>
    cases p with
    | expr => exact ih (((Index.step d).exprAt _ _ dest (Index.Extent.refl _) valid run).2.1)
    | block => exact ih (((Index.step d).blockAt _ _ dest (Index.Extent.refl _) valid run).2.1)

theorem Visits.safe {k : Focus} (h : Visits b ps z)
    (zero : (ps.map (count k.key.span)).sum = 0) (start : State k b) : State k z := by
  induction h with
  | nil => exact start
  | @cons b p w d v a ps z run dest _ ih =>
    rw [List.map_cons,List.sum_cons,Nat.add_eq_zero_iff] at zero
    apply ih zero.2
    have off : ∃ m, Room k.key.span (walk m p.node) 0 := by
      have h := zero.1
      unfold count at h
      split at h
      · assumption
      split at h <;> contradiction
    obtain ⟨m,room⟩ := off
    have away : child k (walk m p.node) := fun _ => room.none growsVisit
    cases p with
    | expr =>
      exact ((Slots.step d).exprAt _ _ (child.expr (d := m) away) start run).1
    | block =>
      exact ((Slots.step d).blockAt _ _ (child.block (d := m) away) start run).1

theorem Visits.select (h : Visits b (ls ++ p :: rs) z) :
    ∃ a u d w v, Visits b ls a ∧ (Part.run d w p).run a = .ok (v,u) ∧
      Index.Good (Index.extent a) w ∧ Visits u rs z := by
  induction ls generalizing b with
  | nil =>
    cases h with
    | cons run dest rest => exact ⟨_,_,_,_,_,.nil,run,dest,rest⟩
  | cons x xs ih =>
    cases h with
    | cons run dest rest =>
      obtain ⟨_,_,_,_,_,pre,hit,good,post⟩ := ih rest
      exact ⟨_,_,_,_,_,.cons run dest pre,hit,good,post⟩

structure Inside (b z : St) (p : Part) (y : Expr) (u : St) : Prop where
  later : Pass.During u z
  cost : ∀ n, Cost y.sp (walk n p.node) 1
  protect : ∀ {mode n}, let k := focus mode y.sp
    State k b → b.record = true → Room y.sp (walk n p.node) 1 →
    State (save k u) z ∧ Recorded k y u

/-- For blocks the selected occurrence can be arbitrarily deep in the
statements or the tail, just as for standalone value expressions. -/
structure Region (c : ScanCx) (b z : St) (p : Part) : Prop where
  registry : BodyStmt.Guard.Registry c.st
  ready : c.unit < c.st.units.size ∧ c.st.opaqueTys = []
  valid : Index.State (Index.extent b) b
  home : b.cur = c.unit
  tables : Pass.During z c.st
  keep : ∀ {y u}, Inside b z p y u → Saved c u y.sp

private theorem total_eq {xs ys : List Nat} (h : xs.Perm ys) : xs.sum = ys.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ a b => exact a.trans b

theorem Visits.inactive {k : Focus} (h : Visits b ps z) (off : ¬ k.live)
    (start : State k b) : State k z := by
  induction h with
  | nil => exact start
  | @cons b p w d v a ps z run dest _ ih =>
    cases p with
    | expr => exact ih ((Slots.step d).exprAt _ _ (Or.inr (fun on => (off on).elim)) start run).1
    | block => exact ih ((Slots.step d).blockAt _ _ (Or.inl (fun on => (off on).elim)) start run).1

/-- A checked child with the prefix and suffix that isolate any slot
below it. Blocks have no expression stamp of their own. -/
structure Window (b z : St) (src : Part) (a u : St) (dst : Part) : Prop where
  pre : Pass.Progress true b a
  post : Pass.During u z
  inactive : ∀ {k : Focus}, ¬ k.live → State k b → State k a
  valid : Index.State (Index.extent a) a
  lift : ∀ {y : Expr}, (∀ n, Cost y.sp (walk n dst.node) 1) →
    (∀ n, Cost y.sp (walk n src.node) 1) ∧
    (∀ e, src = .expr e → Operand.Proper e y) ∧
    ∀ n, Room y.sp (walk n src.node) 1 →
      (∃ j, Room y.sp (walk j dst.node) 1) ∧
      ∀ {k : Focus}, k.key.span = y.sp → (State k b → State k a) ∧ (State k u → State k z)

theorem Window.trans {src mid dst} {m h : St} (first : Window b z src a u mid)
    (second : Window a u mid m h dst) : Window b z src m h dst := by
  refine ⟨first.pre.trans second.pre,second.post.trans first.post,
    fun off start => second.inactive off (first.inactive off start),second.valid,?_⟩
  intro y cost
  obtain ⟨part,_,inner⟩ := second.lift (y := y) cost
  obtain ⟨whole,proper,outer⟩ := first.lift (y := y) part
  refine ⟨whole,proper,?_⟩
  intro n room
  obtain ⟨⟨j,paid⟩,front⟩ := outer n room
  obtain ⟨hit,back⟩ := inner j paid
  refine ⟨hit,?_⟩
  intro k same
  exact ⟨(back same).1 ∘ (front same).1,(front same).2 ∘ (back same).2⟩

theorem Window.inside {src dst} {t : St} {x : Expr}
    (part : Window b z src a u dst) (site : Inside a u dst x t) :
    Inside b z src x t ∧ ∀ e, src = .expr e → Operand.Proper e x := by
  obtain ⟨cost,proper,keep⟩ := part.lift (y := x) site.cost
  refine ⟨⟨site.later.trans part.post,cost,?_⟩,proper⟩
  intro mode n k h active room
  obtain ⟨⟨j,child⟩,frame⟩ := keep n room
  obtain ⟨held,hit⟩ := site.protect ((frame (k := k) rfl).1 h) (part.pre.record.trans active) child
  exact ⟨(frame (k := save k t) rfl).2 held,hit⟩

theorem Window.region {src dst} (part : Window b z src a u dst) (reg : Region c b z src) :
    Region c a u dst := by
  exact ⟨reg.registry,reg.ready,part.valid,part.pre.cur.trans reg.home,
    part.post.trans reg.tables,fun site => reg.keep (part.inside site).1⟩

theorem selectVisit {branches : Array Row} {nested : Array Span} {order : List Part}
    (chain : Chain root branches.toList (root.sp :: nested.toList) last)
    (valid : Index.State (Index.extent b) b)
    (perm : (parts branches.toList ++ [Part.expr last]).Perm order)
    (visits : Visits b order u) (closing : Closing nested u z)
    (hit : p ∈ parts branches.toList ++ [Part.expr last]) :
    ∃ a m d w v, Window b z (.expr root) a m p ∧ (Part.run d w p).run a = .ok (v,m) ∧
      Index.Good (Index.extent a) w := by
  obtain ⟨first,vs,acc,out,closeRun⟩ := closing
  obtain ⟨ls,rs,rfl⟩ := List.mem_iff_append.mp (perm.mem_iff.mp hit)
  obtain ⟨a,m,_,_,_,pre,run,dest,post⟩ := visits.select
  refine ⟨a,m,_,_,_,⟨pre.progress,post.progress.during.trans
    (closePass.progress (b := true) closeRun).during,fun off => pre.inactive off,
    pre.indices valid,?_⟩,run,dest⟩
  intro y cost
  have pos := countPositive cost
  have budget := fun n => chain.cost y.sp n
  have total := total_eq (perm.map (count y.sp))
  rw [List.map_append (l₁ := ls),List.sum_append,List.map_cons,List.sum_cons] at total
  have apart : ∀ n, Room y.sp (walk n (.expr root)) 1 →
      y.sp ∉ root.sp :: nested.toList ∧ (ls.map (count y.sp)).sum = 0 ∧
      (rs.map (count y.sp)).sum = 0 ∧ count y.sp p ≤ 1 := by
    intro n room
    have le := room.bound (budget n)
    have none : y.sp ∉ root.sp :: nested.toList := by
      intro mem
      unfold stamp at le
      rw [ite_eq_left mem] at le
      omega
    exact ⟨none,by omega,by omega,by omega⟩
  refine ⟨fun n => (budget n).weaker (by omega),?_,?_⟩
  · intro e eq
    cases eq
    intro n room same
    exact (apart n room).1 (by rw [same]; exact List.mem_cons_self)
  intro n room
  obtain ⟨off,left,right,le⟩ := apart n room
  refine ⟨countRoom le,?_⟩
  intro k same
  have good : Good k nested := by
    intro s mem _ eq
    exact off (.tail _ ((eq.trans same) ▸ mem))
  rw [← same] at left right
  exact ⟨pre.safe left,fun held => (closeSafe good (post.safe right held) closeRun).1⟩

theorem Scheduled.select {branches : Array Row} {nested : Array Span}
    (chain : Chain root branches.toList (root.sp :: nested.toList) last)
    (sched : Scheduled c z root branches nested last)
    (hit : p ∈ parts branches.toList ++ [Part.expr last]) :
    ∃ a u d w v, Region c a u p ∧ (Part.run d w p).run a = .ok (v,u) ∧
      Index.Good (Index.extent a) w := by
  obtain ⟨_,_,_,reg,perm,visits,close⟩ := sched
  obtain ⟨_,_,_,_,_,part,run,good⟩ := selectVisit chain reg.valid perm visits close hit
  refine ⟨_,_,_,_,_,⟨reg.registry,reg.ready,part.valid,part.pre.cur.trans reg.home,
    part.post.trans reg.tables,?_⟩,run,good⟩
  intro y t site
  obtain ⟨inside,proper⟩ := part.inside site
  exact reg.keep ⟨inside.later,inside.cost,inside.protect⟩ (fun _ => proper _ rfl)

theorem Region.value (reg : Region c b z (.expr root))
    (run : (Check.exprAt d root w).run b = .ok (v,z)) (dest : Index.Good (Index.extent b) w) :
    ValueRecording c root := by
  have direct : Operand.Region c b z root true :=
    ⟨reg.registry,reg.ready,reg.valid,reg.home,reg.tables,fun h _ => reg.keep ⟨h.later,h.cost,h.protect⟩⟩
  exact direct.checked run dest

def BlockRecording (c : ScanCx) (t : _root_.Surface.Block) :=
  ∃ b z d w v, Region c b z (.block t) ∧ (Check.blockAt d t w).run b = .ok (v,z) ∧
    Index.Good (Index.extent b) w

/-- All tests and then-blocks are recorded. For a final empty block
the checker visits the tail expression, skipping the wrapper. -/
inductive Covered (value : Expr → Prop) (block : _root_.Surface.Block → Prop) : Expr → Prop where
  | last {e : Expr} (final : ∀ x t o, e.k ≠ .if_ x t o)
      (ok : value (finish e)) : Covered value block e
  | more {x t e s} (test : value x) (yes : block t)
      (no : Covered value block e) : Covered value block (.mk (.if_ x t (some e)) s)

theorem Chain.coverage {value : Expr → Prop} {blocks : _root_.Surface.Block → Prop}
    (chain : Chain root rows sites last)
    (all : ∀ p ∈ parts rows ++ [Part.expr last],
      match p with | .expr x => value x | .block t => blocks t) :
    Covered value blocks root := by
  induction chain with
  | last final => exact .last final (all _ List.mem_cons_self)
  | more tail ih =>
    simp only [parts,List.flatMap_cons,List.cons_append,List.nil_append] at all
    exact .more (all _ List.mem_cons_self) (all _ (.tail _ List.mem_cons_self))
      (ih (fun _ h => all _ (.tail _ (.tail _ h))))

theorem Chain.covered (chain : Chain root rows sites last)
    (all : ∀ p ∈ parts rows ++ [Part.expr last], ∃ a u d w v, Region c a u p ∧
      (Part.run d w p).run a = .ok (v,u) ∧ Index.Good (Index.extent a) w) :
    Covered (ValueRecording c) (BlockRecording c) root := by
  apply chain.coverage
  intro p hit
  cases p with
  | expr =>
    obtain ⟨_,_,_,_,_,reg,run,dest⟩ := all _ hit
    exact reg.value run dest
  | block => exact all _ hit

theorem covered {x t e s} (ok : ValueRecording c (.mk (.if_ x t (some e)) s)) :
    Covered (ValueRecording c) (BlockRecording c) (.mk (.if_ x t (some e)) s) := by
  obtain ⟨d,b,w,v,z,body,good,reg⟩ := Operand.Region.body ok
  rw [Check.exprBodyAt.eq_def] at body
  simp only [_root_.Surface.Expr.k] at body
  cases d with
  | zero => rw [Check.ifExprAt] at body; contradiction
  | succ d =>
    obtain ⟨_,_,_,chain,run⟩ := checked body
    exact chain.covered (fun _ hit => (schedule reg good run).select chain hit)

theorem blockWindow {t s} (valid : Index.State (Index.extent b) b) :
    Window b z (.expr (.mk (.block t) s)) b z (.block t) := by
  refine ⟨.refl _,.refl _,fun _ h => h,valid,?_⟩
  intro y cost
  have walks : ∀ m, walk (m+1) (.expr (.mk (.block t) s)) =
      (do BodyLimits.Occurrence.add .expression s; walk m (.block t)) := by
    intro m
    rw [BodyLimits.Occurrence.visit]
  refine ⟨?_,?_,?_⟩
  · intro m
    cases m with
    | zero => intro _ _ h; contradiction
    | succ m => rw [Part.node,walks]; exact Cost.seq growsAdd (cost m)
  · intro e shape
    cases shape
    intro m room eq
    cases m with
    | zero => obtain ⟨_,_,bad,_⟩ := room; contradiction
    | succ m =>
      rw [walks] at room
      obtain ⟨before,_,hit,apart⟩ := (room.split growsAdd (cost m)).1.none growsAdd
      cases hit
      change s = y.sp at eq
      rw [eq] at apart
      change (pin y.sp :: before).count (pin y.sp) = _ at apart
      simp at apart
  intro m room
  cases m with
  | zero => obtain ⟨_,_,bad,_⟩ := room; contradiction
  | succ m =>
    rw [Part.node,walks] at room
    exact ⟨⟨m,(room.split growsAdd (cost m)).2⟩,fun _ => ⟨id,id⟩⟩

theorem block {t s} (ok : ValueRecording c (.mk (.block t) s)) : BlockRecording c t := by
  obtain ⟨d,b,w,v,z,body,good,reg⟩ := Operand.Region.body ok
  rw [Check.exprBodyAt.eq_def] at body
  simp only [_root_.Surface.Expr.k] at body
  refine ⟨_,_,d,w,v,⟨reg.registry,reg.ready,reg.valid,reg.home,reg.tables,?_⟩,body,good⟩
  intro y a site
  obtain ⟨inside,proper⟩ := (blockWindow (s := s) reg.valid).inside site
  exact reg.keep ⟨inside.later,inside.cost,inside.protect⟩ (fun _ => proper _ rfl)

end Conditions



end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
