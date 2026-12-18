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

theorem Scheduled.select {branches : Array Row} {nested : Array Span}
    (chain : Chain root branches.toList (root.sp :: nested.toList) last)
    (sched : Scheduled c z root branches nested last)
    (hit : p ∈ parts branches.toList ++ [Part.expr last]) :
    ∃ a u d w v, Region c a u p ∧ (Part.run d w p).run a = .ok (v,u) ∧
      Index.Good (Index.extent a) w := by
  obtain ⟨b,m,order,reg,perm,visits,first,vs,acc,out,closeRun⟩ := sched
  obtain ⟨ls,rs,rfl⟩ := List.mem_iff_append.mp (perm.mem_iff.mp hit)
  obtain ⟨a,u,_,_,_,pre,run,dest,post⟩ := visits.select
  refine ⟨a,u,_,_,_,⟨reg.registry,reg.ready,pre.indices reg.valid,
    pre.progress.cur.trans reg.home,post.progress.during.trans
      ((closePass.progress (b := true) closeRun).during.trans reg.tables),?_⟩,run,dest⟩
  intro y t site
  have pos := countPositive site.cost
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
  apply reg.keep
  · refine ⟨site.later.trans (post.progress.trans
      (closePass.progress (b := true) closeRun)).during,?_,?_⟩
    · intro n; exact (budget n).weaker (by omega)
    · intro mode n k h active room
      obtain ⟨off,left,right,le⟩ := apart n room
      obtain ⟨j,part⟩ := countRoom le
      obtain ⟨held,snap⟩ := site.protect (pre.safe left h) (pre.progress.record.trans active) part
      have good : Good (save k t) nested := by
        intro s mem _ eq
        change s = y.sp at eq
        exact off (.tail _ (eq ▸ mem))
      exact ⟨(closeSafe good (post.safe right held) closeRun).1,snap⟩
  · intro _ n room same
    exact (apart n room).1 (by rw [same]; exact List.mem_cons_self)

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
inductive Covered (c : ScanCx) : Expr → Prop where
  | last {e : Expr} (final : ∀ x t o, e.k ≠ .if_ x t o)
      (ok : ValueRecording c (finish e)) : Covered c e
  | more {x t e s} (test : ValueRecording c x) (yes : BlockRecording c t)
      (no : Covered c e) : Covered c (.mk (.if_ x t (some e)) s)

theorem Chain.covered (chain : Chain root rows sites last)
    (all : ∀ p ∈ parts rows ++ [Part.expr last], ∃ a u d w v, Region c a u p ∧
      (Part.run d w p).run a = .ok (v,u) ∧ Index.Good (Index.extent a) w) :
    Covered c root := by
  induction chain with
  | last final =>
    obtain ⟨_,_,_,_,_,reg,run,dest⟩ := all _ List.mem_cons_self
    exact .last final (reg.value run dest)
  | more tail ih =>
    simp only [parts,List.flatMap_cons,List.cons_append,List.nil_append] at all
    obtain ⟨_,_,_,_,_,reg,run,dest⟩ := all _ List.mem_cons_self
    exact .more (reg.value run dest) (all _ (.tail _ List.mem_cons_self))
      (ih (fun _ h => all _ (.tail _ (.tail _ h))))

theorem covered {x t e s} (ok : ValueRecording c (.mk (.if_ x t (some e)) s)) :
    Covered c (.mk (.if_ x t (some e)) s) := by
  obtain ⟨d,b,w,v,z,body,good,reg⟩ := Operand.Region.body ok
  rw [Check.exprBodyAt.eq_def] at body
  simp only [_root_.Surface.Expr.k] at body
  cases d with
  | zero => rw [Check.ifExprAt] at body; contradiction
  | succ d =>
    obtain ⟨_,_,_,chain,run⟩ := checked body
    exact chain.covered (fun _ hit => (schedule reg good run).select chain hit)

theorem block {t s} (ok : ValueRecording c (.mk (.block t) s)) : BlockRecording c t := by
  obtain ⟨d,b,w,v,z,body,good,reg⟩ := Operand.Region.body ok
  rw [Check.exprBodyAt.eq_def] at body
  simp only [_root_.Surface.Expr.k] at body
  refine ⟨_,_,d,w,v,⟨reg.registry,reg.ready,reg.valid,reg.home,reg.tables,?_⟩,body,good⟩
  intro y a site
  have walks : ∀ m, walk (m+1) (.expr (.mk (.block t) s)) =
      (do BodyLimits.Occurrence.add .expression s; walk m (.block t)) := by
    intro m
    rw [BodyLimits.Occurrence.visit]
  apply reg.keep
  · refine ⟨site.later,?_,?_⟩
    · intro m
      cases m with
      | zero => intro _ _ h; contradiction
      | succ m => rw [walks]; exact Cost.seq growsAdd (site.cost m)
    · intro mode m k h active room
      cases m with
      | zero => obtain ⟨_,_,bad,_⟩ := room; contradiction
      | succ m =>
        rw [walks] at room
        exact site.protect h active (room.split growsAdd (site.cost m)).2
  · intro _ m room eq
    cases m with
    | zero => obtain ⟨_,_,bad,_⟩ := room; contradiction
    | succ m =>
      rw [walks] at room
      obtain ⟨before,_,hit,apart⟩ := (room.split growsAdd (site.cost m)).1.none growsAdd
      cases hit
      change s = y.sp at eq
      rw [eq] at apart
      change (pin y.sp :: before).count (pin y.sp) = _ at apart
      simp at apart

end Conditions



end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
