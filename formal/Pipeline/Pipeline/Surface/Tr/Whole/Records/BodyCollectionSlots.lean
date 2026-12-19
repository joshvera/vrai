import Pipeline.Surface.Tr.Whole.Records.BodyBinarySlots

/-! F0019, #440. Separate the source occurrence walk from the order
in which the checker visits a collection's elements. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open BodyHistory BodyHistory.Slots
open BodyLimits.Occurrence (Collect)

namespace Operand
variable {α : Type} {f : α → Collect} {items others : List α} {x : α} {sp : Span}

/-- Move the chosen element to the front of the permutation, then
split the original walk around it. A second occurrence in either
part would exceed the one available slot. -/
theorem focusByRole {role : BodyLimits.Occurrence.Role} (order : items.Perm (x :: others))
    (grow : ∀ a, ByRole.Grows sp (f a) role) (hit : ByRole.Cost sp (f x) 1 role) :
    ByRole.Cost sp (items.forM f) 1 role ∧
    (ByRole.Room sp (items.forM f) 1 role → ByRole.Room sp (f x) 1 role ∧ ∀ y ∈ others, ByRole.Apart sp (f y) role) := by
  have mem := order.mem_iff.mpr List.mem_cons_self
  obtain ⟨ls,rs,rfl⟩ := List.mem_iff_append.mp mem
  have perm : (ls ++ rs).Perm others :=
    (List.perm_middle.symm.trans order).cons_inv
  have append : (ls ++ x :: rs).forM f = (ls.forM f >>= fun _ => (f x >>= fun _ => rs.forM f)) := by
    exact List.forM_append
  rw [append]
  constructor
  · exact ByRole.Cost.seq (ByRole.growsList grow) (ByRole.Cost.seq hit (ByRole.growsList grow))
  · intro room
    obtain ⟨left,rest⟩ := room.split (ByRole.growsList grow) (ByRole.Cost.seq hit (ByRole.growsList grow))
    obtain ⟨middle,right⟩ := rest.split hit (ByRole.growsList grow)
    refine ⟨middle,?_⟩
    intro y hy
    rcases List.mem_append.mp (perm.mem_iff.mpr hy) with a | b
    · exact (left.each grow y a).none (grow _)
    · exact (right.each grow y b).none (grow _)

theorem focusItem (order : items.Perm (x :: others))
    (grow : ∀ a, Grows sp (f a)) (hit : Cost sp (f x) 1) :
    Cost sp (items.forM f) 1 ∧
    (Room sp (items.forM f) 1 → Room sp (f x) 1 ∧ ∀ y ∈ others, Apart sp (f y)) :=
  focusByRole (role := .expression) order grow hit

open _root_.Surface.Check (St V)
open BodyLimits (ScanCx)
local notation "walk" => BodyLimits.Occurrence.visit

/-- Each expectation belongs to the state immediately before that element. -/
inductive Order : St → List Expr → St → Prop where
  | nil {s} : Order s [] s
  | cons {b x w d v a xs z}
      (run : (Check.exprAt d x w).run b = .ok (v,a)) (dest : Index.Good (Index.extent b) w)
      (rest : Order a xs z) : Order b (x :: xs) z

namespace Order
variable {b z : St} {xs ys : List Expr} {e : Expr}

theorem progress (order : Order b xs z) : Pass.Progress true b z := by
  induction order with
  | nil => exact .refl _
  | cons run dest _ ih => exact (interval run dest).progress.trans ih

theorem indices (order : Order b xs z) :
    Index.State (Index.extent b) b → Index.State (Index.extent z) z := by
  induction order with
  | nil => exact id
  | cons run dest _ ih => exact ih ∘ (interval run dest).indices

theorem safe {k : Focus} (order : Order b xs z) (ok : Good k xs) : State k b → State k z := by
  induction order with
  | nil => exact id
  | cons run dest _ ih =>
    exact ih (fun _ mem => ok _ (.tail _ mem)) ∘ (interval run dest).safe (ok _ (.head _))

theorem select (order : Order b (xs ++ e :: ys) z) :
    ∃ a u d w v, Order b xs a ∧ (Check.exprAt d e w).run a = .ok (v,u) ∧
      Index.Good (Index.extent a) w ∧ Order u ys z := by
  induction xs generalizing b with
  | nil =>
    cases order with
    | cons run dest rest => exact ⟨_,_,_,_,_,.nil,run,dest,rest⟩
  | cons x xs ih =>
    cases order with
    | cons run dest rest =>
      obtain ⟨_,_,_,_,_,before,hit,good,last⟩ := ih rest
      exact ⟨_,_,_,_,_,.cons run dest before,hit,good,last⟩

end Order

def entries (ps : List (Expr × Expr)) := ps.flatMap fun p => [p.1,p.2]

inductive Elements : ExprKind → List Expr → Prop where
  | seq {xs} : Elements (.seq xs) xs
  | set {xs} : Elements (.set xs) xs
  | map {ps} : Elements (.map ps) (entries ps)
  | tuple {xs} : Elements (.tuple xs) xs

variable {b a z u : St} {xs ys ls rs : List Expr} {e y : Expr} {c : ScanCx}
  {kind : ExprKind} {s : Span}

theorem Elements.walks (form : Elements kind xs) (m : Nat) :
    walk (m+1) (.expr (.mk kind s)) = (do
      BodyLimits.Occurrence.add .expression s
      xs.forM fun x => walk m (.expr x)) := by
  cases form <;> rw [BodyLimits.Occurrence.visit] <;> try rfl
  rename_i ps
  dsimp only
  congr 1
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨k,v⟩ := p
    simp only [List.forIn_cons,bind_assoc,pure_bind]
    rw [ih]
    rfl

/-- Separate the checked element from both surrounding lists, once
for an ordinary visit or independently for each repeated visit. -/
theorem Elements.isolate {x : Expr} (form : Elements kind xs) (perm : xs.Perm (ls ++ x :: rs))
    (cost : ∀ n, Cost y.sp (walk n (.expr x)) 1) :
    (∀ n, Cost y.sp (walk n (.expr (.mk kind s))) 1) ∧ Proper (.mk kind s) y ∧
    ∀ n, Room y.sp (walk n (.expr (.mk kind s))) 1 →
      (∃ j, Room y.sp (walk j (.expr x)) 1) ∧
      ∀ {k : Focus}, k.key.span = y.sp → Good k ls ∧ Good k rs := by
  have order : xs.Perm (x :: (ls ++ rs)) := perm.trans List.perm_middle
  have cut := fun m => focusItem (f := fun t => walk m (.expr t)) order
    (fun _ => growsVisit) (cost m)
  refine ⟨?_,?_,?_⟩
  · intro m
    cases m with
    | zero => intro _ _ h; contradiction
    | succ m => rw [form.walks]; exact Cost.seq growsAdd (cut m).1
  · intro m room eq
    cases m with
    | zero => obtain ⟨_,_,bad,_⟩ := room; contradiction
    | succ m =>
      rw [form.walks] at room
      obtain ⟨before,_,hit,apart⟩ := (room.split growsAdd (cut m).1).1.none growsAdd
      cases hit
      change s = y.sp at eq
      rw [eq] at apart
      change (pin y.sp :: before).count (pin y.sp) = _ at apart
      simp at apart
  · intro m room
    cases m with
    | zero => obtain ⟨_,_,bad,_⟩ := room; contradiction
    | succ m =>
      rw [form.walks] at room
      obtain ⟨here,away⟩ := (cut m).2 (room.split growsAdd (cut m).1).2
      refine ⟨⟨_,here⟩,?_⟩
      intro k eq
      exact ⟨fun t hit => Slots.child.expr (d := m)
        fun _ => by rw [eq]; exact away t (List.mem_append_left _ hit),
        fun t hit => Slots.child.expr (d := m)
          fun _ => by rw [eq]; exact away t (List.mem_append_right _ hit)⟩

theorem Elements.child (form : Elements kind xs) (reg : Region c b z (.mk kind s) false)
    (perm : xs.Perm (ls ++ e :: rs)) (pre : Order b ls a) (post : Order u rs z) :
    Region c a u e true := by
  refine ⟨reg.registry,reg.ready,pre.indices reg.valid,pre.progress.cur.trans reg.home,
    post.progress.during.trans reg.tables,?_⟩
  intro y t site _
  obtain ⟨whole,proper,cut⟩ := form.isolate (s := s) (y := y) perm site.cost
  refine reg.keep ⟨site.later.trans post.progress.during,whole,?_⟩ (fun _ => proper)
  intro mode m k h active room
  obtain ⟨⟨_,here⟩,away⟩ := cut m room
  have start := pre.safe (away (k := k) rfl).1 h
  obtain ⟨held,snap⟩ := site.protect start (pre.progress.record.trans active) here
  exact ⟨post.safe (away rfl).2 held,snap⟩

theorem Elements.recorded (form : Elements kind xs) (reg : Region c b z (.mk kind s) false)
    (perm : xs.Perm ys) (order : Order b ys z) (hit : e ∈ xs) : ValueRecording c e := by
  obtain ⟨ls,rs,rfl⟩ := List.mem_iff_append.mp (perm.mem_iff.mp hit)
  obtain ⟨_,_,_,_,_,pre,run,dest,post⟩ := order.select
  exact (form.child reg perm pre post).checked run dest

namespace Same
open _root_.Surface.Check (M)

private abbrev Seed := Option (Nat × V)
private abbrev Acc := Option Check.Ty × List V

private def loop (d : Nat) (xs : List Expr) (pre : Seed) (is : List Nat) (acc : Acc) : M Acc :=
  forIn is acc fun i a => do
    let v ← match pre with
      | some (j,v) => if j == i then pure v else Check.exprAt d xs[i]! a.1
      | none => Check.exprAt d xs[i]! a.1
    pure (.yield (a.1.orElse fun _ => some v.ty, a.2 ++ [v]))

private def todo (pre : Seed) (is : List Nat) : List Nat :=
  match pre with
  | some (j,_) => is.filter (· != j)
  | none => is

/-- The seed has already been checked. At its source index the loop
reuses the value, leaving both the state and the expectation intact. -/
private theorem trace {is : List Nat} {pre : Seed} {acc out : Acc} {d}
    (run : (loop d xs pre is acc).run b = .ok (out,z))
    (safe : Index.State (Index.extent b) b)
    (dest : Index.Good (Index.extent b) acc.1)
    (fixed : pre ≠ none → acc.1 ≠ none) :
    Order b ((todo pre is).map fun i => xs[i]!) z := by
  induction is generalizing b acc with
  | nil => cases run; cases pre <;> simp [todo]; all_goals exact .nil
  | cons i is ih =>
    unfold loop at run
    rw [List.forIn_cons] at run
    obtain ⟨_,_,head,rest⟩ := bindRun run
    rename_i ret endState
    have reads : ((match pre with
        | some (j,v) => if j == i then pure v else Check.exprAt d xs[i]! acc.1
        | none => Check.exprAt d xs[i]! acc.1) >>= fun v =>
      pure (ForInStep.yield (acc.1.orElse fun _ => some v.ty, acc.2 ++ [v]))).run b =
        .ok (ret,endState) := by
      cases pre with
      | none => exact head
      | some a => obtain ⟨j,y⟩ := a; by_cases eq : j = i <;> simpa [eq] using head
    obtain ⟨v,a,expr,last⟩ := bindRun reads
    cases last
    by_cases skip : ∃ w, pre = some (i,w)
    · obtain ⟨w,rfl⟩ := skip
      simp only [BEq.rfl,↓reduceIte] at expr
      cases expr
      simp only [todo,List.filter_cons,bne_self_eq_false,Bool.false_eq_true,↓reduceIte]
      obtain ⟨t,vs⟩ := acc
      cases t with
      | none => exact False.elim (fixed (by simp) rfl)
      | some t => exact ih rest safe dest (fun _ => by simp)
    have actual : (Check.exprAt d xs[i]! acc.1).run b = .ok (v,endState) ∧
        todo pre (i :: is) = i :: todo pre is := by
      cases pre with
      | none => exact ⟨expr,rfl⟩
      | some seed =>
        obtain ⟨j,u⟩ := seed
        have ne : j ≠ i := fun eq => skip ⟨u,by rw [eq]⟩
        simp [ne,Ne.symm ne,todo] at expr ⊢
        exact expr
    rw [actual.2,List.map_cons]
    obtain ⟨le,next,val⟩ := (Index.step d).exprAt _ _ dest (Index.Extent.refl _) safe actual.1
    refine .cons actual.1 dest (ih rest next ?_ ?_)
    · obtain ⟨t,vs⟩ := acc
      cases t
      · exact Index.Good.some (Index.Good.val val)
      · exact Index.Bound.more le dest
    · intro _
      cases acc.1 <;> simp

private theorem elements (xs : List Expr) :
    ((List.range xs.length).map fun i => xs[i]!) = xs := by
  apply List.ext_getElem (by simp)
  intro i h lt
  simp [List.getElem?_eq_getElem lt]

private theorem rotate {i} (hit : i ∈ List.range xs.length) :
    xs.Perm (xs[i]! :: (((List.range xs.length).filter (· != i)).map fun j => xs[j]!)) := by
  have perm : (List.range xs.length).Perm (i :: (List.range xs.length).filter (· != i)) := by
    apply (List.perm_ext_iff_of_nodup List.nodup_range
      (List.nodup_cons.mpr ⟨by simp,List.nodup_range.filter _⟩)).mpr
    intro j
    by_cases eq : j = i <;> simp [eq,hit]
  have result := perm.map fun j => xs[j]!
  rw [elements] at result
  exact result

private def infer (xs : List Expr) (i : Nat) : M Bool := do
  return !(← Check.needsContext xs[i]!)

/-- Context probes precede element inference. Retain their actual states
so a repeated visit can isolate its own prefix before selecting an item. -/
inductive Search : St → St → Prop where
  | nil {b : St} : Search b b
  | cons {b a z : St} {e : Expr} {flag : Bool} (read : (Check.needsContext e).run b = .ok (flag,a))
      (rest : Search a z) : Search b z

theorem Search.indices (path : Search b a) :
    Index.State (Index.extent b) b → Index.State (Index.extent a) a := by
  induction path with
  | nil => exact id
  | cons read _ ih =>
    exact fun h => ih ((Index.Safe.needsContext _) (Index.Extent.refl _) h read).2.1

theorem Search.region (path : Search b a) (reg : Region c b z e false) :
    Region c a z e false := by
  induction path with
  | nil => exact reg
  | cons read _ ih => exact ih (reg.afterContext read)

private theorem search {is : List Nat} {found}
    (run : (is.findM? (infer xs)).run b = .ok (found,u)) :
    Search b u ∧ ∀ i, found = some i → i ∈ is := by
  induction is generalizing b with
  | nil => cases run; exact ⟨.nil,by intro _ eq; contradiction⟩
  | cons i is ih =>
    rw [List.findM?] at run
    obtain ⟨_,_,head,rest⟩ := bindRun run
    obtain ⟨_,_,read,done⟩ := bindRun head
    cases done
    split at rest
    · cases rest
      exact ⟨.cons read .nil,by intro j h; cases h; exact List.mem_cons_self⟩
    obtain ⟨last,mem⟩ := ih rest
    exact ⟨.cons read last,fun j h => List.mem_cons_of_mem _ (mem j h)⟩

/-- The actual order is the source list, possibly with the first
context-independent expression moved to the front. -/
theorem ordered {d want result} (valid : Index.State (Index.extent b) b)
    (dest : Index.Good (Index.extent b) want)
    (run : (Check.sameTypeAt d xs want).run b = .ok (result,z)) :
    ∃ a ys, Search b a ∧ xs.Perm ys ∧ Order a ys z := by
  cases d with
  | zero => rw [Check.sameTypeAt] at run; contradiction
  | succ d =>
    rw [Check.sameTypeAt.eq_def] at run
    cases want with
    | some t =>
      simp only [Option.isNone_some,Bool.false_eq_true,↓reduceIte] at run
      obtain ⟨acc,a,visits,last⟩ := bindRun run
      cases last
      have order := trace (xs := xs) (d := d) (is := List.range xs.length)
        (pre := none) (acc := (some t,[])) visits valid dest (by simp)
      rw [todo,elements] at order
      exact ⟨_,_,.nil,.refl _,order⟩
    | none =>
      simp only [Option.isNone_none,↓reduceIte] at run
      obtain ⟨found,_,seek,rest⟩ := bindRun run
      obtain ⟨pre,mem⟩ := search (xs := xs) seek
      have mid := pre.indices valid
      cases found with
      | none =>
        obtain ⟨acc,a,visits,last⟩ := bindRun rest
        cases last
        have order := trace (xs := xs) (d := d) (is := List.range xs.length)
          (pre := none) (acc := (none,[])) visits mid Index.Good.none (by simp)
        rw [todo,elements] at order
        exact ⟨_,_,pre,.refl _,order⟩
      | some i =>
        obtain ⟨v,a,first,rest⟩ := bindRun rest
        obtain ⟨acc,_,visits,last⟩ := bindRun rest
        cases last
        obtain ⟨_,valid,val⟩ := (Index.step d).exprAt _ _ Index.Good.none
          (Index.Extent.refl _) mid first
        have order := trace (xs := xs) (d := d) (is := List.range xs.length)
          (pre := some (i,v)) (acc := (some (Check.siblingTy v.ty),[])) visits valid
          (Index.Good.some (Index.Good.siblingTy (Index.Good.val val))) (by simp)
        exact ⟨_,_,pre,rotate (mem i rfl),.cons first Index.Good.none order⟩

theorem recorded {d want result} (form : Elements kind xs)
    (reg : Region c b z (.mk kind s) false)
    (dest : Index.Good (Index.extent b) want)
    (run : (Check.sameTypeAt d xs want).run b = .ok (result,z)) (hit : e ∈ xs) :
    ValueRecording c e := by
  obtain ⟨_,_,pre,perm,order⟩ := ordered reg.valid dest run
  exact form.recorded (pre.region reg) perm order hit

end Same

theorem Same.setRun {d w v} (hit : e ∈ xs)
    (good : Index.Good (Index.extent b) w)
    (body : (Check.exprBodyAt (d+1) (.mk (.set xs) s) w).run b = .ok (v,z)) :
    ∃ dest out, Index.Good (Index.extent b) dest ∧
      (Check.sameTypeAt d xs dest).run b = .ok (out,z) := by
  rw [Check.exprBodyAt.eq_def] at body
  simp only [_root_.Surface.Expr.k,List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_mem hit),
    Bool.false_eq_true,↓reduceIte] at body
  obtain ⟨⟨_,_⟩,_,run,done⟩ := bindRun body
  cases done
  refine ⟨_,_,?_,run⟩
  cases w with
  | none => exact Index.Good.none
  | some t =>
    cases t <;> first
      | exact Index.Good.none
      | exact Index.Good.some (Index.Good.setTy (Index.Good.unsome good))

theorem setItem (ok : ValueRecording c (.mk (.set xs) s)) (hit : e ∈ xs) :
    ValueRecording c e := by
  obtain ⟨_,_,_,_,_,body,good,reg⟩ := Region.body ok
  obtain ⟨_,_,dest,run⟩ := Same.setRun hit good body
  exact Same.recorded .set reg dest run hit

theorem Same.seqRun {d w v} (hit : e ∈ xs)
    (good : Index.Good (Index.extent b) w)
    (body : (Check.exprBodyAt (d+1) (.mk (.seq xs) s) w).run b = .ok (v,z)) :
    ∃ dest out, Index.Good (Index.extent b) dest ∧
      (Check.sameTypeAt d xs dest).run b = .ok (out,z) := by
  rw [Check.exprBodyAt.eq_def] at body
  simp only [_root_.Surface.Expr.k,List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_mem hit),
    Bool.false_eq_true,↓reduceIte] at body
  obtain ⟨⟨_,_⟩,_,run,done⟩ := bindRun body
  cases done
  refine ⟨_,_,?_,run⟩
  cases w with
  | none => exact Index.Good.none
  | some t =>
    cases t <;> first
      | exact Index.Good.none
      | exact Index.Good.some (Index.Good.seqTy (Index.Good.unsome good))

theorem seqItem (ok : ValueRecording c (.mk (.seq xs) s)) (hit : e ∈ xs) :
    ValueRecording c e := by
  obtain ⟨_,_,_,_,_,body,good,reg⟩ := Region.body ok
  obtain ⟨_,_,dest,run⟩ := Same.seqRun hit good body
  exact Same.recorded .seq reg dest run hit

namespace Tuple
private theorem visits {d vs} {ws : List (Option Check.Ty)}
    (run : ((xs.zip ws).mapM fun p => Check.exprAt d p.1 p.2).run b = .ok (vs,z))
    (len : xs.length = ws.length)
    (valid : Index.State (Index.extent b) b)
    (types : ∀ t ∈ ws, Index.Good (Index.extent b) t) : Order b xs z := by
  induction xs generalizing ws b vs with
  | nil => cases run; exact .nil
  | cons x xs ih =>
    cases ws with
    | nil => simp at len
    | cons w ws =>
      simp only [List.zip_cons_cons,List.mapM_cons] at run
      obtain ⟨v,_,first,rest⟩ := bindRun run
      obtain ⟨_,_,more,done⟩ := bindRun rest
      cases done
      have dest := types _ List.mem_cons_self
      obtain ⟨le,next,_⟩ := (Index.step d).exprAt _ _ dest (Index.Extent.refl _) valid first
      exact .cons first dest (ih more (Nat.succ.inj len) next fun t h =>
        Index.Bound.more le (types t (.tail _ h)))

end Tuple

theorem Tuple.order {d w v} (valid : Index.State (Index.extent b) b)
    (good : Index.Good (Index.extent b) w)
    (body : (Check.exprBodyAt (d+1) (.mk (.tuple xs) s) w).run b = .ok (v,z)) :
    Order b xs z := by
  rw [Check.exprBodyAt.eq_def] at body
  simp only [_root_.Surface.Expr.k] at body
  obtain ⟨_,_,run,done⟩ := bindRun body
  cases done
  refine Tuple.visits run ?_ valid ?_
  · split
    · split <;> simp_all only [List.length_map,beq_iff_eq]
    · simp
  · intro t h
    split at h
    · split at h
      · obtain ⟨ty,mem,rfl⟩ := List.mem_map.mp h
        exact Index.Good.some (Index.Good.tupleTy (Index.Good.unsome good) ty mem)
      · obtain ⟨_,_,rfl⟩ := List.mem_map.mp h; exact Index.Good.none
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp h; exact Index.Good.none

theorem tupleItem (ok : ValueRecording c (.mk (.tuple xs) s)) (hit : e ∈ xs) :
    ValueRecording c e := by
  obtain ⟨_,_,_,_,_,body,good,reg⟩ := Region.body ok
  exact Elements.recorded .tuple reg (.refl _) (Tuple.order reg.valid good body) hit

namespace Map
private abbrev Acc := Option Check.Ty × Option Check.Ty × List (V × V)
private def loop (d : Nat) (ps : List (Expr × Expr)) (acc : Acc) : Check.M Acc :=
  forIn ps acc fun (k,v) a => do
    let kv ← Check.exprAt d k a.1
    let vv ← Check.exprAt d v a.2.1
    pure (.yield (a.1.orElse (fun _ => some (Check.siblingTy kv.ty)),
      a.2.1.orElse (fun _ => some (Check.siblingTy vv.ty)),a.2.2 ++ [(kv,vv)]))

private theorem visits {d acc out} {ps : List (Expr × Expr)}
    (run : (loop d ps acc).run b = .ok (out,z))
    (valid : Index.State (Index.extent b) b)
    (key : Index.Good (Index.extent b) acc.1)
    (value : Index.Good (Index.extent b) acc.2.1) : Order b (entries ps) z := by
  induction ps generalizing b acc with
  | nil => cases run; exact .nil
  | cons pair ps ih =>
    obtain ⟨k,v⟩ := pair
    obtain ⟨kt,vt,vs⟩ := acc
    unfold loop at run
    rw [List.forIn_cons] at run
    obtain ⟨_,_,row,rest⟩ := bindRun run
    obtain ⟨kv,_,first,last⟩ := bindRun row
    obtain ⟨vv,_,second,done⟩ := bindRun last
    cases done
    obtain ⟨le,next,kg⟩ := (Index.step d).exprAt _ _ key (Index.Extent.refl _) valid first
    have dest := Index.Bound.more le value
    obtain ⟨more,after,vg⟩ := (Index.step d).exprAt _ _ dest (Index.Extent.refl _) next second
    refine .cons first key (.cons second dest (ih rest after ?_ ?_))
    · cases kt
      · exact Index.Good.some (Index.Good.siblingTy (Index.Bound.more more (Index.Good.val kg)))
      · exact Index.Bound.more more (Index.Bound.more le key)
    · cases vt
      · exact Index.Good.some (Index.Good.siblingTy (Index.Good.val vg))
      · exact Index.Bound.more more dest
end Map

theorem Map.order {d w v ps} (valid : Index.State (Index.extent b) b)
    (good : Index.Good (Index.extent b) w)
    (body : (Check.exprBodyAt (d+1) (.mk (.map ps) s) w).run b = .ok (v,z)) :
    Order b (entries ps) z := by
  rw [Check.exprBodyAt.eq_def] at body
  simp only [_root_.Surface.Expr.k] at body
  obtain ⟨_,_,run,done⟩ := bindRun body
  let wants := match w with
    | some (.map k v) => (some k,some v)
    | _ => (none,none)
  have types : Index.Good (Index.extent b) wants.1 ∧ Index.Good (Index.extent b) wants.2 := by
    unfold wants
    split
    · have both := Index.Good.mapTy (Index.Good.unsome good)
      exact ⟨Index.Good.some both.1,Index.Good.some both.2⟩
    · exact ⟨Index.Good.none,Index.Good.none⟩
  have order := Map.visits (d := d) (ps := ps) (acc := (wants.1,wants.2,[]))
    run valid types.1 types.2
  split at done
  · cases done; exact order
  · split at done
    · cases done; exact order
    · contradiction

theorem mapItem {ps} (ok : ValueRecording c (.mk (.map ps) s)) (hit : e ∈ entries ps) :
    ValueRecording c e := by
  obtain ⟨_,_,_,_,_,body,good,reg⟩ := Region.body ok
  exact Elements.recorded .map reg (.refl _) (Map.order reg.valid good body) hit

/-- Context search can change which element runs first, but it cannot
supply a type write before that element. -/
theorem Same.Search.unchanged (path : Same.Search b a) : a = b := by
  induction path with
  | nil => rfl
  | cons read _ ih => exact ih.trans (BodyExpr.contextState read)

theorem Same.order {d want result} (valid : Index.State (Index.extent b) b)
    (dest : Index.Good (Index.extent b) want)
    (run : (Check.sameTypeAt d xs want).run b = .ok (result,z)) :
    ∃ ys, xs.Perm ys ∧ Order b ys z := by
  obtain ⟨_,ys,pre,perm,order⟩ := Same.ordered valid dest run
  cases pre.unchanged
  exact ⟨ys,perm,order⟩

/-- All literal forms share a visit order, including an empty literal
accepted at a supplied type. A map alternates keys and values. -/
theorem Elements.order {d w v} (form : Elements kind xs)
    (valid : Index.State (Index.extent b) b) (good : Index.Good (Index.extent b) w)
    (body : (Check.exprBodyAt (d+1) (.mk kind s) w).run b = .ok (v,z)) :
    ∃ ys, xs.Perm ys ∧ Order b ys z := by
  cases form with
  | tuple => exact ⟨_,.refl _,Tuple.order valid good body⟩
  | map => exact ⟨_,.refl _,Map.order valid good body⟩
  | set | seq =>
    cases xs with
    | nil =>
      rw [Check.exprBodyAt.eq_def] at body
      simp only [Expr.k,List.isEmpty_nil,↓reduceIte] at body
      split at body <;> first | contradiction | cases body; exact ⟨[],.refl _,.nil⟩
    | cons x xs =>
      obtain ⟨_,_,dest,run⟩ := by
        first
        | exact Same.setRun List.mem_cons_self good body
        | exact Same.seqRun List.mem_cons_self good body
      exact Same.order valid dest run

end Operand

namespace CollectionLiteral
variable {a : CollectionLiteral} {s : Span} {c : BodyLimits.ScanCx}
  {i k n j : Nat} {child leaf : Child} {p : BodyLimits.Problem}

/-- Identify the actual child selected by the scanner, including which
column of a map row was visited. Tuple entries skip the expected-type step. -/
theorem Entry.position (entry : Entry c n a child)
    (path : ChildPath k child j leaf) (gap : Frontier p j leaf) :
    ∃ xs x f, Operand.Elements a.kind xs ∧ x ∈ xs ∧ ChildPath k (.job c f (.value x)) j leaf := by
  cases entry with
  | @item x idx shape xs hit =>
    have mem : x ∈ xs := (List.mem_zipIdx hit).2.2.symm ▸ List.getElem_mem _
    cases shape with
    | tuple => exact ⟨_,_,_,.tuple,mem,path⟩
    | seq =>
      obtain ⟨_,rest⟩ := Operand.expected path gap
      exact ⟨_,_,_,.seq,mem,rest⟩
    | set =>
      obtain ⟨_,rest⟩ := Operand.expected path gap
      exact ⟨_,_,_,.set,mem,rest⟩
  | key hit | value hit =>
    have mem := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hit)
    obtain ⟨_,rest⟩ := Operand.expected path gap
    refine ⟨_,_,_,.map,?_,rest⟩
    exact List.mem_flatMap.mpr ⟨_,mem,by simp⟩

theorem itemRecording (ok : ValueRecording c (.mk a.kind s)) (entry : Entry c n a child)
    (path : ChildPath k child j leaf) (gap : Frontier p j leaf) :
    ∃ e f, ValueRecording c e ∧ ChildPath k (.job c f (.value e)) j leaf := by
  obtain ⟨_,_,_,shape,mem,rest⟩ := entry.position path gap
  refine ⟨_,_,?_,rest⟩
  generalize a.kind = kind at shape ok
  cases shape with
  | tuple => exact Operand.tupleItem ok mem
  | seq => exact Operand.seqItem ok mem
  | set => exact Operand.setItem ok mem
  | map => exact Operand.mapItem ok mem

theorem fromEdge {kind} (literal : ∃ a : CollectionLiteral, kind = a.kind)
    (edge : ChildEdge i (.job c n (.value (.mk kind s))) k child) :
    i = k+1 ∧ ∃ a : CollectionLiteral, kind = a.kind ∧ Entry c (valueBudget c n s) a child := by
  cases edge with
  | entry item => exact ⟨rfl,_,rfl,item⟩
  | branch form | operand form | compound form | path form =>
    obtain ⟨a,rfl⟩ := literal
    cases a with
    | values shape => cases shape <;> cases form
    | pairs => cases form
  | member | record =>
    obtain ⟨a,eq⟩ := literal
    cases a with
    | values shape => cases shape <;> contradiction
    | pairs => contradiction

end CollectionLiteral

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
