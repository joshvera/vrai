import Pipeline.Surface.Tr.Whole.Records.BodyQuantLiterals
import Pipeline.Surface.Tr.Whole.Records.BodyNestedValue

/-! F0019, #440. Isolate literal operands at their checked
positions, including the preliminary visit of a set pivot. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyQuant
open _root_.Surface
open _root_.Surface.Check (St V)
open BodyHistory.Slots BodyLimits.Occurrence

variable {n d : Nat} {x y : SExpr} {sp : Span}
  {pre rest pairs : List (SExpr × SExpr)}

local notation "walk" => BodyLimits.Occurrence.visit

def entrySites (n : Nat) (p : SExpr × SExpr) : Collect := do
  walk n (.expr p.1)
  walk n (.expr p.2)

private theorem entryCons {p : SExpr × SExpr} :
    (p :: pairs).forM (entrySites n) =
      (entrySites n p >>= fun _ => pairs.forM (entrySites n)) := rfl

private theorem mapSites (pairs : List (SExpr × SExpr)) :
    walk (n+1) (.expr (.mk (.map pairs) sp)) =
      (do add .expression sp; pairs.forM (entrySites n)) := by
  rw [BodyLimits.Occurrence.visit]
  dsimp only
  congr 1
  funext _
  induction pairs with
  | nil => rfl
  | cons p ps ih =>
    rw [List.forIn_cons,entryCons]
    simp only [entrySites,bind_assoc,pure_bind] at ih ⊢
    rw [ih]

private theorem growsEntries : Grows sp (pairs.forM (entrySites n)) :=
  growsList fun _ => Grows.seq growsVisit growsVisit

private theorem splitEntries :
    (pre ++ (x,y)::rest).forM (entrySites n) =
      (do pre.forM (entrySites n)
          walk n (.expr x)
          walk n (.expr y)
          rest.forM (entrySites n)) := by
  induction pre with
  | nil => simp [entrySites,bind_assoc]
  | cons p ps ih => simp only [List.cons_append,entryCons,ih,bind_assoc]

private theorem goodEntries {k : Focus}
    (apart : Apart k.key.span (pairs.forM (entrySites n))) : Good k pairs := by
  intro pair mem
  have one := apart.each (fun _ => Grows.seq growsVisit growsVisit) pair mem
  obtain ⟨left,right⟩ := one.seq growsVisit growsVisit
  exact ⟨child.expr fun _ => left,child.expr fun _ => right⟩

private theorem entryCostAt {pos : Span} (key : Bool)
    (paid : ∀ j, Cost pos (walk j (.expr (if key then x else y))) 1) :
    Cost pos (walk n (.expr (.mk (.map (pre ++ (x,y)::rest)) sp))) 1 := by
  cases n with
  | zero => intro a b h; contradiction
  | succ n =>
    rw [mapSites,splitEntries]
    apply Cost.seq (i := 0) (j := 1) growsAdd
    apply Cost.seq (i := 0) (j := 1) growsEntries
    cases key with
    | true => exact Cost.seq (paid n) (Grows.seq growsVisit growsEntries)
    | false => exact Cost.seq growsVisit (Cost.seq (paid n) growsEntries)

/-- Work at the ordered checker prefix, so equal keys do not select
an arbitrary earlier entry. -/
theorem entryCost {e : SExpr} (side : e = x ∨ e = y) :
    Cost e.sp (walk n (.expr (.mk (.map (pre ++ (x,y)::rest)) sp))) 1 := by
  rcases side with rfl | rfl
  · exact entryCostAt true fun j => costRoot j _
  · exact entryCostAt false fun j => costRoot j _

private theorem entryRoomAt {k : Focus} (key : Bool)
    (paid : Cost k.key.span (walk n (.expr (if key then x else y))) 1)
    (room : Room k.key.span (walk (n+1) (.expr (.mk (.map (pre ++ (x,y)::rest)) sp))) 1) :
    Good k pre ∧ Good k rest ∧ k.clear sp ∧ Good k (if key then y else x) ∧
      Room k.key.span (walk n (.expr (if key then x else y))) 1 := by
  rw [mapSites,splitEntries] at room
  have selected : Cost k.key.span (do walk n (.expr x); walk n (.expr y); rest.forM (entrySites n)) 1 := by
    cases key with
    | true => exact Cost.seq paid (Grows.seq growsVisit growsEntries)
    | false => exact Cost.seq growsVisit (Cost.seq paid growsEntries)
  obtain ⟨outer,entries⟩ := room.split growsAdd (Cost.seq growsEntries selected)
  obtain ⟨prior,items⟩ := entries.split growsEntries selected
  have front := goodEntries (prior.none growsEntries)
  have clear : k.clear sp := fun _ => (outer.none growsAdd).add
  cases key with
  | true =>
    obtain ⟨node,tail⟩ := items.split paid (Grows.seq growsVisit growsEntries)
    obtain ⟨other,last⟩ := (tail.none (Grows.seq growsVisit growsEntries)).seq growsVisit growsEntries
    exact ⟨front,goodEntries last,clear,child.expr fun _ => other,node⟩
  | false =>
    obtain ⟨other,tail⟩ := items.split growsVisit (Cost.seq paid growsEntries)
    obtain ⟨node,last⟩ := tail.split paid growsEntries
    exact ⟨front,goodEntries (last.none growsEntries),clear,
      child.expr fun _ => other.none growsVisit,node⟩

theorem entryRoom {k : Focus} (key : Bool)
    (same : k.key.span = (if key then x else y).sp)
    (room : Room k.key.span (walk (n+1) (.expr (.mk (.map (pre ++ (x,y)::rest)) sp))) 1) :
    Good k pre ∧ Good k rest ∧ k.clear sp ∧ Good k (if key then y else x) ∧
      Room k.key.span (walk n (.expr (if key then x else y))) 1 := by
  apply entryRoomAt key _ room
  rw [same]
  exact costRoot _ _

variable {k : Focus} {b s m u z : St} {a h r : PairHistory} {v t : V}

private theorem afterPairs (good : Good k pairs) (start : State k b)
    (run : (pairLoop d pairs a).run b = .ok (r,z)) :
    State k z ∧ z.record = b.record := by
  induction pairs generalizing a b with
  | nil => cases run; exact ⟨start,rfl⟩
  | cons p ps ih =>
    obtain ⟨x,y⟩ := p
    obtain ⟨_,_,_,_,_,_,empty,left,right,last⟩ :=
      pairVisit (x := x) (y := y) [] ps run
    cases empty
    obtain ⟨kx,ky⟩ := good (x,y) (by simp)
    have mid := ((step d).exprAt _ _ kx start left).1
    obtain ⟨final,flag⟩ := ih (fun p mem => good p (List.mem_cons_of_mem _ mem))
      ((step d).exprAt _ _ ky mid right).1 last
    have lhs := (((BodyHistory.Pass.step d).exprAt _ _).run (b := true) left).record
    have rhs := (((BodyHistory.Pass.step d).exprAt _ _).run (b := true) right).record
    exact ⟨final,flag.trans (rhs.trans lhs)⟩

private theorem entrySnapshotAt {mode : Mode} {e : SExpr} {post : St} (key : Bool)
    (prior : (pairLoop d pre a).run b = .ok (h,s))
    (left : (Check.exprAt d x h.1).run s = .ok (v,m))
    (right : (Check.exprAt d y h.2.1).run m = .ok (t,u))
    (last : (pairLoop d rest (advancePair h v t)).run u = .ok (r,z))
    (site : BodyLayout.InsideValue (if key then s else m) (if key then m else u)
      (if key then x else y) e post)
    (active : b.record = true) :
    let k := focus mode e.sp
    State k b → Room e.sp (walk (n+1) (.expr (.mk (.map (pre ++ (x,y)::rest)) sp))) 1 →
    State (save k post) z ∧ Recorded k e post ∧ (save k post).clear sp := by
  intro k start room
  obtain ⟨front,_,_,earlier,_⟩ := entryRoomAt (k := k) key (site.cost n) room
  obtain ⟨_,back,clear,other,node⟩ := entryRoomAt (k := save k post) key (site.cost n) room
  obtain ⟨before,flag⟩ := afterPairs front start prior
  cases key with
  | true =>
    obtain ⟨saved,recorded⟩ := site.protect before (flag.trans active) node
    have checked := ((step d).exprAt _ _ other saved right).1
    exact ⟨(afterPairs back checked last).1,recorded,clear⟩
  | false =>
    have checked := ((step d).exprAt _ _ earlier before left).1
    have on := (((BodyHistory.Pass.step d).exprAt _ _).run (b := true) left).record
    obtain ⟨saved,recorded⟩ := site.protect checked (on.trans (flag.trans active)) node
    exact ⟨(afterPairs back saved last).1,recorded,clear⟩

/-- A key is protected through the value of its own pair and through
later pairs. A value is protected from the end of its own check.
Both start at the actual checker prefix. -/
theorem entrySnapshot {mode : Mode} (key : Bool)
    (prior : (pairLoop d pre a).run b = .ok (h,s))
    (left : (Check.exprAt d x h.1).run s = .ok (v,m))
    (right : (Check.exprAt d y h.2.1).run m = .ok (t,u))
    (last : (pairLoop d rest (advancePair h v t)).run u = .ok (r,z))
    (active : b.record = true) :
    let e := if key then x else y
    let post := if key then m else u
    let k := focus mode e.sp
    State k b → Room e.sp (walk (n+1) (.expr (.mk (.map (pre ++ (x,y)::rest)) sp))) 1 →
    State (save k post) z ∧ Recorded k e post ∧ (save k post).clear sp := by
  cases key with
  | true => exact entrySnapshotAt true prior left right last (.here left) active
  | false => exact entrySnapshotAt false prior left right last (.here right) active

/-- Transport an arbitrary descendant of a key or value through
the remaining entries and the map wrappers. The inner visit starts
and ends at the checker states of this exact operand. -/
theorem mapEntryInside {e : SExpr} {post : St} {w : Option Check.Ty} {out : St} {raw result : V}
    (key : Bool)
    (visit : BodyExpr.Trace (d+1) b (.mk (.map (pre ++ (x,y)::rest)) sp) w raw z result out)
    (prior : (pairLoop d pre (firstPair w)).run b = .ok (h,s))
    (left : (Check.exprAt d x h.1).run s = .ok (v,m))
    (right : (Check.exprAt d y h.2.1).run m = .ok (t,u))
    (last : (pairLoop d rest (advancePair h v t)).run u = .ok (r,z))
    (site : BodyLayout.InsideValue (if key then s else m) (if key then m else u)
      (if key then x else y) e post) :
    BodyLayout.InsideValue b out (.mk (.map (pre ++ (x,y)::rest)) sp) e post := by
  obtain ⟨_,_,_,full⟩ := visit.continuation
  obtain ⟨_,_,checked,exit⟩ := BodyLayout.expressionInterval full
  rw [visit.body] at checked
  cases checked
  have tail := ((pairsSafe _ _ _).progress (b := true) last).during.trans exit
  refine ⟨site.later.trans ?_,fun _ => entryCostAt key site.cost,?_⟩
  · cases key with
    | false => exact tail
    | true => exact (((BodyHistory.Pass.step d).exprAt _ _).progress (b := true) right).during.trans tail
  intro mode n k start active room
  cases n with
  | zero => obtain ⟨_,_,bad,_⟩ := room; contradiction
  | succ n =>
    obtain ⟨saved,recorded,clear⟩ := entrySnapshotAt key prior left right last site active start room
    obtain ⟨_,inner,meet,_⟩ := visit.continuation
    have next := BodyLayout.MatchSlot.wrapInner inner visit.body saved clear
    exact ⟨(Safe.expectedV _ _ _ clear next meet).1,recorded⟩

/-- Carry the chosen write past the outer map's own recording and
expected-value check. The enclosing map may itself be coerced. -/
theorem mapEntrySnapshot {mode : Mode} {w : Option Check.Ty} {out : St} {raw result : V}
    (key : Bool)
    (visit : BodyExpr.Trace (d+1) b (.mk (.map (pre ++ (x,y)::rest)) sp) w raw z result out)
    (prior : (pairLoop d pre (firstPair w)).run b = .ok (h,s))
    (left : (Check.exprAt d x h.1).run s = .ok (v,m))
    (right : (Check.exprAt d y h.2.1).run m = .ok (t,u))
    (last : (pairLoop d rest (advancePair h v t)).run u = .ok (r,z))
    (active : b.record = true) :
    let e := if key then x else y
    let post := if key then m else u
    let k := focus mode e.sp
    State k b → Room e.sp (walk n (.expr (.mk (.map (pre ++ (x,y)::rest)) sp))) 1 →
    State (save k post) out ∧ Recorded k e post := by
  intro e post k start room
  cases key with
  | true => exact (mapEntryInside true visit prior left right last (.here left)).protect start active room
  | false => exact (mapEntryInside false visit prior left right last (.here right)).protect start active room

section SetElements

variable {xs : List SExpr} {i : Nat}

private def elementSites (n : Nat) (x : SExpr) : Collect := walk n (.expr x)

private theorem setSites :
    walk (n+1) (.expr (.mk (.set xs) sp)) = (do add .expression sp; xs.forM (elementSites n)) := by
  rw [BodyLimits.Occurrence.visit]
  rfl

private theorem indexCost {pos : Span} (hit : xs[i]? = some x)
    (paid : Cost pos (walk n (.expr x)) 1) :
    Cost pos (xs.forM (elementSites n)) 1 := by
  induction xs generalizing i with
  | nil => contradiction
  | cons y ys ih =>
    change Cost pos (walk n (.expr y) >>= fun _ => ys.forM (elementSites n)) 1
    cases i with
    | zero =>
      cases hit
      exact Cost.seq paid (growsList fun _ => growsVisit)
    | succ i => exact Cost.seq growsVisit (ih hit)

private theorem elementCostAt {pos : Span} (hit : xs[i]? = some x)
    (paid : ∀ j, Cost pos (walk j (.expr x)) 1) :
    Cost pos (walk n (.expr (.mk (.set xs) sp))) 1 := by
  cases n with
  | zero => intro a b h; contradiction
  | succ n =>
    rw [setSites]
    exact Cost.seq growsAdd (indexCost hit (paid n))

theorem elementCost (hit : xs[i]? = some x) :
    Cost x.sp (walk n (.expr (.mk (.set xs) sp))) 1 :=
  elementCostAt hit fun j => costRoot j _

private theorem otherElements (hit : xs[i]? = some x)
    (paid : Cost k.key.span (walk n (.expr x)) 1)
    (room : Room k.key.span (xs.forM (elementSites n)) 1) :
    ∀ j, j < xs.length → j ≠ i → Good k xs[j]! := by
  induction xs generalizing i with
  | nil => contradiction
  | cons y ys ih =>
    change Room k.key.span (walk n (.expr y) >>= fun _ => ys.forM (elementSites n)) 1 at room
    have grows : Grows k.key.span (ys.forM (elementSites n)) := growsList fun _ => growsVisit
    cases i with
    | zero =>
      cases hit
      have clear := (room.split paid grows).2.none grows
      intro j lt ne
      cases j with
      | zero => contradiction
      | succ j =>
        rw [getElem!_pos (x :: ys) (j+1) lt,List.getElem_cons_succ]
        exact child.expr fun _ => clear.each (fun _ => growsVisit) _ (List.getElem_mem _)
    | succ i =>
      have cost : Cost k.key.span (ys.forM (elementSites n)) 1 := by
        exact indexCost (i := i) (xs := ys) hit paid
      obtain ⟨head,rest⟩ := room.split growsVisit cost
      intro j lt ne
      cases j with
      | zero =>
        rw [getElem!_pos (y :: ys) 0 lt,List.getElem_cons_zero]
        exact child.expr fun _ => head.none growsVisit
      | succ j =>
        have small : j < ys.length := Nat.lt_of_succ_lt_succ lt
        have good := ih (i := i) hit rest j small (by omega)
        simpa only [getElem!_pos (y :: ys) (j+1) lt,List.getElem_cons_succ,getElem!_pos ys j small] using good

private theorem elementRoomAt (hit : xs[i]? = some x)
    (paid : Cost k.key.span (walk n (.expr x)) 1)
    (room : Room k.key.span (walk (n+1) (.expr (.mk (.set xs) sp))) 1) :
    k.clear sp ∧ Room k.key.span (walk n (.expr x)) 1 ∧
      ∀ j, j < xs.length → j ≠ i → Good k xs[j]! := by
  rw [setSites] at room
  have cost : Cost k.key.span (xs.forM (elementSites n)) 1 := indexCost hit paid
  obtain ⟨outer,items⟩ := room.split growsAdd cost
  exact ⟨fun _ => (outer.none growsAdd).add,
    items.each (fun _ => growsVisit) _ (List.mem_of_getElem? hit),
    otherElements hit paid items⟩

/-- A set occurrence pays for the selected index once. Every
different index is disjoint even if the checker visits it first. -/
theorem elementRoom (hit : xs[i]? = some x) (same : k.key.span = x.sp)
    (room : Room k.key.span (walk (n+1) (.expr (.mk (.set xs) sp))) 1) :
    k.clear sp ∧ Room k.key.span (walk n (.expr x)) 1 ∧
      ∀ j, j < xs.length → j ≠ i → Good k xs[j]! := by
  apply elementRoomAt hit _ room
  rw [same]
  exact costRoot _ _

variable {p : Pivot} {is_ : List Nat} {seed final : SetHistory}

private theorem afterFind {found}
    (start : State k b) (run : (findPivot xs).run b = .ok (found,s)) :
    State k s ∧ s.record = b.record := by
  constructor
  · have safe : BodyHistory.Slots.Safe k (findPivot xs) := by
      apply findM (by intro _ _; trivial)
      intro j _
      apply seq (Safe.needsContext _)
      intro _ _
      exact ret trivial
    exact (safe start run).1
  · exact ((pivotSafe _).run (b := true) run).record

private theorem afterRead {want}
    (good : (∀ t, p ≠ some (i,t)) → Good k xs[i]!)
    (start : State k b) (read : (readElement d xs p i want).run b = .ok (v,s)) :
    State k s ∧ s.record = b.record := by
  have fresh (ok : Good k xs[i]!) (check : (Check.exprAt d xs[i]! want).run b = .ok (v,s)) :
      State k s ∧ s.record = b.record :=
    ⟨((step d).exprAt _ _ ok start check).1,
      (((BodyHistory.Pass.step d).exprAt _ _).run (b := true) check).record⟩
  rcases p with _ | ⟨j,q⟩
  · exact fresh (good (by simp)) read
  · by_cases eq : j = i
    · simp only [readElement,eq,beq_self_eq_true,↓reduceIte] at read
      cases read
      exact ⟨start,rfl⟩
    · exact fresh (good (by simp [eq])) (by simpa [readElement,eq] using read)

private theorem afterElements
    (good : ∀ j ∈ is_, (∀ t, p ≠ some (j,t)) → Good k xs[j]!)
    (start : State k b) (loop : (setLoop d xs p is_ seed).run b = .ok (final,z)) :
    State k z ∧ z.record = b.record := by
  induction is_ generalizing b seed with
  | nil => cases loop; exact ⟨start,rfl⟩
  | cons j js ih =>
    obtain ⟨v,u,read,rest⟩ := setCons.mp loop
    obtain ⟨mid,flag⟩ := afterRead (good j (by simp)) start read
    obtain ⟨saved,on⟩ := ih (fun t mem => good t (List.mem_cons_of_mem _ mem)) mid rest
    exact ⟨saved,on.trans flag⟩

private theorem afterSetStart {w : Option Check.Ty}
    (init : SetStart d xs b w p s)
    (other : ∀ j a, p = some (j,a) → j ≠ i)
    (good : ∀ j, j < xs.length → j ≠ i → Good k xs[j]!)
    (start : State k b) : State k s ∧ s.record = b.record := by
  cases init with
  | expected => exact ⟨start,rfl⟩
  | absent find => exact afterFind start find
  | found find check =>
    obtain ⟨before,flag⟩ := afterFind start find
    have safe := good _ (pivotInBounds find) (other _ _ rfl)
    exact ⟨((step d).exprAt _ _ safe before check).1,
      ((((BodyHistory.Pass.step d).exprAt _ _).run (b := true) check).record).trans flag⟩

private theorem withElementWrite {a : St} {target : Option Check.Ty}
    (check : ElementCheck d xs b s p i x a target v u) :
    ElementCheck d xs b s p i x a target v u
      (fun start want finish => (Check.exprAt d x want).run start = .ok (v,finish) ∧
        BodyLayout.InsideValue start finish x x (elementPost p i s u)) := by
  cases check with
  | reused pivot skip find read =>
    refine .reused pivot skip find ⟨read,?_⟩
    simp only [elementPost,pivot,Option.map_some,↓reduceIte]
    exact .here read
  | fresh diff read =>
    have ne : p.map Prod.fst ≠ some i := by
      intro same
      obtain ⟨⟨j,y⟩,found,rfl⟩ := Option.map_eq_some_iff.mp same
      exact diff j y found rfl
    refine .fresh diff ⟨read,?_⟩
    rw [elementPost,ite_eq_right ne]
    exact .here read

private theorem elementSnapshotAt {e : SExpr} {post : St} {mode : Mode} {w : Option Check.Ty} {a : St}
    {front back : List Nat} {pos : SetHistory}
    (hit : xs[i]? = some x)
    (init : SetStart d xs b w p s)
    (loop : (setLoop d xs p (List.range xs.length) (setSeed w p)).run s = .ok (final,z))
    (order : List.range xs.length = front ++ i::back)
    (prior : (setLoop d xs p front (setSeed w p)).run s = .ok (pos,a))
    (check : ElementCheck d xs b s p i x a pos.1 v u
      (fun start want finish => (Check.exprAt d x want).run start = .ok (v,finish) ∧
        BodyLayout.InsideValue start finish x e post))
    (last : (setLoop d xs p back (advanceSet pos v)).run u = .ok (final,z))
    (paid : ∀ j, Cost e.sp (walk j (.expr x)) 1)
    (active : b.record = true) :
    let k := focus mode e.sp
    State k b → Room e.sp (walk (n+1) (.expr (.mk (.set xs) sp))) 1 →
    State (save k post) z ∧ Recorded k e post ∧ (save k post).clear sp := by
  intro k start room
  obtain ⟨_,node,early⟩ := elementRoomAt (k := k) hit (paid n) room
  obtain ⟨clear,_,other⟩ := elementRoomAt (k := save k post) hit (paid n) room
  rw [← and_assoc]
  refine ⟨?_,clear⟩
  cases check with
  | reused pivot _ find read =>
    obtain ⟨before,on⟩ := afterFind start find
    obtain ⟨saved,recorded⟩ := read.2.protect before (on.trans active) node
    refine ⟨(afterElements ?_ saved loop).1,recorded⟩
    intro j mem fresh
    exact other j (List.mem_range.mp mem) (by rintro rfl; exact fresh v pivot)
  | fresh diff read =>
    obtain ⟨before,on⟩ := afterSetStart init diff early start
    have distinct := List.nodup_range (n := xs.length)
    rw [order,List.nodup_append,List.nodup_cons] at distinct
    have pre : ∀ j ∈ front, (∀ t, p ≠ some (j,t)) → Good k xs[j]! := by
      intro j mem _
      exact early j (List.mem_range.mp (by rw [order]; simp [mem]))
        (distinct.2.2 j mem i (by simp))
    obtain ⟨atIndex,flag⟩ := afterElements pre before prior
    obtain ⟨saved,recorded⟩ := read.2.protect atIndex (flag.trans (on.trans active)) node
    refine ⟨(afterElements ?_ saved last).1,recorded⟩
    intro j mem _
    exact other j (List.mem_range.mp (by rw [order]; simp [mem]))
      (by rintro rfl; exact distinct.2.1.1 mem)

/-- Protect the actual recording from the set checker. A pivot is
recorded by the preliminary check, before even the first iteration.
A fresh element uses the state following its own list prefix. -/
theorem elementSnapshot {mode : Mode} {w : Option Check.Ty} {a : St}
    {front back : List Nat} {pos : SetHistory}
    (hit : xs[i]? = some x)
    (init : SetStart d xs b w p s)
    (loop : (setLoop d xs p (List.range xs.length) (setSeed w p)).run s = .ok (final,z))
    (order : List.range xs.length = front ++ i::back)
    (prior : (setLoop d xs p front (setSeed w p)).run s = .ok (pos,a))
    (check : ElementCheck d xs b s p i x a pos.1 v u)
    (last : (setLoop d xs p back (advanceSet pos v)).run u = .ok (final,z))
    (active : b.record = true) :
    let post := elementPost p i s u
    let k := focus mode x.sp
    State k b → Room x.sp (walk (n+1) (.expr (.mk (.set xs) sp))) 1 →
    State (save k post) z ∧ Recorded k x post ∧ (save k post).clear sp := by
  intro post k start room
  exact elementSnapshotAt hit init loop order prior (withElementWrite check) last
    (fun j => costRoot j _) active start room

/-- Lift a descendant of the selected set element. Its interval
must be the preliminary pivot check or the actual fresh iteration. -/
theorem setDescendantInside {e : SExpr} {post : St} {w : Option Check.Ty} {a out : St} {raw result : V}
    {front back : List Nat} {pos : SetHistory}
    (visit : BodyExpr.Trace (d+2) b (.mk (.set xs) sp) w raw z result out)
    (hit : xs[i]? = some x)
    (init : SetStart d xs b (elementWant w) p s)
    (loop : (setLoop d xs p (List.range xs.length) (setSeed (elementWant w) p)).run s =
      .ok (final,z))
    (order : List.range xs.length = front ++ i::back)
    (prior : (setLoop d xs p front (setSeed (elementWant w) p)).run s = .ok (pos,a))
    (check : ElementCheck d xs b s p i x a pos.1 v u
      (fun start want finish => (Check.exprAt d x want).run start = .ok (v,finish) ∧
        BodyLayout.InsideValue start finish x e post))
    (last : (setLoop d xs p back (advanceSet pos v)).run u = .ok (final,z)) :
    BodyLayout.InsideValue b out (.mk (.set xs) sp) e post := by
  have paid : ∀ j, Cost e.sp (walk j (.expr x)) 1 := by
    cases check with
    | reused _ _ _ site | fresh _ site => exact site.2.cost
  obtain ⟨_,_,_,full⟩ := visit.continuation
  obtain ⟨_,_,checked,exit⟩ := BodyLayout.expressionInterval full
  rw [visit.body] at checked
  cases checked
  refine ⟨?_,fun _ => elementCostAt hit paid,?_⟩
  · apply BodyHistory.Pass.During.trans _ exit
    cases check with
    | reused _ _ _ site =>
      exact site.2.later.trans ((elementsSafe _ _ _ _ _).progress (b := true) loop).during
    | fresh _ site =>
      exact site.2.later.trans ((elementsSafe _ _ _ _ _).progress (b := true) last).during
  intro mode n k start active room
  cases n with
  | zero => obtain ⟨_,_,bad,_⟩ := room; contradiction
  | succ n =>
    obtain ⟨saved,recorded,clear⟩ :=
      elementSnapshotAt hit init loop order prior check last paid active start room
    obtain ⟨_,inner,meet,_⟩ := visit.continuation
    have next := BodyLayout.MatchSlot.wrapInner inner visit.body saved clear
    exact ⟨(Safe.expectedV _ _ _ clear next meet).1,recorded⟩

/-- The same inner-visit certificate used for a match scrutinee
also protects either sort of set element through the outer check. -/
theorem setElementInside {w : Option Check.Ty} {a out : St} {raw result : V}
    {front back : List Nat} {pos : SetHistory}
    (visit : BodyExpr.Trace (d+2) b (.mk (.set xs) sp) w raw z result out)
    (hit : xs[i]? = some x)
    (init : SetStart d xs b (elementWant w) p s)
    (loop : (setLoop d xs p (List.range xs.length) (setSeed (elementWant w) p)).run s =
      .ok (final,z))
    (order : List.range xs.length = front ++ i::back)
    (prior : (setLoop d xs p front (setSeed (elementWant w) p)).run s = .ok (pos,a))
    (check : ElementCheck d xs b s p i x a pos.1 v u)
    (last : (setLoop d xs p back (advanceSet pos v)).run u = .ok (final,z)) :
    BodyLayout.InsideValue b out (.mk (.set xs) sp) x (elementPost p i s u) :=
  setDescendantInside visit hit init loop order prior (withElementWrite check) last

end SetElements

section Trees
open TypedTLA

/-- The enclosing visit supplies all descendant writes in the scanner
context. The translation context may have additional entry bindings. -/
def WritesInside (cx : Cx) (b z : St) (x : SExpr) : Prop :=
  ∀ {e post}, BodyLayout.InsideValue b z x e post → BodyStmt.TypeWrite.Survives cx post e.sp

/-- Read a property of every literal occurrence from one completed
check. Each descent carries the actual child interval, including a
reused pivot and both sides of an entry in the map loop. -/
theorem LiteralTree.observe {p q : Span → Prop} {w : Option Check.Ty}
    (tree : LiteralTree p x)
    (run : (Check.exprAt d x w).run b = .ok (v,z))
    (read : ∀ {e post}, BodyLayout.InsideValue b z x e post → p e.sp → q e.sp) :
    LiteralTree q x := by
  induction tree generalizing d b w v z with
  | atom leaf h => exact .atom leaf (read (.here run) h)
  | @set xs pos h _ ih =>
    refine .set (read (.here run) h) ?_
    intro item mem
    obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨depth,_,_,_,visit⟩ := BodyExpr.traceExpr run
    cases depth with
    | zero => have bad := visit.body; rw [Check.exprBodyAt] at bad; contradiction
    | succ depth =>
      obtain ⟨_,_,same,_⟩ := nonemptySetRun (List.ne_nil_of_mem mem) visit.body
      cases depth with
      | zero => rw [Check.sameTypeAt] at same; contradiction
      | succ depth =>
        obtain ⟨_,_,_,init,loop,_⟩ := setLoopRun same
        obtain ⟨_,_,_,_,_,_,order,_,prior,elem,last⟩ := elementVisit hit init loop
        cases elem with
        | reused pivot skip find checked =>
          apply ih item mem checked
          intro e post site
          exact read (setDescendantInside visit hit init loop order prior
            (.reused pivot skip find ⟨checked,site⟩) last)
        | fresh diff checked =>
          apply ih item mem checked
          intro e post site
          exact read (setDescendantInside visit hit init loop order prior
            (.fresh diff ⟨checked,site⟩) last)
  | @map pairs pos h _ _ keys values =>
    have each : ∀ pair ∈ pairs, LiteralTree q pair.1 ∧ LiteralTree q pair.2 := by
      intro pair mem
      obtain ⟨key,value⟩ := pair
      obtain ⟨pre,rest,rfl⟩ := List.mem_iff_append.mp mem
      obtain ⟨depth,_,_,_,visit⟩ := BodyExpr.traceExpr run
      cases depth with
      | zero => have bad := visit.body; rw [Check.exprBodyAt] at bad; contradiction
      | succ depth =>
        obtain ⟨_,_,_,_,loop⟩ := mapPairsRun visit.body
        obtain ⟨_,_,_,_,_,_,prior,left,right,last⟩ := pairVisit pre rest loop
        constructor
        · exact keys _ mem left fun site =>
            read (mapEntryInside true visit prior left right last site)
        · exact values _ mem right fun site =>
            read (mapEntryInside false visit prior left right last site)
    exact .map (read (.here run) h) (fun pair mem => (each pair mem).1)
      (fun pair mem => (each pair mem).2)

private theorem operandRoom {l k : Nat} {cx : Cx} {w : Option Check.Ty} {τ : Ty}
    (op : LiteralOperand d l k cx b x w v z τ)
    (scan : BodyLimits.Scanned l cx (k-1) (.value x)) :
    ∃ i j h, d = i+3 ∧ l = j+1 ∧ k = h+2 := by
  obtain ⟨i,_,_,eq,visit⟩ := BodyExpr.traceExpr op.checked
  cases i with
  | zero =>
    have bad := visit.body
    rw [Check.exprBodyAt] at bad
    contradiction
  | succ i =>
    cases l with
    | zero => contradiction
    | succ j =>
      unfold BodyLimits.Scanned at scan
      have room := (BodyLimits.Failure.valueSite scan).2
      exact ⟨i,j,k-2,eq,rfl,by omega⟩

variable {cx c : Cx} {Φ : FnTyEnv} {Γ : TyEnv} {l : Nat} {w : Option Check.Ty}
  {raw : V} {mid st : St} {xs : List SExpr}

private abbrev TreeStep (cx : Cx) (Φ : FnTyEnv) (x : SExpr) : Prop :=
  ∀ {d : Nat} {b z : St} {v : V} {l k : Nat} {c : Cx} {w : Option Check.Ty} {τ : Ty} {Γ : TyEnv},
    LiteralOperand d l k cx b x w v z τ → BodyStmt.caller c = BodyStmt.caller cx →
      WritesInside cx b z x → ArgumentInput l k Φ Γ cx c τ x z

private theorem setTreeInputs (ih : ∀ x ∈ xs, TreeStep cx Φ x)
    (visit : BodyExpr.Trace (d+2) b (.mk (.set xs) sp) w raw mid v z)
    (scope : BodyStmt.caller c = BodyStmt.caller cx)
    (keep : WritesInside cx b z (.mk (.set xs) sp)) :
    SetChildren st d l n Φ Γ c b mid xs w raw True cx := by
  intro vs t σ p s r kind lay run init loop done
    i x pre rest h a val u hit order len prior elem last
  cases elem with
  | reused pivot skip find read =>
    simp only [elementPost,pivot,Option.map_some,↓reduceIte]
    apply ih x (List.mem_of_getElem? hit) read scope
    intro e post inside
    exact keep (setDescendantInside visit hit init loop order prior
      (.reused pivot skip find ⟨read.checked,inside⟩) last)
  | fresh diff read =>
    have ne : p.map Prod.fst ≠ some i := by
      intro same
      obtain ⟨⟨j,y⟩,found,rfl⟩ := Option.map_eq_some_iff.mp same
      exact diff j y found rfl
    rw [elementPost,ite_eq_right ne]
    apply ih x (List.mem_of_getElem? hit) read scope
    intro e post inside
    exact keep (setDescendantInside visit hit init loop order prior
      (.fresh diff ⟨read.checked,inside⟩) last)

private theorem mapTreeInputs (leftIH : ∀ p ∈ pairs, TreeStep cx Φ p.1)
    (rightIH : ∀ p ∈ pairs, TreeStep cx Φ p.2)
    (visit : BodyExpr.Trace (d+1) b (.mk (.map pairs) sp) w raw mid v z)
    (scope : BodyStmt.caller c = BodyStmt.caller cx)
    (keep : WritesInside cx b z (.mk (.map pairs) sp)) :
    MapChildren st d l n Φ Γ c b mid pairs w raw True cx := by
  intro a t σ ξ r kind kl vl loop i x y pre rest h s key m val u
    eq len prior left right last
  cases eq
  have lhs : WritesInside cx s m x := fun site =>
    keep (mapEntryInside true visit prior left.checked right.checked last site)
  have rhs : WritesInside cx m u y := fun site =>
    keep (mapEntryInside false visit prior left.checked right.checked last site)
  constructor
  · exact leftIH (x,y) (by simp) left scope lhs
  · intro acc translated _ _
    unfold EntryInput
    split <;> exact rightIH (x,y) (by simp) right scope rhs

/-- Translate any plain literal tree at the actual operand allowance.
Entry guards extend the translation environment only. Each recursive
step restricts the committed writes to the selected checker interval. -/
theorem LiteralTree.input {l k : Nat} {cx c : Cx} {w : Option Check.Ty} {τ : Ty}
    {Φ : FnTyEnv} {Γ : TyEnv}
    (tree : LiteralTree (fun pos => cx.wantAtRec cx.unit pos = none) x)
    (op : LiteralOperand d l k cx b x w v z τ)
    (scope : BodyStmt.caller c = BodyStmt.caller cx)
    (keep : WritesInside cx b z x) :
    ArgumentInput l k Φ Γ cx c τ x z := by
  induction tree generalizing d l k b w v z τ Γ c with
  | atom leaf plain =>
    refine ⟨fun _ _ => keep (.here op.checked),fun _ recur => False.elim (recur leaf ?_)⟩
    change (BodyStmt.caller c).wantAtRec (BodyStmt.caller c).unit _ = none
    rw [scope]
    exact plain
  | set plain items ih =>
    have saved := keep (.here op.checked)
    refine ⟨fun _ _ => saved,fun _ _ scan => ?_⟩
    obtain ⟨d,l,k,rfl,rfl,rfl⟩ := operandRoom op scan
    apply op.setChild scope plain saved
    intro raw mid visit j eq _
    subst d
    exact setTreeInputs ih visit scope keep
  | map plain keys values leftIH rightIH =>
    have saved := keep (.here op.checked)
    refine ⟨fun _ _ => saved,fun _ _ scan => ?_⟩
    obtain ⟨d,l,k,rfl,rfl,rfl⟩ := operandRoom op scan
    apply op.mapChild scope plain saved
    intro raw mid visit
    exact mapTreeInputs leftIH rightIH visit scope keep

/-- A value domain can be translated under the recursive sum
function. Its scanner and recording owner stay at the parent. -/
theorem LiteralTree.setInputsIn (tree : LiteralTree (fun pos => cx.wantAtRec cx.unit pos = none)
      (.mk (.set xs) sp))
    (visit : BodyExpr.Trace (d+2) b (.mk (.set xs) sp) w raw mid v z)
    (scope : BodyStmt.caller c = BodyStmt.caller cx)
    (keep : WritesInside cx b z (.mk (.set xs) sp)) :
    SetChildren st d l n Φ Γ c b mid xs w raw True cx := by
  cases tree with
  | atom leaf _ => cases leaf
  | set _ items => exact setTreeInputs (fun x mem => (items x mem).input) visit scope keep

theorem LiteralTree.setInputs (tree : LiteralTree (fun pos => cx.wantAtRec cx.unit pos = none)
      (.mk (.set xs) sp))
    (visit : BodyExpr.Trace (d+2) b (.mk (.set xs) sp) w raw mid v z)
    (keep : WritesInside cx b z (.mk (.set xs) sp)) :
    SetChildren st d l n Φ Γ cx b mid xs w raw := by
  exact tree.setInputsIn visit rfl keep

/-- Supply both actual entry branches without operand translation
or per-entry survival hypotheses. -/
theorem LiteralTree.mapInputs (tree : LiteralTree (fun pos => cx.wantAtRec cx.unit pos = none)
      (.mk (.map pairs) sp))
    (visit : BodyExpr.Trace (d+1) b (.mk (.map pairs) sp) w raw mid v z)
    (keep : WritesInside cx b z (.mk (.map pairs) sp)) :
    MapChildren st d l n Φ Γ cx b mid pairs w raw := by
  cases tree with
  | atom leaf _ => cases leaf
  | map _ keys values =>
    exact mapTreeInputs (fun p mem => (keys p mem).input)
      (fun p mem => (values p mem).input) visit rfl keep

/-- A literal tree visited as a value uses the scanner's own budget.
The checker trace and protected writes suffice even when this is a
child with no separate statement path. -/
theorem LiteralTree.ready {τ : Ty}
    (tree : LiteralTree (fun pos => cx.wantAtRec cx.unit pos = none) x)
    (checked : (Check.exprAt d x w).run b = .ok (v,z))
    (record : b.record = true)
    (layout : Front.lay cx.st Front.layDepth v.ty = some τ)
    (keep : WritesInside cx b z x)
    (scan : BodyLimits.Scanned l cx n (.value x)) :
    BodyExpr.Ready n Φ Γ cx x τ := by
  obtain ⟨i,raw,mid,_,visit⟩ := BodyExpr.traceExpr checked
  cases i
  · have bad := visit.body
    rw [Check.exprBodyAt] at bad
    contradiction
  cases l
  · contradiction
  cases n
  · unfold BodyLimits.Scanned at scan
    have room := (BodyLimits.Failure.valueSite scan).2
    omega
  obtain ⟨t,hit,ok,_⟩ := BodyStmt.TypeWrite.agreement checked record (keep (.here checked))
  have same := (BodyExpr.compatibleLayout ok).trans layout
  have read : cx.tyAt x.sp = .ok τ := by
    simp only [Cx.tyAt,Cx.checkTy,hit,pure,Except.pure,Bind.bind,Except.bind,Cx.lay,same]
  have shape := tree
  cases shape with
  | atom leaf plain =>
    apply BodyExpr.readyOfValue (by cases leaf <;> rintro ⟨_,h⟩ <;> contradiction)
    have actual := visit.intrinsicLayout.trans layout
    have body := visit.body
    cases leaf with
    | boolean =>
      rw [Check.exprBodyAt.eq_def] at body
      simp only [_root_.Surface.Expr.k] at body
      cases body
      obtain rfl := Option.some.inj (show some Ty.bool = some τ from actual)
      exact ⟨_,BodyExpr.boolValue _ plain⟩
    | integer =>
      rename_i i pos
      refine BodyExpr.integerTerm body actual ?_ plain ?_
      · unfold BodyExpr.NumericRead
        erw [hit]
        exact same
      · unfold BodyLimits.Scanned at scan
        obtain ⟨_,_,rest⟩ := BodyLimits.splitRun scan
        obtain ⟨_,_,check⟩ := BodyLimits.splitRun rest
        change BodyLimits.literalCheck cx pos (.int i) = .ok () at check
        cases h : BodyLimits.validLiteral cx pos (.int i)
        · rw [BodyLimits.literalCheck,h] at check
          contradiction
        · rfl
  | set plain _ =>
    apply setAtTrace rfl visit record rfl layout plain read scan
    intro j eq _
    cases eq
    exact tree.setInputs visit keep
  | map plain _ _ =>
    exact mapAtTrace rfl visit record rfl layout plain read scan (tree.mapInputs visit keep)

end Trees

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyQuant
