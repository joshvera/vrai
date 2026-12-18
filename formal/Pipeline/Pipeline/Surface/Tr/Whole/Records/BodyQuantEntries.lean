import Pipeline.Surface.Tr.Whole.Records.BodyQuantLiterals

/-! F0019, #440. Isolate the key and value writes at the entry
selected by a map literal's checked prefix. -/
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

/-- Work at the ordered checker prefix, so equal keys do not select
an arbitrary earlier entry. -/
theorem entryCost {e : SExpr} (side : e = x ∨ e = y) :
    Cost e.sp (walk n (.expr (.mk (.map (pre ++ (x,y)::rest)) sp))) 1 := by
  cases n with
  | zero => intro a b h; contradiction
  | succ n =>
    rw [mapSites,splitEntries]
    apply Cost.seq (i := 0) (j := 1) growsAdd
    apply Cost.seq (i := 0) (j := 1) growsEntries
    rcases side with rfl | rfl
    · exact Cost.seq (costRoot _ _) (Grows.seq growsVisit growsEntries)
    · exact Cost.seq growsVisit (Cost.seq (costRoot _ _) growsEntries)

theorem entryRoom {k : Focus} (key : Bool)
    (same : k.key.span = (if key then x else y).sp)
    (room : Room k.key.span (walk (n+1) (.expr (.mk (.map (pre ++ (x,y)::rest)) sp))) 1) :
    Good k pre ∧ Good k rest ∧ k.clear sp ∧ Good k (if key then y else x) ∧
      Room k.key.span (walk n (.expr (if key then x else y))) 1 := by
  rw [mapSites,splitEntries] at room
  have selected : Cost k.key.span (do walk n (.expr x); walk n (.expr y); rest.forM (entrySites n)) 1 := by
    rw [same]
    cases key with
    | true => exact Cost.seq (costRoot _ _) (Grows.seq growsVisit growsEntries)
    | false => exact Cost.seq growsVisit (Cost.seq (costRoot _ _) growsEntries)
  obtain ⟨outer,entries⟩ := room.split growsAdd (Cost.seq growsEntries selected)
  obtain ⟨prior,items⟩ := entries.split growsEntries selected
  have front := goodEntries (prior.none growsEntries)
  have clear : k.clear sp := fun _ => (outer.none growsAdd).add
  cases key with
  | true =>
    have cost : Cost k.key.span (walk n (.expr x)) 1 := by rw [same]; exact costRoot _ _
    obtain ⟨node,tail⟩ := items.split cost (Grows.seq growsVisit growsEntries)
    obtain ⟨other,last⟩ := (tail.none (Grows.seq growsVisit growsEntries)).seq growsVisit growsEntries
    exact ⟨front,goodEntries last,clear,child.expr fun _ => other,node⟩
  | false =>
    have cost : Cost k.key.span (walk n (.expr y)) 1 := by rw [same]; exact costRoot _ _
    obtain ⟨other,tail⟩ := items.split growsVisit (Cost.seq cost growsEntries)
    obtain ⟨node,last⟩ := tail.split cost growsEntries
    exact ⟨front,goodEntries (last.none growsEntries),clear,
      child.expr fun _ => other.none growsVisit,node⟩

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
  intro e post k start room
  have front := (entryRoom (k := k) key rfl room).1
  obtain ⟨_,back,clear,other,node⟩ := entryRoom (k := save k post) key rfl room
  obtain ⟨before,flag⟩ := afterPairs front start prior
  cases key with
  | true =>
    have recorded := snapshot before (flag.trans active) node left
    have checked := ((step d).exprAt _ _ other recorded.atNode right).1
    exact ⟨(afterPairs back checked last).1,recorded,clear⟩
  | false =>
    have earlier := (entryRoom (k := k) false rfl room).2.2.2.1
    have checked := ((step d).exprAt _ _ earlier before left).1
    have on := (((BodyHistory.Pass.step d).exprAt _ _).run (b := true) left).record
    have recorded := snapshot checked (on.trans (flag.trans active)) node right
    exact ⟨(afterPairs back recorded.atNode last).1,recorded,clear⟩

private theorem afterBody {α} [Support α] {f : Check.M V} {g : V → Check.M α} {i}
    (run : (f >>= g).run b = .ok (i,z)) (first : f.run b = .ok (v,u))
    (saved : State k u) (later : BodyHistory.Slots.Safe k (g v)) : State k z := by
  obtain ⟨_,_,hit,last⟩ := BodyHistory.bindRun run
  rw [first] at hit
  cases hit
  exact (later saved last).1

set_option maxHeartbeats 1800000 in
private theorem afterInner {e : SExpr} {w : Option Check.Ty}
    (run : (Check.exprInnerAt (d+1) e w).run b = .ok (v,z))
    (body : (Check.exprBodyAt d e w).run b = .ok (v,u))
    (saved : State k u) (clear : k.clear e.sp) : State k z := by
  have _ih := step d
  rw [Check.exprInnerAt.eq_def] at run
  refine afterBody run body saved ?_
  checker_slots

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
  cases n with
  | zero => obtain ⟨_,_,bad,_⟩ := room; contradiction
  | succ n =>
    obtain ⟨saved,recorded,clear⟩ := entrySnapshot key prior left right last active start room
    obtain ⟨_,inner,meet,_⟩ := visit.continuation
    have next := afterInner inner visit.body saved clear
    exact ⟨(Safe.expectedV _ _ _ clear next meet).1,recorded⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyQuant
