import Pipeline.Surface.Tr.Whole.Records.BodySlotInside
import Pipeline.Surface.Tr.Whole.Records.BodyStmtLogChain

/-! F0019, #440. If an ordinary call writes a resolution, the final
lookup must still use the ordinary table. Prove absence of a specialized
shadow using the actual visit order and the selected declaration. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Log
open _root_.Surface
open _root_.Surface.Check (St)
open BodyHistory BodyHistory.Slots BodyLimits.Occurrence

variable {st : St} {g : Graph} {m : String} {w : BodyHistory.History g m st}
  {rs : BodyLimits.RequestRoots st} {v u : Visit} {q r : BodyHistory.Block}

private theorem position {i} (pos : w.visits[i]? = some v) (hit : blockAt v = some q) :
    At w i q := by
  obtain ⟨_,sig,_,_,h⟩ := checkedAt w pos
  cases sig with
  | none => rw [hit] at h; contradiction
  | some sig =>
    obtain ⟨p,atP,_⟩ := h
    have atQ : w.visits[i]?.bind blockAt = some q := by rw [pos]; exact hit
    exact Option.some.inj (atP.position.symm.trans atQ) ▸ atP

private theorem paidOnce {a : Target} {xs : List Visit} (bound : a.total xs ≤ 1)
    (hv : v ∈ xs) (hu : u ∈ xs) (first : a.charge v.job = 1) (last : a.charge u.job = 1) :
    v = u := by
  obtain ⟨front,back,rfl⟩ := List.append_of_mem hv
  change a.total (front ++ ([v] ++ back)) ≤ 1 at bound
  rw [Target.add,Target.add,Target.single,first] at bound
  have zero {ys : List Visit} (h : u ∈ ys) : 1 ≤ a.total ys := by
    obtain ⟨l,r,rfl⟩ := List.append_of_mem h
    change 1 ≤ a.total (l ++ ([u] ++ r))
    rw [Target.add,Target.add,Target.single,last]
    omega
  rcases List.mem_append.mp hu with h | h
  · have := zero h; omega
  rcases List.mem_cons.mp h with h | h
  · exact h.symm
  · have := zero h; omega

/-- Same key implies the same item and home. Charge its tail expression
in the ordinary case, and its registration key in the instance case. -/
theorem sameVisit (selected : BodyLimits.roots st = .ok rs)
    (hv : v ∈ w.visits) (hu : u ∈ w.visits)
    (x : blockAt v = some q) (y : blockAt u = some r) (eq : q.key = r.key) : v = u := by
  obtain ⟨i,vi⟩ := List.mem_iff_getElem?.mp hv
  obtain ⟨j,uj⟩ := List.mem_iff_getElem?.mp hu
  have left := (declarationPreservation selected (position vi x)).item
  have right := (declarationPreservation selected (position uj y)).item
  rw [eq] at left
  obtain ⟨item,unit⟩ := Prod.mk.inj (Option.some.inj (left.symm.trans right))
  rw [((visitLog (w.completed v hv)).block _ x).1,
      ((visitLog (w.completed u hu)).block _ y).1] at unit
  obtain ⟨p⟩ := phases w
  have uniq := Pass.unique (BodyLimits.roots_distinctDeclarations selected)
  have lv := lines p uniq hv
  have lu := lines p uniq hu
  have gen : Slots.generated v.job = Slots.generated u.job := by
    apply Bool.eq_iff_iff.mpr
    rw [lv.category,lu.category,← (lv.block _ x).1,← (lu.block _ y).1,eq]
  obtain ⟨ss,tail,sp,body⟩ : ∃ ss tail sp, q.item.body = .mk ss tail sp := by
    cases q.item.body; exact ⟨_,_,_,rfl⟩
  have cost : Cost tail.sp (bodySites q.item) 1 := by
    rw [bodySites,body,show checkDepth = (checkDepth-1)+1 from rfl,blockSites]
    exact Cost.seq (growsList fun _ => growsStmt) (costRoot _ _)
  have a := (chosenFacts lv x cost).1
  rw [item] at cost
  have b := (chosenFacts lu y cost).1
  unfold chosen at a b
  rw [eq,gen,unit] at a
  exact paidOnce (bounded p (BodyLimits.roots_spanInjective selected) uniq) hv hu a b

theorem noShadow {i} (selected : BodyLimits.roots st = .ok rs) (atQ : At w i q)
    (plain : owner q.start = none) (address : Nat × Nat × Nat) :
    st.monoRes.get? (q.key,address) = none := by
  obtain ⟨v,pos,hit⟩ := Option.bind_eq_some_iff.mp atQ.position
  obtain ⟨p⟩ := phases w
  have pre := initial p
  have idle : owner (BodyEntry.recordingStart st) = none := rfl
  have off := pre.mode.trans idle
  have same : Unchanged q.key p.declared st := by
    apply (sequence p).quiet w.completed off
    intro u hu r y active
    obtain ⟨j,uj⟩ := List.mem_iff_getElem?.mp hu
    have eq : q.key = r.key := by
      unfold owner at active
      rw [(position uj y).owner] at active
      split at active <;> first | exact (Option.some.inj active).symm | contradiction
    cases sameVisit selected (List.mem_of_getElem? pos) hu hit y eq
    cases Option.some.inj (hit.symm.trans y)
    rw [plain] at active; contradiction
  rw [same,pre.other q.key (by rw [idle]; simp)]
  simp [BodyEntry.recordingStart]

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Log
