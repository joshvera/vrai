import Pipeline.Surface.Tr.Whole.Records.BodyStmtSites
import Pipeline.Surface.Tr.Whole.Records.BodySlotInside
import Pipeline.Surface.Tr.Whole.Records.BodySlotCharge

/-! F0019, #440. Separate ordinary visits by source occurrence.
The resolution key is paid in the body. Its tail expression charges
the corresponding visit independently of the callable's name. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Sites
open _root_.Surface
open _root_.Surface.Check (St)
open BodyHistory BodyHistory.Slots BodyLimits.Occurrence

variable {st : St} {g : Graph} {m : String} {w : History g m st}
  {rs : BodyLimits.RequestRoots st} {v u : Visit} {q : BodyHistory.Block}
  {front back : List Visit} {k : Key} {f : FnItem}

theorem Outside.function {i : Item} {h : FnItem} (out : Outside k f i)
    (mem : h ∈ functions i) :
    AtMost k (signature h.params h.ret) 0 ∧ (h = f ∨ AtMost k (bodySites h) 0) := by
  cases i <;> simp only [functions] at mem <;> try contradiction
  case fn => cases List.mem_singleton.mp mem; exact out
  case struct => exact out.2 _ mem
  case impl => exact out.2.2 _ mem

theorem otherSource {unit : Nat} {h : FnItem}
    (out : ∀ i ∈ st.units[unit]!.file.items, Outside k f i)
    (src : h ∈ sourceFns st unit) (ne : h ≠ f) : AtMost k (bodySites h) 0 := by
  obtain ⟨i,mem,inside⟩ := List.mem_flatMap.mp src
  exact ((out i mem).function inside).2.resolve_left ne

private theorem chargeZero {a : Target} {xs : List Visit} (zero : a.total xs = 0)
    (mem : u ∈ xs) : a.charge u.job = 0 := by
  obtain ⟨l,r,rfl⟩ := List.append_of_mem mem
  change a.total (l ++ ([u] ++ r)) = 0 at zero
  rw [Target.add,Target.add,Target.single] at zero
  omega

theorem distinctCharge (selected : BodyLimits.roots st = .ok rs)
    (cut : w.visits = front ++ v :: back) (hit : blockAt v = some q)
    (mem : u ∈ front ++ back) :
    ∃ sp, (chosen v q sp).charge u.job ≠ (chosen v q sp).charge v.job := by
  obtain ⟨p⟩ := phases w
  have uniq := Pass.unique (BodyLimits.roots_distinctDeclarations selected)
  have row := lines p uniq (v := v) (by rw [cut]; simp)
  obtain ⟨ss,tail,sp,body⟩ : ∃ ss tail sp, q.item.body = .mk ss tail sp := by
    cases q.item.body; exact ⟨_,_,_,rfl⟩
  have cost : Cost tail.sp (bodySites q.item) 1 := by
    rw [bodySites,body,show checkDepth = (checkDepth-1)+1 from rfl,blockSites]
    exact Cost.seq (growsList fun _ => growsStmt) (costRoot _ _)
  have one := (chosenFacts row hit cost).1
  let a := chosen v q tail.sp
  have total := bounded (a := a) p (BodyLimits.roots_spanInjective selected) uniq
  rw [cut] at total
  change a.total (front ++ ([v] ++ back)) ≤ 1 at total
  change a.charge v.job = 1 at one
  rw [Target.add,Target.add,Target.single,one] at total
  have zero := chargeZero (a := a) (by rw [Target.add]; omega) mem
  exact ⟨tail.sp,by rw [zero,one]; decide⟩

/-- The same source cannot reappear at another ordinary position,
even if the visit names are different or the visit records equal. -/
theorem distinctDirect (selected : BodyLimits.roots st = .ok rs)
    (cut : w.visits = front ++ v :: back) (hit : blockAt v = some q)
    (direct : Slots.generated v.job = false)
    (mem : u ∈ front ++ back) (plain : Slots.generated u.job = false)
    (unit : home u.job = home v.job) : u.job.item ≠ q.item := by
  obtain ⟨p⟩ := phases w
  have uniq := Pass.unique (BodyLimits.roots_distinctDeclarations selected)
  have row := lines p uniq (v := v) (by rw [cut]; simp)
  obtain ⟨sp,diff⟩ := distinctCharge selected cut hit mem
  let a := chosen v q sp
  intro same
  rw [(row.block _ hit).2.1] at same
  have eq : a.charge u.job = a.charge v.job := by
    cases x : u.job <;> cases y : v.job <;>
      simp only [x,y,Slots.generated,home,Job.item] at direct plain unit same <;> try contradiction
    simp only [Target.charge,unit,same]
  exact diff eq

theorem otherDirect (selected : BodyLimits.roots st = .ok rs)
    (cut : w.visits = front ++ v :: back) (hit : blockAt v = some q)
    (direct : Slots.generated v.job = false)
    (paid : AtLeast k (bodySites q.item) 1)
    (mem : u ∈ front ++ back) (plain : Slots.generated u.job = false)
    (unit : home u.job = home v.job) : AtMost k (bodySites u.job.item) 0 := by
  obtain ⟨p⟩ := phases w
  have rows {v} : v ∈ w.visits → Line st v := lines p (Pass.unique (BodyLimits.roots_distinctDeclarations selected))
  have row := rows (v := v) (by rw [cut]; simp)
  have src := row.source
  rw [← (row.block _ hit).2.1] at src
  have outside := outside (BodyLimits.roots_spanInjective selected) row.unit src paid
  apply otherSource outside _ (distinctDirect selected cut hit direct mem plain unit)
  rw [← unit]
  apply (rows (v := u) _).source
  rw [cut]
  simpa only [List.mem_append,List.mem_cons] using
    ((List.mem_append.mp mem).imp_right (fun h => Or.inr (a := u = v) h))

/-- Cut the recorded sequence at a reserved occurrence. Every ordinary
neighbor in the same unit has a disjoint body when the selected
visit is itself ordinary. -/
theorem directNeighbors {i}
    (selected : BodyLimits.roots st = .ok rs)
    (atQ : At w i q)
    (paid : AtLeast k (bodySites q.item) 1) :
    ∃ v, w.visits[i]? = some v ∧ blockAt v = some q ∧
      w.visits = w.visits.take i ++ v :: w.visits.drop (i+1) ∧
      (Slots.generated v.job = false → ∀ u ∈ w.visits.take i ++ w.visits.drop (i+1),
        Slots.generated u.job = false → home u.job = home v.job →
        AtMost k (bodySites u.job.item) 0) := by
  obtain ⟨v,pos,hit⟩ := Option.bind_eq_some_iff.mp atQ.position
  obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp pos
  have cut := (List.take_append_drop i w.visits).symm
  rw [List.drop_eq_getElem_cons lt,eq] at cut
  exact ⟨v,pos,hit,cut,fun direct _ =>
    otherDirect selected cut hit direct paid⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Sites
