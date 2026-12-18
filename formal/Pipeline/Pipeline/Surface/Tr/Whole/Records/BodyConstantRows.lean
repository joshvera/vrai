import Pipeline.Surface.Tr.Whole.Records.CheckerEffects

/-! F0019, #440. A successful declaration pass stores values for all
constants, including imported constants and model assignments. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open _root_.Surface.Check (M St ConstDef)
open BodyHistory
namespace ConstantRows
variable {s t : St} {α β : Type}

private def output (inv : β → St → Prop) (v : ForInStep β) (s : St) : Prop :=
  match v with
  | .yield x | .done x => inv x s

private theorem loop {xs : List α} {init z : β} {f : α → β → M (ForInStep β)}
    (run : (forIn xs init f).run s = .ok (z,t)) (inv : β → St → Prop) (start : inv init s)
    (keep : ∀ x ∈ xs, ∀ b a, inv b a → ∀ y u, (f x b).run a = .ok (y,u) → output inv y u) :
    inv z t := by
  induction xs generalizing init s with
  | nil => rw [List.forIn_nil] at run; cases run; exact start
  | cons x xs ih =>
    rw [List.forIn_cons] at run
    obtain ⟨y,u,first,more⟩ := bindRun run
    have next := keep x (.head _) init s start y u first
    cases y with
    | done val => cases more; exact next
    | yield val => exact ih more next (fun v mem => keep v (.tail _ mem))

private theorem mapRows {xs : List α} {ys : List β} {f : α → M β}
    (run : (xs.mapM f).run s = .ok (ys,t)) (valid : β → Prop)
    (row : ∀ x a y b, (f x).run a = .ok (y,b) → a = b ∧ valid y) :
    s = t ∧ ∀ y ∈ ys, valid y := by
  induction xs generalizing s ys with
  | nil => rw [List.mapM_nil] at run; cases run; simp
  | cons x xs ih =>
    rw [List.mapM_cons] at run
    obtain ⟨y,b,one,rest⟩ := bindRun run
    obtain ⟨ys,z,more,last⟩ := bindRun rest
    cases last
    obtain ⟨same,good⟩ := row _ _ _ _ one
    exact ⟨same.trans (ih more).1,List.forall_mem_cons.mpr ⟨good,(ih more).2⟩⟩

private def Filled (defs : Array (String × ConstDef)) := ∀ p ∈ defs, p.2.value.isSome = true

private theorem givenSame {name x} (h : (Check.givenConst name).run s = .ok (x,t)) : t = s := by
  unfold Check.givenConst at h
  simp only [Check.unit,StateT.run_bind,StateT.run_get,pure_bind,StateT.run_pure] at h
  split at h
  · obtain ⟨y,b,run,last⟩ := bindRun h
    have eq : b = s := by
      refine loop run (fun _ u => u = s) rfl ?_
      intro _ _ _ a _ _ _ one
      subst a
      repeat' first | split at one | solve | cases one; rfl
    subst b
    repeat' first | split at last | contradiction | solve | cases last; rfl
  · contradiction

def Assigned (s : St) := ∀ k d, s.consts.get? k = some d → d.value.isSome = true

/-- Every value reachable through a constant lookup has a scheduled check. -/
def Scheduled (s : St) := ∀ k d, s.consts.get? k = some d → k ∈ s.constOrder

set_option maxHeartbeats 1800000 in
/-- The assignment and dependency loops never change the table. The
final loop inserts only indices drawn from the collected definitions. -/
theorem schedule (h : (Check.declareConsts false).run s = .ok ((),t)) :
    t = {s with consts := t.consts, constOrder := t.constOrder} ∧
      (Assigned s → Assigned t) ∧ (Scheduled s → Scheduled t) := by
  unfold Check.declareConsts at h
  rw [StateT.run_bind,StateT.run_get,pure_bind] at h
  obtain ⟨given,a,inputs,h⟩ := bindRun h
  obtain ⟨defs,b,rows,h⟩ := bindRun h
  obtain ⟨deps,c,links,h⟩ := bindRun h
  obtain ⟨result,d,order,h⟩ := bindRun h
  have init : a = s := by
    refine loop inputs (fun _ u => u = s) rfl ?_
    intro _ _ _ a _ _ _ one
    subst a
    dsimp only at one
    repeat' first | split at one | contradiction | solve | cases one; rfl
  subst a
  -- Each unit contributes only initialized rows. Failed imports abort.
  have collected : Filled defs ∧ b = s := by
    refine loop rows (fun ds t => Filled ds ∧ t = s) ⟨by simp [Filled],rfl⟩ ?_
    intro uidx _ xs q old y u run
    obtain ⟨ds,f,localRun,last⟩ := bindRun run
    obtain ⟨z,items,rfl⟩ := Pass.inUnitEffect localRun
    cases last
    obtain ⟨_,_,unit,items⟩ := bindRun items
    cases unit
    obtain ⟨pairs,endUnit,push,done⟩ := bindRun items
    cases done
    have added : z = {q with cur := uidx} ∧ Filled pairs.1 := by
      refine loop push (fun p v => v = {q with cur := uidx} ∧ Filled p.1) ⟨rfl,by simp [Filled]⟩ ?_
      intro item _ pair a good val v one
      dsimp only at one
      split at one
      · contradiction
      split at one
      case' h_2 =>
        split at one
        case' isTrue =>
          obtain ⟨_,inner,imported,rest⟩ := bindRun one
          have same := givenSame imported
          subst inner
          clear one
          have one := rest
        case' isFalse =>
          split at one
          case h_2 =>
            obtain ⟨_,_,_,rest⟩ := bindRun one
            obtain ⟨_,_,_,err⟩ := bindRun rest
            split at err <;> contradiction
      all_goals
        cases one
        refine ⟨good.1,?_⟩
        intro p mem
        rcases Array.mem_push.mp mem with prev | rfl
        · exact good.2 _ prev
        · rfl
    obtain ⟨rfl,filled⟩ := added
    refine ⟨?_,old.2⟩
    intro p mem
    rcases Array.mem_append.mp mem with left | right
    · exact old.1 _ left
    · exact filled _ right

  -- Every dependency is filtered from the range of declaration indices.
  have bound : b = c ∧ ∀ ys ∈ deps, ∀ j ∈ ys, j < defs.size := by
    rw [Array.mapM_eq_mapM_toList,← bind_pure_comp] at links
    obtain ⟨xs,_,run,last⟩ := bindRun links
    cases last
    suffices h : b = c ∧ ∀ ys ∈ xs, ∀ j ∈ ys, j < defs.size by simpa using h
    apply mapRows run
    intro x a y b row
    cases x
    obtain ⟨_,_,mapRun,endRow⟩ := bindRun row
    cases mapRun
    cases endRow
    refine ⟨rfl,?_⟩
    exact fun j mem => by simpa using List.mem_range.mp (List.mem_filter.mp mem).1
  obtain ⟨rfl,bounded⟩ := bound
  -- Maintain the same bound for both the DFS stack and the output order.
  have ready : b = d ∧ ∀ j ∈ result.2, j < defs.size := by
    refine loop order (fun a t => b = t ∧ ∀ j ∈ a.2, j < defs.size) (by simp) ?_
    intro i hi b a old y u run
    obtain ⟨r,f,inner,more⟩ := bindRun run
    rw [Std.Legacy.Range.forIn_eq_forIn_range'] at inner
    have got := loop inner (fun z t => a = t ∧ (∀ j ∈ z.2.1, j < defs.size) ∧
        ∀ pair ∈ z.2.2.1, pair.1 < defs.size) ⟨rfl,old.2,by simp [List.mem_range.mp hi]⟩
    have valid : a = f ∧ ∀ j ∈ r.2.1, j < defs.size := by
      apply (fun ok => And.intro (got ok).1 (got ok).2.1)
      intro _ _ q v safe step w one
      obtain ⟨same,ordered,stack⟩ := safe
      dsimp only at one
      split at one
      · cases one; exact ⟨same,ordered,stack⟩
      · rename_i j done tail eq
        rw [eq,List.forall_mem_cons] at stack
        split at one
        · cases one
          refine ⟨same,?_,stack.2⟩
          intro k mem
          rcases Array.mem_push.mp mem with prev | rfl
          · exact ordered _ prev
          · exact stack.1
        split at one
        · cases one; exact ⟨same,ordered,stack.2⟩
        · contradiction
        · cases one
          refine ⟨same,ordered,?_⟩
          simp only [Bool.false_eq_true,↓reduceIte,List.forall_mem_cons,List.forall_mem_append]
          refine ⟨stack.1,?_,stack.2⟩
          intro pair mem
          obtain ⟨k,hk,rfl⟩ := List.mem_map.mp mem
          by_cases hj : j < deps.size
          · rw [getElem!_pos deps j hj] at hk
            exact bounded _ (Array.getElem_mem hj) k hk
          · rw [getElem!_neg deps j hj] at hk
            contradiction
    dsimp only at more
    split at more
    · cases more; exact ⟨old.1.trans valid.1,valid.2⟩
    · contradiction
  -- Consequently the partial indexing operation never selects a default.
  obtain ⟨rfl,indices⟩ := ready
  obtain ⟨_,_,inserted,done⟩ := bindRun h
  cases done
  rw [← Array.forIn_toList] at inserted
  refine loop inserted (fun _ state =>
    state = {s with consts := state.consts, constOrder := state.constOrder} ∧
      (Assigned s → Assigned state) ∧ (Scheduled s → Scheduled state)) ?_ ?_
  · rw [collected.2]; exact ⟨rfl,id,id⟩
  intro i mem _ a prev y u save
  have lt := indices i (by simpa using mem)
  dsimp only at save
  rw [getElem!_pos defs i lt] at save
  cases save
  refine ⟨?_,?_,?_⟩
  · exact congrArg (fun r : St =>
      {r with consts := a.consts.insert defs[i].1 defs[i].2,
              constOrder := a.constOrder ++ [defs[i].1]}) prev.1
  · intro valid k row hit
    simp only [Std.HashMap.get?_eq_getElem?,Std.HashMap.getElem?_insert] at hit
    split at hit
    · cases hit; exact collected.1 _ (Array.getElem_mem lt)
    · exact prev.2.1 valid k row hit
  · intro valid k row hit
    simp only [Std.HashMap.get?_eq_getElem?,Std.HashMap.getElem?_insert] at hit
    apply List.mem_append.mpr
    split at hit
    · rename_i eq
      exact .inr (List.mem_singleton.mpr (eq_of_beq eq).symm)
    · exact .inl (prev.2.2 valid k row hit)

theorem install (h : (Check.declareConsts false).run s = .ok ((),t)) :
    t = {s with consts := t.consts, constOrder := t.constOrder} ∧
      (Assigned s → Assigned t) :=
  ⟨(schedule h).1,(schedule h).2.1⟩

theorem declared (prior : Assigned s) (h : (Check.declareConsts false).run s = .ok ((),t)) :
    Assigned t := (install h).2 prior

end ConstantRows
end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
