import Pipeline.Surface.Tr.Whole.Records.BodyBinderSlots

/-! F0019, #440. A single map key names its binder without a value
visit. A tuple key is an expression in a nested scope. Only its
components' types survive when the checker binds the value scope. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open _root_.Surface.Check (St V M)
open BodyHistory BodyHistory.Slots Arguments
open BodyLimits.Occurrence (Node add)
local notation "walk" => BodyLimits.Occurrence.visit

namespace BinderVisit
variable {b z : St} {bs : List Binder} {s : Span} {key e : Expr}
    {w kw vw : Option Check.Ty} {d : Nat} {v : V} {c : BodyLimits.ScanCx}

private theorem after {α} [Index.Bound α] [Support α] {f : M α} {g : α → M V} {xs}
    (valid : Index.State (Index.extent b) b) (run : (f >>= g).run b = .ok (v,z))
    (index : Index.Safe (Index.extent b) f)
    (eff : Pass.Safe f) (slots : ∀ {names} {k : FocusAt names}, Slots.Safe k f)
    (same : ∀ {r : St}, BodyExpr.Lexical.Keeps (fun s => s.tyAt = r.tyAt) f)
    (tail : ∀ x a, Index.extent b ≤ Index.extent a → Index.State (Index.extent a) a →
      (g x).run a = .ok (v,z) → Visits a xs z) : Visits b xs z := by
  obtain ⟨x,a,hit,rest⟩ := bindRun run
  obtain ⟨le,ok,_⟩ := index (Index.Extent.refl _) valid hit
  exact .skip ⟨NamedDispatch.quiet eff (@slots) hit,Index.Extent.trail le,same rfl hit⟩ (tail x a le ok rest)

private theorem mapValue {t : Check.Ty} (valid : Index.State (Index.extent b) b)
    (dest : Index.Good (Index.extent b) vw)
    (run : (do
      let item ← Check.exprAt d e vw
      pure ({ty := .map t item.ty} : V) : M V).run b = .ok (v,z)) :
    Visits b [.expr e] z := by
  obtain ⟨_,_,hit,last⟩ := bindRun run
  cases last
  exact .cons (.part (x := .expr e) hit valid dest) .nil

private theorem singleKey {q : _root_.Surface.Path} {sp dom pos name}
    (valid : Index.State (Index.extent b) b) (kd : Index.Good (Index.extent b) kw)
    (vd : Index.Good (Index.extent b) vw)
    (run : (Check.scope (do
      let kt ← Check.domainWantAt d dom kw
      Check.notePat sp kt
      Check.bind name kt
      let item ← Check.exprAt d e vw
      pure ({ty := .map kt item.ty} : V))).run b = .ok (v,z)) :
    Visits b (inputs [.mk (.mk (.path q) sp) dom pos] ++ [.expr e]) z := by
  apply inScope valid run
  intro a u le ready hit
  obtain ⟨t,m,first,last⟩ := bindRun hit
  obtain ⟨big,good,ty⟩ := (Index.step d).domainWantAt _ _ kd le ready first
  refine .cons (domainWant ready (Index.Bound.more le kd) first) ?_
  apply after good last
  · checker_index
  · checker_effect
  · intro names k; checker_slots
  · intro r; early_type_effect
  intro _ j more valid2 rest
  apply after valid2 rest
  · checker_index
  · checker_effect
  · intro names k; checker_slots
  · intro r; early_type_effect
  intro _ y later valid3 endRun
  exact mapValue valid3 (by checker_index) endRun

private def tupleKey (d : Nat) (bs : List Binder) (key : Expr) : M Check.Ty :=
  Check.scope do
    let _ ← Check.bindersAt d bs false
    return (← Check.exprAt d key none).ty

private theorem tupleVisits {kt} (valid : Index.State (Index.extent b) b)
    (run : (tupleKey d bs key).run b = .ok (kt,z)) :
    Visits b (inputs bs ++ [.expr key]) z := by
  apply inScope valid run
  intro a u _ ready hit
  apply withBinders ready hit
  intro _ m _ good rest
  obtain ⟨_,_,item,last⟩ := bindRun rest
  cases last
  exact .cons (.part (x := .expr key) item good (by checker_index)) .nil

private theorem tupleMap {names : List String} (valid : Index.State (Index.extent b) b)
    (vd : Index.Good (Index.extent b) vw)
    (run : (Check.scope (do
      let kt ← tupleKey d bs key
      let some pts := Check.tupleTys? kt | Check.err key.sp "internal: a tuple of names lowers to a tuple"
      Check.bind "(key)" kt
      for (n,t) in names.zip pts do Check.bind n t
      let item ← Check.exprAt d e vw
      pure ({ty := .map kt item.ty} : V))).run b = .ok (v,z)) :
    Visits b (inputs bs ++ [.expr key,.expr e]) z := by
  apply inScope valid run
  intro a u le ready hit
  obtain ⟨kt,m,first,last⟩ := bindRun hit
  have index : Index.Safe (Index.extent a) (tupleKey d bs key) := by
    have _ih := Index.step d
    unfold tupleKey
    checker_index
  obtain ⟨big,good,ty⟩ := index (Index.Extent.refl _) ready first
  rw [show inputs bs ++ [Node.expr key,Node.expr e] =
    (inputs bs ++ [.expr key]) ++ [.expr e] by simp]
  apply (tupleVisits ready first).append
  split at last
  case h_2 => contradiction
  rename_i pts eq
  have ptsGood := Index.Good.unsome (eq ▸ Index.Good.asTuple ty : Index.Good (Index.extent m) (some pts))
  apply after good last
  · checker_index
  · checker_effect
  · intro names k; checker_slots
  · intro r; early_type_effect
  intro _ j more valid2 rest
  apply after valid2 rest
  · checker_index
  · checker_effect
  · intro names k; checker_slots
  · intro r; early_type_effect
  intro _ y later valid3 endRun
  exact mapValue valid3 (by checker_index) endRun

set_option maxHeartbeats 1500000 in
theorem mapOrder (valid : Index.State (Index.extent b) b)
    (dest : Index.Good (Index.extent b) w)
    (run : (Check.mapOfAt (d+1) key e bs w s).run b = .ok (v,z)) :
    (Visits b (inputs bs ++ [.expr e]) z ∧ ∀ xs, key.k ≠ .tuple xs) ∨
      Visits b (inputs bs ++ [.expr key,.expr e]) z := by
  rw [Check.mapOfAt.eq_def] at run
  dsimp only at run
  split at run
  all_goals
    repeat' first
      | split at run
      | solve | contradiction
      | solve | exact .inr (tupleMap valid (by checker_index) run)
      | solve |
        refine .inl ⟨singleKey valid (by checker_index) (by checker_index) run,?_⟩
        intro xs eq
        have found : ∃ p, key.k = .path p := ⟨_,by assumption⟩
        obtain ⟨_,same⟩ := found
        rw [same] at eq
        contradiction

theorem mapSchedule (valid : Index.State (Index.extent b) b)
    (dest : Index.Good (Index.extent b) w)
    (run : (Check.exprBodyAt (d+1) (.mk (.mapOf key e bs) s) w).run b = .ok (v,z)) :
    let root := Expr.mk (.mapOf key e bs) s
    (Schedule b z root (inputs bs ++ [.expr e]) ∧ ∀ xs, key.k ≠ .tuple xs) ∨
      Schedule b z root (inputs bs ++ [.expr key,.expr e]) := by
  rw [Check.exprBodyAt.eq_def] at run
  dsimp only [Expr.k] at run
  cases d with
  | zero => rw [Check.mapOfAt] at run; contradiction
  | succ d =>
    have order : ∀ m, walk (m+1) (.expr (.mk (.mapOf key e bs) s)) = (do
        add .expression s
        (Node.expr key :: .expr e :: inputs bs).forM (walk m)) := by
      intro m
      rw [BodyLimits.Occurrence.visit]
      simp [inputs,List.forM_map]
    rcases mapOrder valid dest run with ⟨visits,single⟩ | visits
    · have schedule : Schedule b z (.mk (.mapOf key e bs) s) (inputs bs ++ [.expr e]) := by
        refine ⟨visits,_,[.expr key],?_,order⟩
        exact (List.Perm.cons _ (List.perm_append_comm (l₁ := [Node.expr e]))).trans
          (List.perm_append_comm (l₁ := [Node.expr key]))
      exact .inl ⟨schedule,single⟩
    have schedule : Schedule b z (.mk (.mapOf key e bs) s) (inputs bs ++ [.expr key,.expr e]) := by
      refine ⟨visits,_,[],?_,order⟩
      rw [List.append_nil]
      exact List.perm_append_comm (l₁ := [Node.expr key,.expr e])
    exact .inr schedule

private theorem mapParts (valid : Index.State (Index.extent b) b)
    (dest : Index.Good (Index.extent b) w)
    (run : (Check.exprBodyAt (d+1) (.mk (.mapOf key e bs) s) w).run b = .ok (v,z)) :
    let root := Expr.mk (.mapOf key e bs) s
    (∀ {p x loc}, Binder.mk p (.in_ x) loc ∈ bs → Selected b z root (.expr x)) ∧
    Selected b z root (.expr e) ∧ (∀ xs, key.k = .tuple xs → Selected b z root (.expr key)) := by
  rcases mapSchedule valid dest run with ⟨schedule,single⟩ | schedule
  · exact ⟨fun hit => schedule.domains hit,schedule.select (List.mem_append_right _ List.mem_cons_self) .expr,
      fun xs eq => False.elim (single xs eq)⟩
  exact ⟨fun hit => schedule.domains hit,schedule.select (List.mem_append_right _ (.tail _ List.mem_cons_self)) .expr,
    fun _ _ => schedule.select (List.mem_append_right _ List.mem_cons_self) .expr⟩

theorem map :
    let root := Expr.mk (.mapOf key e bs) s
    Domains root bs ∧ CheckedPart root (.expr e) ∧
      (∀ xs, key.k = .tuple xs → CheckedPart root (.expr key)) := by
  refine ⟨?_,?_,?_⟩
  · intro p x loc hit d b v w z valid dest run
    exact (mapParts valid dest run).1 hit
  · intro d b v w z valid dest run
    exact (mapParts valid dest run).2.1
  intro xs eq d b v w z valid dest run
  exact (mapParts valid dest run).2.2 xs eq

end BinderVisit
end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
