import Pipeline.Surface.Tr.Whole.Records.CheckerHeaders

/-! Distinct counts ordinary keys as well as the instance log. In
particular a signature cannot enqueue an instance under its own key. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory
open _root_.Surface
open _root_.Surface.Check (St M Diag Ty)
namespace Pass

open BodyLimits.Declaration
variable {s t : St} {xs ys : List Key}

structure Unique (s : St) : Prop where
  order : s.callableOrder.Nodup
  separate : ∀ u ∈ List.range s.units.size, ∀ h ∈ items s u, key s u h ∉ s.callableOrder

private def includesHeaders (scan : M (List Key)) :=
  ∀ {s t xs}, scan.run s = .ok (xs,t) →
    ∀ h ∈ items s s.cur, Key.callable (key s s.cur h) ∈ xs

private def prepend (hs : List Header) (init : List Key) : M (List Key) :=
  forIn hs init fun h ks => do
    let (o,i,f) := h
    return .yield (.callable (← Check.callableKey o f i) :: ks)

private theorem prepended {hs init} (ok : (prepend hs init).run s = .ok (xs,t)) :
    init ⊆ xs ∧ ∀ h ∈ hs, Key.callable (key s s.cur h) ∈ xs := by
  unfold prepend at ok
  induction hs generalizing init with
  | nil => rw [List.forIn_nil] at ok; cases ok; exact ⟨fun _ h => h,by simp⟩
  | cons h hs ih =>
    obtain ⟨o,i,f⟩ := h
    rw [List.forIn_cons] at ok
    dsimp only at ok
    have k : (Check.callableKey o f i).run s = .ok (key s s.cur (o,i,f),s) := keyRun s (o,i,f)
    rw [StateT.run_bind,StateT.run_bind,k,okBind,StateT.run_pure,pure_bind] at ok
    obtain ⟨sub,rest⟩ := ih ok
    refine ⟨fun _ h => sub (.tail _ h),?_⟩
    exact List.forall_mem_cons.mpr ⟨sub (.head _),rest⟩

private def unitLoop (s : St) (scan : M (List Key)) (us : List Nat) (acc : List Key) :
    Option (List Key) :=
  forIn us acc fun i ks => do
    let .ok (zs,_) := (Check.inUnit i scan).run s | none
    return .yield (zs ++ ks)

private theorem units {scan : M (List Key)} {us : List Nat}
    (ok : unitLoop s scan us xs = some ys) (nd : ys.Nodup) (all : includesHeaders scan) :
    xs.Nodup ∧ ∀ i ∈ us, ∀ h ∈ items s i, Key.callable (key s i h) ∉ xs := by
  unfold unitLoop at ok
  induction us generalizing xs with
  | nil => rw [List.forIn_nil] at ok; cases ok; exact ⟨nd,by simp⟩
  | cons i us ih =>
    rw [List.forIn_cons] at ok
    cases run : (Check.inUnit i scan).run s with
    | error d => rw [run] at ok; contradiction
    | ok p =>
      obtain ⟨zs,z⟩ := p
      rw [run] at ok
      obtain ⟨nd',rest⟩ := ih (xs := zs ++ xs) ok
      obtain ⟨_,good,dis⟩ := List.nodup_append.mp nd'
      obtain ⟨a,read⟩ := inUnitRun run
      refine ⟨good,List.forall_mem_cons.mpr ⟨?_,?_⟩⟩
      · intro h mem hit
        exact dis _ (all read h mem) _ hit rfl
      · intro j hj h mem hit
        exact rest j hj h mem (List.mem_append_right _ hit)

private theorem suffix {α : Type} {as : List α}
    {f : α → List Key → Option (ForInStep (List Key))}
    (ok : forIn as xs f = some ys)
    (step : ∀ a ks, ∃ ks', f a ks = some (.yield ks') ∧ ks <:+ ks') : xs <:+ ys := by
  induction as generalizing xs with
  | nil => rw [List.forIn_nil] at ok; cases ok; exact List.suffix_refl _
  | cons x as ih =>
    obtain ⟨ys',r,h⟩ := step x xs
    rw [List.forIn_cons,r] at ok
    exact h.trans (ih (xs := ys') ok)

open Lean Elab Tactic in
elab "unfold_unit_keys" : tactic =>
  liftMetaTactic1 fun g => g.deltaTarget fun n =>
    privateToUserName? n == some `Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLimits.Declaration.unitKeys

theorem uniqueWithConstants (h : Distinct s) : s.constOrder.Nodup ∧ Unique s := by
  obtain ⟨ks,run,nd,_⟩ := h
  unfold keys at run
  obtain ⟨a,h₁,run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨c,h₂,run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨d,h₃,run⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨e,h₄,last⟩ := Option.bind_eq_some_iff.mp run
  cases last
  have p := suffix h₁ (by rintro ⟨_,_,_,_⟩ ks; exact ⟨_,rfl,List.suffix_cons _ _⟩)
  have q := suffix h₂ (by rintro ⟨_,_⟩ ks; exact ⟨_,rfl,List.suffix_cons _ _⟩)
  have r := suffix h₃ (by
    rintro ⟨⟨_,_⟩,t⟩ ks
    dsimp only
    split
    · split
      · exact ⟨_,rfl,List.suffix_cons _ _⟩
      · exact ⟨_,rfl,List.suffix_refl _⟩
    · exact ⟨_,rfl,List.suffix_refl _⟩)
  have log := (List.suffix_append (s.constOrder.map Key.const) _).trans (p.trans (q.trans r))
  have result := units (s := s) (us := List.range s.units.size) (xs := d) h₄ nd
  have complete : d.Nodup ∧ ∀ i ∈ List.range s.units.size, ∀ h ∈ items s i,
      Key.callable (key s i h) ∉ d := by
    apply result
    unfold_unit_keys
    intro start stop xs ok
    rw [StateT.run_bind] at ok
    change (Except.ok (ε := Diag) (_,start) >>= _) = _ at ok
    rw [okBind] at ok
    obtain ⟨init,z,first,tail⟩ := bindRun ok
    have eff : Effect true start z := by
      refine (show Safe _ from ?_).run first
      checker_effect
    rw [StateT.run_bind,itemsRun,okBind] at tail
    obtain ⟨out,w,loop,done⟩ := bindRun tail
    cases done
    have inc := (prepended (s := z) (t := stop) (xs := xs) (hs := items z z.cur) (init := init) loop).2
    simpa only [eff.cur,eff.env.itemsEq,eff.env.keyEq] using inc
  have both := (p.trans (q.trans r)).sublist.nodup complete.1
  have constants := (List.nodup_append.mp both).1
  refine ⟨List.Pairwise.of_map _ (fun _ _ h e => h (congrArg _ e)) constants,?_⟩
  refine ⟨List.Pairwise.of_map _ (fun _ _ h e => h (congrArg _ e))
    (log.sublist.nodup complete.1),?_⟩
  intro i hi h mem hit
  exact complete.2 i hi h mem (log.subset (List.mem_map.mpr ⟨_,hit,rfl⟩))

theorem unique (h : Distinct s) : Unique s := (uniqueWithConstants h).2

end Pass
end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory
