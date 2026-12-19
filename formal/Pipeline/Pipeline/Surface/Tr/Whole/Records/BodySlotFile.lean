import Pipeline.Surface.Tr.Whole.Records.BodySlotLink

namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.Slots
open _root_.Surface
open BodyLimits.Occurrence

open _root_.Surface.Check (St M)
open Pass (items)
variable {sp : Span} {s st : St} {u : Nat} {f : FnItem}

abbrev sourceFns (s : St) (u : Nat) :=
  s.units[u]!.file.items.flatMap functions

theorem ByRole.fileRoom {role : Role} (inj : BodyLimits.SpanInjective s) (lt : u < s.units.size) (sp : Span) :
    ByRole.Room sp (s.units[u]!.file.items.forM itemSites) 1 role := by
  obtain ⟨ks,eq,nd⟩ := inj s.units[u]!.file (by
    rw [getElem!_pos s.units u lt]
    exact List.mem_map.mpr ⟨_,by simp,rfl⟩)
  unfold keys at eq
  obtain ⟨⟨⟨⟩,ys⟩,run,rfl⟩ := Option.map_eq_some_iff.mp eq
  exact ⟨[],ys,run,by simp [nd.count]; split <;> decide⟩

theorem fileRoom (inj : BodyLimits.SpanInjective s) (lt : u < s.units.size) (sp : Span) :
    Room sp (s.units[u]!.file.items.forM itemSites) 1 :=
  ByRole.fileRoom (role := .expression) inj lt sp

theorem sourceRoom (inj : BodyLimits.SpanInjective s) (lt : u < s.units.size)
    (mem : f ∈ sourceFns s u) (sp : Span) : Room sp (bodySites f) 1 := by
  obtain ⟨i,m,h⟩ := List.mem_flatMap.mp mem
  exact itemRoom ((fileRoom inj lt sp).each (fun _ => growsItem) i m) f h

theorem sourceWeight (inj : BodyLimits.SpanInjective s) (lt : u < s.units.size) :
    weight sp (sourceFns s u) ≤ 1 :=
  (fileRoom inj lt sp).bound (Cost.list costItem)

theorem point_le {fs} (mem : f ∈ fs) : point sp f ≤ weight sp fs := by
  induction fs with
  | nil => contradiction
  | cons x xs ih =>
    rw [weight_cons]
    rcases List.mem_cons.mp mem with rfl|h
    · omega
    · exact Nat.le_trans (ih h) (Nat.le_add_left _ _)

theorem lighter {l r : List FnItem} (h : List.Sublist l r) : weight sp l ≤ weight sp r := by
  induction h with
  | slnil => exact Nat.le_refl _
  | cons _ _ ih => rw [weight_cons]; exact Nat.le_trans ih (Nat.le_add_left _ _)
  | cons_cons _ _ ih => rw [weight_cons,weight_cons]; exact Nat.add_le_add_left ih _

theorem startAt {g m} {k : Focus} (src : resolve g m = .ok s) (fresh : k.key.expected = none)
    (inj : BodyLimits.SpanInjective s)
    (spent : k.key.owner = none → 1 ≤ weight k.key.span (sourceFns s k.key.unit)) :
    State (k.home 0) s := by
  refine start src fresh ?_
  intro j lt i mem
  apply Paid.item
  refine Paid.each costItem ?_ _ mem
  rintro ⟨eq,owner⟩
  have lo := spent owner.symm
  change j = k.key.unit at eq
  rw [← eq] at lo
  have full := Nat.le_antisymm (sourceWeight (sp := k.key.span) inj lt) lo
  change Room k.key.span _ (weight k.key.span (sourceFns s j))
  rw [full]
  exact fileRoom inj lt _


private theorem headerList {as : List Item} {init ys : List Header}
    {fn : Item → List Header → M (ForInStep (List Header))} {t}
    (step : ∀ a xs b r c, (fn a xs).run b = .ok (r,c) →
      ∃ more, r = .yield (xs ++ more) ∧ List.Sublist (more.map (·.2.2)) (functions a))
    (run : (forIn as init fn).run s = .ok (ys,t)) :
    List.Sublist (ys.map (·.2.2)) (init.map (·.2.2) ++ as.flatMap functions) := by
  induction as generalizing s init with
  | nil => rw [List.forIn_nil] at run; cases run; simp
  | cons a as ih =>
    rw [List.forIn_cons] at run
    obtain ⟨z,c,h,rest⟩ := bindRun run
    obtain ⟨more,rfl,sub⟩ := step _ _ _ _ _ h
    have left := ih rest
    rw [List.map_append,List.append_assoc] at left
    exact left.trans ((sub.append_right _).append_left _)

/-- fnItems may skip generic declarations. It neither repeats nor
reorders the remaining appearances, including derived methods. -/
theorem fromFile (s : St) (u : Nat) :
    List.Sublist ((items s u).map (·.2.2)) (sourceFns s u) := by
  have run := Pass.itemsRun {s with cur := u}
  unfold Check.fnItems at run
  obtain ⟨_,_,a,h⟩ := bindRun run
  cases a
  obtain ⟨_,_,loop,last⟩ := bindRun h
  cases last
  refine headerList ?_ loop
  intro a xs b r c one
  cases a <;> dsimp only at one
  case fn f => cases one; exact ⟨[(none,none,f)],rfl,by simp [functions]⟩
  case impl i =>
    obtain ⟨_,_,_,part⟩ := bindRun one
    split at part <;> cases part
    · exact ⟨[],by simp,by simp⟩
    · exact ⟨i.items.map (some i.ty, i.traitPath, ·),rfl,by simp [functions,Function.comp_def]⟩
  case struct s =>
    split at one <;> cases one
    · exact ⟨s.derived.map (some s.name, none, ·),rfl,by simp [functions,Function.comp_def]⟩
    · exact ⟨[],by simp,by simp⟩
  all_goals cases one; exact ⟨[],by simp,by simp⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.Slots
