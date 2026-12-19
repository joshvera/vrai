import Pipeline.Surface.Tr.Whole.Records.CheckerOwners

/-! F0019, #440. The declaration-name part of the existing selection
check covers every later write of a nominal type's kind. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.Pass
open _root_.Surface
open _root_.Surface.Check (St M Diag SrcUnit)
open BodyLimits.Declaration
open BodyHistory (bindRun)

def itemKeys (pre : String) : Item → List Key
  | .struct x => [.typeName (pre ++ x.name.text)]
  | .type x => [.typeName (pre ++ x.name.text)]
  | _ => []

def ownerKeys (units : Array SrcUnit) (i : Nat) :=
  units[i]!.file.items.flatMap (itemKeys units[i]!.pre)

variable {s t : St} {xs ys : List Key} {α : Type}

private theorem collectKeys {items : List α} {f : α → List Key → M (ForInStep (List Key))}
    (keys : α → List Key)
    (run : (forIn items xs f).run s = .ok (ys,t))
    (one : ∀ a ks b z out, (f a ks).run b = .ok (out,z) →
      ∃ ks', out = .yield ks' ∧ ((keys a).reverse ++ ks).Sublist ks') :
    ((items.flatMap keys).reverse ++ xs).Sublist ys := by
  induction items generalizing xs s with
  | nil => rw [List.forIn_nil] at run; cases run; exact .refl _
  | cons a items ih =>
    rw [List.forIn_cons] at run
    obtain ⟨out,z,first,last⟩ := bindRun run
    obtain ⟨ks,rfl,sub⟩ := one _ _ _ _ _ first
    rw [List.flatMap_cons,List.reverse_append,List.append_assoc]
    exact (sub.append_left _).trans (ih last)

private theorem extra {items : List α} {f : α → List Key → M (ForInStep (List Key))}
    (run : (forIn items xs f).run s = .ok (ys,t))
    (one : ∀ a ks b z out, (f a ks).run b = .ok (out,z) →
      ∃ ks', out = .yield ks' ∧ ks.Sublist ks') : xs.Sublist ys := by
  exact (List.sublist_append_right _ xs).trans (collectKeys (fun _ => []) run one)

private def covers (scan : M (List Key)) : Prop :=
  ∀ {s t xs}, scan.run s = .ok (xs,t) → (ownerKeys s.units s.cur).reverse.Sublist xs

private theorem units {scan : M (List Key)} {us : List Nat}
    (run : (forIn us xs fun i ks => do
      let .ok (zs,_) := (Check.inUnit i scan).run s | none
      return .yield (zs ++ ks)) = some ys) (all : covers scan) :
    ((us.flatMap (ownerKeys s.units)).reverse ++ xs).Sublist ys := by
  induction us generalizing xs with
  | nil => rw [List.forIn_nil] at run; cases run; exact .refl _
  | cons i us ih =>
    rw [List.forIn_cons] at run
    cases h : (Check.inUnit i scan).run s with
    | error _ => rw [h] at run; contradiction
    | ok data =>
      obtain ⟨zs,z⟩ := data
      rw [h] at run
      obtain ⟨_,body⟩ := inUnitRun h
      rw [List.flatMap_cons,List.reverse_append,List.append_assoc]
      exact ((all body).append_right xs |>.append_left _).trans (ih (xs := zs ++ xs) run)

theorem ownerKeysUnique (distinct : Distinct s) :
    ((List.range s.units.size).flatMap (ownerKeys s.units)).Nodup := by
  obtain ⟨ks,ok,nd,_⟩ := distinct
  unfold keys at ok
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨d,_,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,run,last⟩ := Option.bind_eq_some_iff.mp ok
  cases last
  have finish := units (s := s) (us := List.range s.units.size) (xs := d) run
  suffices ((List.range s.units.size).flatMap (ownerKeys s.units)).reverse.Nodup by
    rw [List.Nodup, List.pairwise_reverse] at this
    exact this.imp (fun h eq => h eq.symm)
  refine (List.nodup_append.mp ((finish ?_).nodup nd)).1
  unfold_unit_keys
  intro start stop xs read
  rw [StateT.run_bind] at read
  change (Except.ok (ε := Diag) (start.units[start.cur]!,start) >>= _) = _ at read
  rw [okBind] at read
  obtain ⟨init,z,first,tail⟩ := bindRun read
  obtain ⟨_,_,_,tail⟩ := bindRun tail
  obtain ⟨_,_,calls,done⟩ := bindRun tail
  cases done
  apply List.Sublist.trans _ (extra calls ?_)
  · have part := collectKeys (itemKeys start.units[start.cur]!.pre) first
    unfold ownerKeys
    rw [← List.append_nil (List.reverse _)]
    apply part
    intro a ks b z out hit
    cases a <;> try (cases hit; exact ⟨_,rfl,.refl _⟩)
    case spec => cases hit; exact ⟨_,rfl,.cons _ (.refl _)⟩
    case struct st =>
      rw [StateT.run_bind,StateT.run_get,pure_bind] at hit
      split at hit
      · obtain ⟨_,_,fields,last⟩ := bindRun hit
        cases last
        refine ⟨_,rfl,extra fields ?_⟩
        intro _ _ _ _ _ r; cases r; exact ⟨_,rfl,.cons _ (.refl _)⟩
      · cases hit; exact ⟨_,rfl,.refl _⟩
  · rintro ⟨_,_,_⟩ _ _ _ _ h
    obtain ⟨_,_,_,ret⟩ := bindRun h
    cases ret
    exact ⟨_,rfl,.cons _ (.refl _)⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.Pass
