import Pipeline.Surface.Tr.FragmentRequests

/-! # Experimental F0019 / #248, the effect-free path through the checker -/

namespace Pipeline.Surface.Tr.Fragment
open _root_.Surface

private theorem fold_ordinary {xs : List _root_.Surface.Item} (h : ∀ x ∈ xs, ordinary x)
    {α : Type} (f : α → _root_.Surface.Item → α) (a : α) (step : ∀ x, ordinary x → f a x = a) :
    xs.foldl f a = a := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨hx, hs⟩ := List.forall_mem_cons.mp h
    rw [List.foldl_cons, step x hx, ih hs]

private theorem for_ordinary {xs : List _root_.Surface.Item} (h : ∀ x ∈ xs, ordinary x)
    (f : _root_.Surface.Item → PUnit → Pure.R (ForInStep PUnit))
    (step : ∀ x, ordinary x → f x .unit = pure (.yield .unit)) :
    forIn xs PUnit.unit f = pure PUnit.unit := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨hx, hs⟩ := List.forall_mem_cons.mp h
    rw [List.forIn_cons, step x hx]
    exact ih hs

/-- The pure-trait desugaring is the identity on fragment files. -/
theorem pure_read {f : _root_.Surface.File} (h : ∀ x ∈ f.items, ordinary x) : Pure.read f = .ok f := by
  unfold Pure.read Pure.desugar
  rw [fold_ordinary h, for_ordinary h]
  · have noBounds : (f.items.findSome? fun | .impl i => i.bounds.head? | _ => none) = none := by
      apply List.findSome?_eq_none_iff.mpr
      intro x hx
      specialize h x hx
      cases x <;> simp [ordinary] at h ⊢
      exact h
    erw [noBounds]
    rfl
  all_goals intro x hx; cases x <;> first | rfl | contradiction

theorem no_lift {f : _root_.Surface.File} (h : ∀ x ∈ f.items, ordinary x) : Effects.lift f = none := by
  have ht : (f.items.filterMap fun
      | .trait t => if t.keyword == .effect && t.typeParams.isEmpty then some t.name.text else none
      | _ => none) = [] := by
    apply List.filterMap_eq_nil_iff.mpr
    intro x hx
    specialize h x hx
    cases x <;> first | rfl | contradiction
  unfold Effects.lift
  erw [ht]
  rfl

theorem no_interfaces {f : _root_.Surface.File} (h : ∀ x ∈ f.items, ordinary x) :
    (f.items.filterMap fun | .interface i => some i | _ => none) = [] := by
  apply List.filterMap_eq_nil_iff.mpr
  intro x hx
  specialize h x hx
  cases x <;> first | rfl | contradiction

theorem resolve_plain {f : _root_.Surface.File} (h : ∀ x ∈ f.items, ordinary x) (m : String) :
    Effects.resolve f (some m) = .ok f := by
  have hi : ((Effects.renameBound f).items.filterMap fun
      | .interface i => some i.name.text | _ => none) = [] := by
    apply List.filterMap_eq_nil_iff.mpr
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    specialize h y hy
    cases y <;> first | rfl | contradiction
  unfold Effects.resolve
  rw [no_lift h]
  simp only [Option.getD_none]
  erw [hi]
  rfl

private theorem no_plain {f : _root_.Surface.File} (h : ∀ x ∈ f.items, ordinary x) (m : String) :
    Effects.resolvePlain f m [] = .ok (f, []) := by
  have ht : (f.items.filterMap fun
      | .trait t => if t.keyword == .trait && t.typeParams.isEmpty then some t.name.text else none
      | _ => none) = [] := by
    apply List.filterMap_eq_nil_iff.mpr
    intro x hx
    specialize h x hx
    cases x <;> first | rfl | contradiction
  unfold Effects.resolvePlain
  erw [ht]
  rfl

open String.Pos.Raw in
private theorem extract_all (s : String) :
    String.Pos.Raw.extract s 0 s.rawEndPos = s := by
  have loop (cs : List Char) (i : String.Pos.Raw)
      (size : i.byteIdx + (String.ofList cs).utf8ByteSize = s.utf8ByteSize) :
      extract.go₂ cs i s.rawEndPos = cs := by
    induction cs generalizing i with
    | nil => rfl
    | cons c cs ih =>
      simp only [String.ofList_cons,String.utf8ByteSize_append,String.utf8ByteSize_singleton] at size
      have ne : i ≠ s.rawEndPos := by
        rintro rfl
        have := c.utf8Size_pos
        change s.utf8ByteSize + _ = _ at size
        omega
      rw [extract.go₂, ite_eq_right ne, ih]
      simp only [byteIdx_add_char, Nat.add_assoc, size]
  have all := loop s.toList 0 (by simp)
  conv => rhs; rw [← String.ofList_toList (s := s)]
  rw [extract]
  split
  · rename_i le
    change 0 ≥ s.utf8ByteSize at le
    simp_all
  · cases h : s.toList with
    | nil => rfl
    | cons c cs => rw [h] at all; rw [extract.go₁, ite_eq_left rfl, all]

/- Traverse splitOn's byte cursor with the remaining characters. An
identifier contains no opening bracket, so the initial cut stays at zero. -/
open String.Pos.Raw in
private theorem unselected {s : String} (valid : identifier s) : s.splitOn "[" = [s] := by
  have free : '[' ∉ s.toList := by
    unfold identifier at valid
    split at valid
    · contradiction
    · rename_i c cs h
      simp only [Bool.and_eq_true,List.all_eq_true] at valid
      rw [h,List.mem_cons]
      rintro (eq | mem)
      · subst c; have := valid.1.1; contradiction
      · have := valid.1.2 '[' mem
        contradiction
  have loop (cs : List Char) (i : String.Pos.Raw)
      (size : i.byteIdx + (String.ofList cs).utf8ByteSize = s.utf8ByteSize)
      (read : ∀ j : String.Pos.Raw, i.byteIdx ≤ j.byteIdx →
        j.get s = utf8GetAux cs i j) (clean : '[' ∉ cs) :
      String.splitOnAux s "[" 0 i 0 [] = [s] := by
    induction cs generalizing i with
    | nil =>
      simp at size
      have eq : i = s.rawEndPos := String.Pos.Raw.ext size
      subst i
      rw [String.splitOnAux, ite_eq_left (by simp [atEnd,String.rawEndPos]), extract_all]
      rfl
    | cons c cs ih =>
      have pos := c.utf8Size_pos
      simp only [String.ofList_cons,String.utf8ByteSize_append,String.utf8ByteSize_singleton] at size
      have here : i.get s = c := by rw [read _ (by omega), utf8GetAux, ite_eq_left rfl]
      have ne : c ≠ '[' := fun eq => clean (eq ▸ List.Mem.head _)
      rw [String.splitOnAux, ite_eq_right (by simp [atEnd]; omega), ite_eq_right, unoffsetBy_zero, next, here]
      · apply ih
        · simp only [byteIdx_add_char,Nat.add_assoc,size]
        · intro j le
          rw [byteIdx_add_char] at le
          rw [read _ (by omega), utf8GetAux, ite_eq_right (by rintro rfl; omega)]
        · exact fun m => clean (.tail _ m)
      · rw [here,beq_iff_eq]
        exact ne
  exact loop s.toList 0 (by simp) (fun _ _ => rfl) free

/-- No handler can be selected, even before examining the requested model. -/
private theorem handlers_empty {f : _root_.Surface.File}
    (h : ∀ x ∈ f.items, ordinary x) (m : String) :
    let ifaces := f.items.filterMap fun | .interface i => some i | _ => none
    ((Effects.bindings f (some m)).filterMap fun (i, b) =>
      (ifaces.find? (·.name.text == i.text)).map (·, b)) = [] := by
  dsimp only
  erw [no_interfaces h]
  apply List.filterMap_eq_nil_iff.mpr
  intro _ _
  rfl

/-- No import creates a second unit. Only the first two iterations of
the bounded discovery loop can execute. -/
theorem single_unit {f : _root_.Surface.File} (h : ∀ x ∈ f.items, ordinary x) (g : Graph) :
    Check.mkUnits f g = .ok #[⟨f, g.entry, "", none, []⟩] := by
  have noUses : Check.uses f = [] := by
    apply List.filterMap_eq_nil_iff.mpr
    intro x hx
    specialize h x hx
    cases x <;> first | rfl | contradiction
  unfold Check.mkUnits
  dsimp only
  erw [Std.Legacy.Range.forIn_eq_forIn_range']
  have steps : ([:checkDepth] : Std.Legacy.Range).size = 99998 + 1 + 1 := by decide
  rw [steps, List.range'_succ, List.forIn_cons]
  dsimp only
  erw [ite_eq_right (show ¬ (0 ≥ (#[⟨f, g.entry, "", none, []⟩] : Array Check.SrcUnit).size) by simp)]
  erw [noUses]
  rw [List.range'_succ]
  rfl

/-- For valid files, the actual front end reduces to the declaration and
body passes on one unit with the exact source model. The equality preserves
errors as well as successes. -/
theorem front_plain {g : Graph} {m : String} {src : Source} (v : Valid g m src) :
    ∃ f mo, g.files = [f] ∧ Effects.models f.ast = [mo] ∧ mo.name.text = m ∧
      modelKeys mo.entries ∧ Front.run g m =
      (do
        let model : Check.ResolvedModel := ⟨mo.name, mo.span, mo.entries⟩
        let units : Array Check.SrcUnit := #[⟨f.ast, g.entry, "", none, []⟩]
        let (_, st) ← (Check.run false).run { units, model, record := true }
        pure { st with effects := [] } : Except Check.Diag Check.St).mapError (·.msg) := by
  obtain ⟨f, hf, h⟩ := wellFormed_file v.2.1
  obtain ⟨mo, hm, name, ks, resolved⟩ := resolve_model v hf
  refine ⟨f, mo, hf, hm, name, ks, ?_⟩
  have mem : _root_.Surface.Item.model mo ∈ f.ast.items := by
    obtain ⟨x,hx,eq⟩ := List.mem_filterMap.mp (show mo ∈ Effects.models f.ast by simp [hm])
    cases x <;> try contradiction
    cases eq
    exact hx
  have valid := model_identifier v.2.1 hf mem
  rw [name] at valid
  unfold Front.run Check.checkModel Check.checkModelInfo
  simp only [hf, List.head?_cons, pure_read h, Except.mapError, bind, Except.bind,
    unselected valid, resolve_plain h m, no_plain h m, no_lift h, Option.getD_none, Bool.not_true, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte, pure, Except.pure, resolved, single_unit h g]
  erw [handlers_empty h m]
  let units : Array Check.SrcUnit := #[⟨f.ast, g.entry, "", none, []⟩]
  let model : Check.ResolvedModel := ⟨mo.name, mo.span, mo.entries⟩
  cases (Check.run false).run { units, model, record := true } with
  | error => rfl
  | ok result => cases result; rfl

/-- For every valid source, discipline checking after the checker cannot
change the result, even if erasing the file would fail. -/
theorem discipline_plain {g : Graph} {m : String} {src : Source} (v : Valid g m src)
    (file : E File) :
    (do
      let st ← Front.run g m
      disciplineOf st file m
      pure st : E Check.St) = Front.run g m := by
  obtain ⟨f, mo, _, _, _, _, eq⟩ := front_plain v
  rw [eq]
  dsimp only
  let units : Array Check.SrcUnit := #[⟨f.ast, g.entry, "", none, []⟩]
  let model : Check.ResolvedModel := ⟨mo.name, mo.span, mo.entries⟩
  cases (Check.run false).run { units, model, record := true } with
  | error => rfl
  | ok result => cases result; rfl

/-- The complete acceptance pass coincides with checking followed by
translation for this syntax. This identity preserves errors on both sides. -/
theorem accept_plain {g : Graph} {m : String} {src : Source} (v : Valid g m src) :
    accept g m = (Front.run g m >>= trFull) := by
  obtain ⟨f, hf, _⟩ := wellFormed_file v.2.1
  have hd := discipline_plain v (SurfaceErase.file f.ast)
  unfold accept
  rw [hf]
  cases hs : Front.run g m with
  | error => rfl
  | ok st =>
    rw [hs] at hd
    cases hd' : disciplineOf st (SurfaceErase.file f.ast) m with
    | error =>
      simp [bind, Except.bind, hd'] at hd
    | ok u =>
      cases u
      cases ht : trFull st <;> simp [bind, Except.bind, hd', ht, pure, Except.pure]

end Pipeline.Surface.Tr.Fragment
