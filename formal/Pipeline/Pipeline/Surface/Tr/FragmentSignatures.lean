import Pipeline.Surface.Tr.FragmentDefine

/-! # Experimental F0019 / #248, source signatures and callable keys

Only one record can own methods. Paths with that owner cannot collide
with a free function because a source identifier contains no colon.
-/

namespace Pipeline.Surface.Tr.Fragment

open _root_.Surface

abbrev Header := Option Ident × _root_.Surface.FnItem

def headers : _root_.Surface.Item → List Header
  | .impl i => i.items.map (some i.ty, ·)
  | .fn f => [(none, f)]
  | _ => []

def headerPath : Header → List String
  | (none, f) => [f.name.text]
  | (some o, f) => [o.text, f.name.text]

def headerKey : Header → String
  | (none, f) => f.name.text
  | (some o, f) => o.text ++ "::" ++ f.name.text

def resultSort (f : _root_.Surface.FnItem) : SortTy :=
  if f.kind == .action then .state else .bool

def Params (s : Schema) (method : Bool) (f : _root_.Surface.FnItem) : Prop :=
  match f.selfParam, f.params with
  | none, [] => True
  | some ⟨.move, _⟩, [] => method = true
  | none, [.mk _ t _] => s.resolve method t = some .state
  | _, _ => False

def Signature (s : Schema) (h : Header) : Prop :=
  (match h.1 with
   | some o => o.text = s.state
   | none => identifier h.2.name.text = true) ∧
  s.resolve h.1.isSome h.2.ret = some (resultSort h.2) ∧ Params s h.1.isSome h.2

def SimpleItem (s : Schema) : _root_.Surface.Item → Prop
  | .impl i => i.ty.text = s.state ∧ i.typeParams = [] ∧ i.traitPath = none ∧
      i.traitArgs = [] ∧ i.tyArgs = []
  | .struct r => r.derived = []
  | _ => True

private theorem guarded {p : Prop} [Decidable p] {u : Unit} (h : (guard p : Option Unit) = some u) :
    p := by
  by_cases ok : p
  · exact ok
  simp [guard, ok, failure] at h

private theorem sort_eq {x : Option SortTy} {y : SortTy} (h : (x == some y) = true) :
    x = some y := by
  cases x with
  | none => contradiction
  | some x =>
    change (x == y) = true at h
    cases x <;> cases y <;> first | rfl | contradiction | skip
    rename_i a b
    change (a == b) = true at h
    rw [eq_of_beq h]

private theorem function_shape {s q method f n} (h : functionSize s q method f = some n) :
    f.typeParams = [] ∧ s.resolve method f.ret = some (resultSort f) ∧ Params s method f := by
  unfold functionSize at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, valid, _, ret, ps⟩ := h
  refine ⟨List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp (guarded valid)).2, ?_⟩
  constructor
  · exact sort_eq (guarded ret)
  · split at ps <;> try contradiction
    · simp_all only [Params]
    · obtain ⟨_, ok, _⟩ := Option.bind_eq_some_iff.mp ps
      simp_all only [Params, guarded ok]
    · obtain ⟨_, ok, _⟩ := Option.bind_eq_some_iff.mp ps
      have eq := sort_eq (Bool.and_eq_true_iff.mp (guarded ok)).2
      simp_all only [Params]

private theorem no_colon {x : String} (h : identifier x) : ':' ∉ x.toList := by
  unfold identifier at h
  cases e : x.toList with
  | nil => simp
  | cons c cs =>
    rw [e] at h
    simp only [Bool.and_eq_true] at h
    rintro mem
    rcases List.mem_cons.mp mem with eq | mem
    · subst c
      simp [show ':'.isAlpha = false by decide, show (':' == '_') = false by decide] at h
    · have bad := List.all_eq_true.mp h.1.2 ':' mem
      exact (by decide : (':'.isAlphanum || ':' == '_') ≠ true) bad

private theorem keys_unique {s : Schema} {hs : List Header}
    (ok : ∀ a ∈ hs, Signature s a) (nd : (hs.map headerPath).Nodup) :
    (hs.map headerKey).Nodup := by
  unfold List.Nodup at *
  rw [List.pairwise_map] at nd ⊢
  refine nd.imp_of_mem ?_
  rintro ⟨o, f⟩ ⟨p, g⟩ hf hg ne eq
  have a := (ok _ hf).1
  have b := (ok _ hg).1
  cases o <;> cases p <;> simp only [headerKey, headerPath] at eq ne
  · exact ne (by rw [eq])
  · apply no_colon a
    rw [eq]
    simp [String.toList_append, show "::".toList = [':', ':'] by rfl]
  · apply no_colon b
    rw [← eq]
    simp [String.toList_append, show "::".toList = [':', ':'] by rfl]
  · dsimp only at a b
    rw [a, b] at eq ne
    exact ne (by rw [(String.append_right_inj _).mp eq])

private theorem header_paths (xs : List _root_.Surface.Item) :
    ((xs.flatMap fun
      | .impl i => i.items.map fun f => Binding.mk [i.ty.text, f.name.text] f
      | .fn f => [Binding.mk [f.name.text] f]
      | _ => []).map (·.path)) = (xs.flatMap headers).map headerPath := by
  rw [List.map_flatMap, List.map_flatMap]
  congr 1
  funext x
  cases x <;> simp [headers, headerPath, List.map_map, Function.comp_def]

structure Signatures (s : Schema) (xs : List _root_.Surface.Item) : Prop where
  record : ∃ r : StructItem, .struct r ∈ xs ∧ r.name.text = s.state
  ordinaryName : s.state ∉ Check.builtinTypes
  simple : ∀ i ∈ xs, SimpleItem s i
  typed : ∀ a ∈ xs.flatMap headers, Signature s a
  unique : ((xs.flatMap headers).map headerKey).Nodup
  mono : ∀ a ∈ xs.flatMap headers, a.2.typeParams = []

/-- Source declarations determine the callable paths, arities and types
before any checker pass. -/
theorem signature_inputs {g : Graph} {m : String} {src : Source} (v : Valid g m src)
    {f : SourceFile} (hf : g.files = [f]) : Signatures src.layout f.ast.items := by
  have h := v.1
  unfold read at h
  rw [hf] at h
  dsimp only at h
  split at h <;> try contradiction
  rename_i r one
  split at h <;> try contradiction
  split at h <;> try contradiction
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
  obtain ⟨_, _, s, hs, _, unique, _, _, _, parts, rfl⟩ := h
  have nd := guarded unique
  have paths : ((f.ast.items.flatMap headers).map headerPath).Nodup := by
    rw [← header_paths]
    exact nd
  have mem : _root_.Surface.Item.struct r ∈ f.ast.items := by
    have hh : r ∈ f.ast.items.filterMap (fun | .struct u => some u | _ => none) := by
      exact (congrArg (fun xs => r ∈ xs) one).mpr (List.mem_singleton_self r)
    have h' := List.mem_filterMap.mp hh
    obtain ⟨i, hi, e⟩ := h'
    cases i <;> try contradiction
    cases e
    exact hi
  have facts : r.name.text = s.state ∧ s.state ∉ Check.builtinTypes ∧ r.derived = [] := by
    unfold schema at hs
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hs
    obtain ⟨_, recOk, _, names, _, _, _, _, _, _, rfl⟩ := hs
    have derived := guarded recOk
    have notBuiltin := guarded names
    simp only [Bool.and_eq_true] at derived notBuiltin
    have other : r.name.text ∉ Check.builtinTypes := by
      have n := List.all_eq_true.mp notBuiltin.2 r.name.text (.head _)
      simpa [Check.builtinTypes] using (Bool.and_eq_true_iff.mp n).2
    exact ⟨rfl, other, List.isEmpty_iff.mp derived.1.1.1.2⟩
  suffices inputs : ∀ i ∈ f.ast.items, SimpleItem s i ∧
      ∀ a ∈ headers i, a.2.typeParams = [] ∧ Signature s a by
    have checked : ∀ a ∈ f.ast.items.flatMap headers, a.2.typeParams = [] ∧ Signature s a := by
      intro a ha
      obtain ⟨i, hi, ha⟩ := List.mem_flatMap.mp ha
      exact (inputs i hi).2 a ha
    have good : ∀ a ∈ f.ast.items.flatMap headers, Signature s a := fun a ha => (checked a ha).2
    exact ⟨⟨r, mem, facts.1⟩, facts.2.1, fun i hi => (inputs i hi).1, good,
      keys_unique good paths, fun a ha => (checked a ha).1⟩
  intro i hi
  obtain ⟨_, pi⟩ := each_success parts i hi
  cases i <;> try solve | constructor <;> first | trivial | simp [headers]
  · rename_i st
    have e : st = r := by
      rw [← List.mem_singleton, ← one]
      exact List.mem_filterMap.mpr ⟨_, hi, rfl⟩
    subst st
    exact ⟨facts.2.2, by simp [headers]⟩
  · rename_i impl
    simp only [Option.bind_eq_some_iff] at pi
    obtain ⟨_, guardOk, _, methods, _⟩ := pi
    have simple := guarded guardOk
    simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff, Option.isNone_iff_eq_none] at simple
    refine ⟨?_, ?_⟩
    · unfold SimpleItem
      exact ⟨simple.1.1.1.1, simple.1.1.1.2, simple.1.1.2, simple.1.2, simple.2⟩
    · intro a ha
      obtain ⟨fn, hin, rfl⟩ := List.mem_map.mp ha
      obtain ⟨_, hfn⟩ := each_success methods fn hin
      obtain ⟨mono, shape⟩ := function_shape hfn
      exact ⟨mono, simple.1.1.1.1, shape⟩
  · rename_i fn
    refine ⟨trivial, ?_⟩
    intro a ha
    simp only [headers, List.mem_singleton] at ha
    subst a
    obtain ⟨mono, shape⟩ := function_shape pi
    exact ⟨mono, free_identifier v.2.1 hf hi, shape⟩

open _root_.Surface.Check

structure RecordScope (s : Schema) (id : Nat) (st : St) : Prop where
  plain : PlainScope st
  other : s.state ∉ builtinTypes
  hit : st.names.get? s.state = some (.def_ id)
  layout : ∃ fs, st.types[id]? = some ⟨s.state, .struct fs⟩

def receiver (id : Nat) (method : Bool) : Option Check.Ty :=
  if method then some (.def_ id) else none

def formulaResult (te : _root_.Surface.TypeExpr) : Option Bool :=
  match te with
  | .mk (.path p []) _ => match p.segments with
    | [n] => if n.text == "Temporal" then some false else if n.text == "Fairness" then some true else none
    | _ => none
  | _ => none

private theorem with_type {st : St} {o : Option Check.Ty} {te t}
    (run : (Check.ty te).run {st with selfTy? := o} = .ok (t, {st with selfTy? := o})) :
    (withSelfTy o (Check.ty te)).run st = .ok (t, st) := by
  let inner := {st with selfTy? := o}
  have caught (k : Check.Diag → Check.M Check.Ty) :
      (tryCatch (Check.ty te) k).run inner = pure (t, inner) := by
    change tryCatch ((Check.ty te).run inner) (fun d => (k d).run inner) = _
    rw [run]
    rfl
  simp only [withSelfTy, StateT.run_bind, StateT.run_get, StateT.run_modify,
    StateT.run_pure, pure_bind]
  rw [caught]
  rfl

private theorem self_type (st : St) (scope : PlainScope st) (sp p t : Span)
    (id : Nat) (self : st.selfTy? = some (.def_ id)) :
    (Check.ty (.mk (.path ⟨[⟨"Self", sp⟩], p⟩ []) t)).run st = .ok (.def_ id, st) := by
  unfold Check.ty
  rw [show checkDepth = 99999 + 1 from rfl, tyAt]
  dsimp only
  simp [scopedPath, scopedPath.go, List.head!, StateT.run_bind, scope.cur,
    scope.root, scope.subs, scope.structs, scope.types, self]
  rfl

/-- In annotations the checker resolves Self in method context and tests
fixed widths before ordinary names. Neither accepted sort is a formula. -/
theorem signature_ty {s id st} (scope : RecordScope s id st) {method te} (state : Bool)
    (h : s.resolve method te = some (if state then .state else .bool)) :
    formulaResult te = none ∧
    (withSelfTy (receiver id method) (Check.ty te)).run st =
      .ok ((if state then .def_ id else .bool), st) := by
  let inner := {st with selfTy? := receiver id method}
  have plain : PlainScope inner :=
    ⟨scope.plain.cur, scope.plain.root, scope.plain.subs, scope.plain.structs, scope.plain.types⟩
  unfold Schema.resolve at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨x, hx, h⟩ := h
  unfold typeName at hx
  split at hx <;> try contradiction
  rename_i p sp
  cases p with
  | mk segs loc =>
    simp only [one, Option.bind_eq_bind] at hx
    split at hx <;> try contradiction
    rename_i name
    obtain ⟨_, _, hx⟩ := Option.bind_eq_some_iff.mp hx
    cases hx
    cases name with
    | mk x pos =>
      dsimp only at h
      split at h
      · cases state <;> contradiction
      · cases state <;> try contradiction
        exact ⟨rfl, with_type (bool_type inner plain pos loc sp)⟩
      · cases method <;> cases state <;> try contradiction
        exact ⟨rfl, with_type (self_type inner plain pos loc sp id rfl)⟩
      · rename_i other
        simp [guard, failure] at h
        split at h <;> try contradiction
        rename_i width
        simp only [Option.bind_some] at h
        split at h
        · rename_i name
          cases state <;> try contradiction
          have ord : x ∉ builtinTypes := name.symm ▸ scope.other
          refine ⟨?_, with_type (named_type inner plain ⟨x, pos⟩ loc sp id
            (show st.names.get? x = _ by rw [name]; exact scope.hit) other (no_bv x width) ord)⟩
          simp [builtinTypes] at ord
          simp [formulaResult, ord]
        split at h <;> cases state <;> simp at h

end Pipeline.Surface.Tr.Fragment
