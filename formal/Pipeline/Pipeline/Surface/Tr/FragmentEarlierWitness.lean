import Pipeline.Surface.Tr.FragmentEarlierPredicate

/-! # Experimental F0019 / #248, two predicates before the initializer -/

namespace Pipeline.Surface.Tr.Fragment.Witness
open _root_.Surface _root_.Surface.Check Capture PredicateRequest

/-- A small projection of the general result for comparing requests on
the same final state. -/
structure SelectedPredicate (q : PredicateRequest) (r : NamedLt) (i : ImplItem)
    (src : Source) (id : Nat) (last : St) : Prop where
  saved : r.Recorded id (q.header i src) last
  resolved : refFn last q.ref =
    .ok ((q.binding src).decl, 0, "::".intercalate (q.binding src).path)
  term : statePred last .int q.ref = .ok r.target
  list : (refsFor last q.settingKey).mapM (statePred last .int) = .ok [r.target]

theorem selected_front {i : ImplItem} {src : Source} (v : Valid (withMethods i) "demo" src)
    (q : PredicateRequest) (r : NamedLt) (pre post : Covered) {h : Header}
    (selected : q.header i src = h)
    (order : (fileOf i).ast.items.flatMap headers = pre.map Sigma.fst ++ h :: post.map Sigma.fst)
    (shape : r.Shape h) :
    ∃ id last, Front.run (withMethods i) "demo" = .ok last ∧
      stateOf last = .ok (.def_ id, .int) ∧ SelectedPredicate q r i src id last := by
  subst h
  obtain ⟨mo, id, st, _, _, _, front, _, state, _, saved, _, fn, _, term, _, list, _⟩ :=
    q.front v pre post r order shape
  exact ⟨id, _, front, state, saved, fn, term, list⟩

def shadowMethods : ImplItem :=
  {orderedMethods with items := orderedMethods.items.set 2 shadowHeader.2}

def firstVisits (n : Nat) : Covered :=
  (firstThree.take n).map fun a => ⟨a.1, .visit a.2⟩

def lastVisit : Covered :=
  [⟨lastHeader, .literal initRecord rfl (sp := ⟨180,194⟩) rfl⟩]

theorem shadow_shape : shadowLt.Shape shadowHeader :=
  ⟨rfl, rfl, ⟨ident "A" 131, ty "S" 134, ⟨131,135⟩, rfl⟩, ⟨⟨145,155⟩, rfl⟩⟩

theorem shadow_front :
    ∃ src id last, Valid shadowGraph "demo" src ∧ Front.run shadowGraph "demo" = .ok last ∧
      stateOf last = .ok (.def_ id, .int) ∧
      SelectedPredicate .invariant shadowLt shadowMethods src id last := by
  obtain ⟨src, _, _, _, _, v, _⟩ := shadow_predicate
  have selected : PredicateRequest.header .invariant shadowMethods src = shadowHeader := by
    have h := v.1
    unfold read at h
    dsimp only [shadowGraph, withMethods] at h
    simp only [List.filterMap_cons, List.filterMap_nil, Option.bind_eq_bind,
      Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨_, _, _, _, _, _, _, q, _, _, rfl⟩ := h
    have projected := congrArg (Option.map (fun a =>
      (some shadowMethods.ty, a.1.invariant.decl))) q
    exact Option.some.inj projected.symm
  obtain ⟨id, last, front, state, result⟩ :=
    selected_front (i := shadowMethods) v .invariant shadowLt (firstVisits 2) lastVisit
      selected rfl shadow_shape
  exact ⟨src, id, last, v, front, state, result⟩

def limitLt : NamedLt :=
  ⟨⟨⟨110,111⟩, ident "n" 112, ⟨110,113⟩, 3, ⟨116,117⟩, ⟨110,117⟩⟩,
    ident "B" 110, ⟨110,111⟩⟩

def limitHeader : Header :=
  (some orderedMethods.ty,
    ⟨false, .fn, ident "allowed" 86, none, [.mk (ident "B" 94) (ty "S" 97) ⟨94,98⟩],
      ty "Bool" 103, .mk [] (limitLt.term limitLt.kind) ⟨108,118⟩, ⟨83,118⟩, []⟩)

def pairedMethods : ImplItem :=
  {shadowMethods with items := shadowMethods.items.set 1 limitHeader.2}

/-- Both formals shadow constructors. The first predicate survives
the second predicate and the final action. Both lookups select their
own terms on one actual front-end result with one state type ID. -/
theorem paired_front :
    ∃ src id last, Valid (withMethods pairedMethods) "demo" src ∧
      Front.run (withMethods pairedMethods) "demo" = .ok last ∧
      stateOf last = .ok (.def_ id, .int) ∧
      SelectedPredicate .constraint limitLt pairedMethods src id last ∧
      SelectedPredicate .invariant shadowLt pairedMethods src id last := by
  have valid : ∃ src, Valid (withMethods pairedMethods) "demo" src := by
    simp only [← bounded_iff, ← Option.isSome_iff_exists]
    decide +kernel
  obtain ⟨src, v⟩ := valid
  have selected : PredicateRequest.header .constraint pairedMethods src = limitHeader ∧
      PredicateRequest.header .invariant pairedMethods src = shadowHeader := by
    have h := v.1
    unfold read at h
    dsimp only [withMethods] at h
    simp only [List.filterMap_cons, List.filterMap_nil, Option.bind_eq_bind,
      Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨_, _, _, _, _, _, _, q, _, _, rfl⟩ := h
    have projected := congrArg (Option.map (fun a =>
      ((some pairedMethods.ty, a.1.constraint.decl), (some pairedMethods.ty, a.1.invariant.decl)))) q
    exact Prod.mk.inj (Option.some.inj projected.symm)
  have limit : limitLt.Shape limitHeader :=
    ⟨rfl, rfl, ⟨ident "B" 94, ty "S" 97, ⟨94,98⟩, rfl⟩, ⟨⟨108,118⟩, rfl⟩⟩
  obtain ⟨id, last, front, state, c⟩ :=
    selected_front v .constraint limitLt (firstVisits 1)
      (⟨shadowHeader, .comparison shadowLt shadow_shape⟩ :: lastVisit) selected.1 rfl limit
  obtain ⟨j, t, same, layout, inv⟩ :=
    selected_front v .invariant shadowLt
      (firstVisits 1 ++ [⟨limitHeader, .comparison limitLt limit⟩]) lastVisit selected.2 rfl shadow_shape
  obtain rfl := Except.ok.inj (front.symm.trans same)
  have eq : id = j := Check.Ty.def_.inj (Prod.mk.inj (Except.ok.inj (state.symm.trans layout))).1
  subst j
  exact ⟨src, id, last, v, front, state, c, inv⟩

end Pipeline.Surface.Tr.Fragment.Witness
