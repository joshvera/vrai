import Pipeline.Surface.Tr.FragmentActionPair

/-! # Experimental F0019 / #248, the predicate cases of the same traversal -/

namespace Pipeline.Surface.Tr.Fragment
open _root_.Surface _root_.Surface.Check TypedTLA

theorem BoolNest.translate {e spans} (nest : BoolNest e spans) {cx : Cx}
    (plain : NamedLt.Plain cx.st) (fuel : Nat) (depth : 2 * spans.length ≤ fuel) :
    ∃ t : Tm .empty (Pipeline.Model.selfTy .int) .bool,
      tr fuel .empty (Pipeline.Model.selfTy .int) cx e = .ok ⟨.bool, t⟩ := by
  induction nest generalizing fuel with
  | lit b =>
    cases fuel with
    | zero => simp at depth
    | succ n =>
      refine ⟨Tm.boolLit b, ?_⟩
      rw [tr, plain.want]; rfl
  | @neg e spans sp _ ih =>
    simp only [List.length_cons] at depth
    obtain ⟨n, rfl⟩ : ∃ n, fuel = n+2 := ⟨fuel - 2, by omega⟩
    obtain ⟨t, term⟩ := ih n (by omega)
    have atBool : trAt (n+1) .empty (Pipeline.Model.selfTy .int) cx .bool e = .ok t := by
      rw [trAt.eq_def]
      change (do let v ← tr n .empty (Pipeline.Model.selfTy .int) cx e
                 v.at .bool "an expression") = _
      rw [term]; rfl
    refine ⟨Tm.not t, ?_⟩
    rw [tr, plain.want]; simp only [atBool]; rfl
  | group _ _ _ ih =>
    simp only [List.length_cons] at depth
    obtain ⟨n, rfl⟩ : ∃ n, fuel = n+2 := ⟨fuel - 2, by omega⟩
    obtain ⟨t, term⟩ := ih n (by omega)
    refine ⟨t, ?_⟩
    rw [tr, plain.want]
    simp only [trBlock, term]

namespace Witness
open Capture
variable {i : ImplItem} {src : Source} {xs : Covered} {id : Nat} {st last : St}
  {s : Schema} {h : Header} {c : CoveredBody h}

theorem nested_predicate {e spans outer} (nest : BoolNest e spans)
    (shape : h.2.body = .mk [] e outer) (input : BodyInput s h) (sig : Signature s h)
    (arity : parameterTypes id h.2 = [.def_ id]) (plain : NamedLt.Plain last) :
    ∃ t, statePredFn last .int (fun _ => none) (h.2,0,headerKey h) = .ok t := by
  obtain ⟨_, run, _⟩ := input
  simp only [shape, block, List.forIn_nil, pure, Option.bind_eq_bind, Option.bind_some,
    Option.bind_eq_some_iff] at run
  obtain ⟨_, sub, _⟩ := run
  have depth := nest.bound sub
  have count : h.2.selfParam.toList.length + h.2.params.length = 1 := by
    have params := sig.2.2
    unfold Params at params
    split at params
    · rename_i absent empty
      simp [parameterTypes, absent, empty] at arity
    · rename_i self empty
      rw [self, empty]; rfl
    · rename_i _ _ _ absent one
      rw [absent, one]; rfl
    · contradiction
  have no : NamedLt.Plain (NamedLt.bound h last).st := by
    rw [show (NamedLt.bound h last).st = last from (Action.context_frame true h last).1]
    exact plain
  obtain ⟨t, term⟩ := nest.translate no 998 (by omega)
  have checked : (NamedLt.context h last).checkedState h.2 = .ok (NamedLt.bound h last) := by
    simp only [Cx.checkedState, NamedLt.context, plain.effects]; rfl
  unfold NamedLt.context at checked
  refine ⟨t, ?_⟩
  simp only [statePredFn, count, beq_self_eq_true, ↓reduceIte, shape, checked, Bind.bind, Except.bind]
  exact pred_block 998 term

theorem Site.predicate (site : Site s id h c last) (fn : h.2.kind = .fn)
    (arity : parameterTypes id h.2 = [.def_ id]) (plain : NamedLt.Plain last)
    (scalar : CoveredBody.Scalar s id last) :
    ∃ t, statePredFn last .int (fun _ => none) (h.2,0,headerKey h) = .ok t := by
  obtain ⟨_, _, ready, keep⟩ := site.visit
  obtain ⟨placed, input, sig, _⟩ := ready.inputs h (.head _)
  cases c with
  | visit v =>
    cases v with
    | predicate _ shape nest => exact nested_predicate nest shape input sig arity plain
    | receiver act | parameter act => cases act.symm.trans fn
  | literal _ act | binding _ act | copy _ _ act => cases act.symm.trans fn
  | comparison r shape =>
    have pos := r.positions placed shape
    have saved := keep.recorded (r.recorded ready pos) pos (Nat.le_refl _)
    obtain ⟨_, fields, _⟩ := scalar.layout
    exact ⟨_, r.translate shape input plain saved (scalar.slot (r.fields input shape
      (by rw [fields]; rfl)))⟩

structure PredicateResult (last : St) (b : Binding) (key : String)
    (t : Tm .empty (Pipeline.Model.selfTy .int) .bool) : Prop where
  term : statePredFn last .int (fun _ => none) (b.decl, 0, "::".intercalate b.path) = .ok t
  list : (refsFor last key).mapM (statePred last .int) = .ok [t]
  names : (refsFor last key).mapM (refName last) = .ok [b.decl.name.text]

theorem Traversal.predicate (pass : Traversal i src xs id st) (sel : Selection i src)
    (order : (fileOf i).ast.items.flatMap headers = xs.map Sigma.fst) (q : PredicateRequest) :
    ∃ t, PredicateResult (finalState id st xs) (q.binding src) q.settingKey t := by
  obtain ⟨name, role, diff⟩ : ∃ name, Role i (q.binding src) name .fn ∧
      (["S", name] == ["S", "start"]) = false := by
    cases q with
    | constraint => exact ⟨_, sel.roles.allow, by decide⟩
    | invariant => exact ⟨_, sel.roles.safe, by decide⟩
  obtain ⟨_, site⟩ := pass.site sel role order
  have arity := sel.arity _ role.mem id
  rw [sel.state, role.label, sel.roles.init.path, diff] at arity
  have slot : CoveredBody.Scalar src.layout id (finalState id st xs) :=
    ⟨"n", sel.fields, by rw [sel.state]; exact pass.slot⟩
  obtain ⟨t, term⟩ := site.predicate role.fn arity pass.plain slot
  have key : headerKey (q.header i src) = "::".intercalate (q.binding src).path := by
    simp only [PredicateRequest.header, headerKey, role.owner, role.label, role.path]; rfl
  have fn := site.definition
  unfold PredicateRequest.header at key
  rw [key] at term fn
  have found : refFn (finalState id st xs) q.ref =
      .ok ((q.binding src).decl, 0, "::".intercalate (q.binding src).path) := by
    cases q with
    | constraint =>
      simp only [PredicateRequest.binding, sel.roles.allow.path] at fn ⊢
      change (finalState id st xs).fnDefs.get? "S::allowed" = some (src.constraint.decl,0) at fn
      simp only [refFn, PredicateRequest.ref, refPath, methodRef, pathKey, Bind.bind, Except.bind,
        pure, Except.pure, pass.refs.2.2.2, fn]
      rfl
    | invariant =>
      simp only [PredicateRequest.binding, sel.roles.safe.path] at fn ⊢
      change (finalState id st xs).fnDefs.get? "S::safe" = some (src.invariant.decl,0) at fn
      simp only [refFn, PredicateRequest.ref, refPath, methodRef, pathKey, Bind.bind, Except.bind,
        pure, Except.pure, pass.refs.2.2.1, fn]
      rfl
  have refs : refsFor (finalState id st xs) q.settingKey = [q.ref] := by
    cases q with
    | constraint => exact (predicate_entries pass.entries).1
    | invariant => exact (predicate_entries pass.entries).2
  refine ⟨t, term, ?_, ?_⟩
  · simp only [refs, List.mapM_cons, statePred, statePredIn, found, Bind.bind, Except.bind, term]
    rfl
  · simp only [refs, List.mapM_cons, refName, found, Bind.bind, Except.bind]
    rfl

end Witness
end Pipeline.Surface.Tr.Fragment
