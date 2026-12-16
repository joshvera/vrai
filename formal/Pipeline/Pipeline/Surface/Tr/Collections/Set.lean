import Pipeline.Surface.Tr.Collections.Image

/-! Experimental F0019 / #249. A set keeps precisely the members of the
selected image. Sorting can change traversal order, but cannot hide a failed
visit. A membership query therefore observes neither order nor multiplicity. -/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Collections
open _root_.Surface TypedTLA Pipeline.SymEval Std.Do Domains
variable {s : Schema} {id d k : Nat} {cx : Cx} {key : String} {b : Interval} {Δ : TyEnv}
  {e : SExpr} {f : Option SExpr}
  {t : Tm .empty (Δ.extend (cx.name b.name.text) .int) .int}
  {p : Tm .empty (Δ.extend (cx.name b.name.text) .int) .bool}

private theorem sortedPerm (xs : List Val) : xs.Perm (sortVals xs) := by
  have insert (x : Val) (ys : List Val) : (x :: ys).Perm (insertSorted x ys) := by
    induction ys with
    | nil => exact .refl _
    | cons y ys ih =>
      rw [insertSorted]
      split
      · exact .refl _
      · exact (List.Perm.swap y x ys).trans (ih.cons y)
  induction xs with
  | nil => exact .refl _
  | cons x xs ih => exact (ih.cons x).trans (insert _ _)

private def emit (a : Option (Option Val)) (ys : Option (List Val)) : Option (List Val) :=
  match a with
  | none => none
  | some none => ys
  | some (some v) => ys.map (v :: ·)

private theorem compPerm (pred body : Val → EvalRes) {xs ys : List Val} (perm : xs.Perm ys) :
    Option.Rel List.Perm (evalCompList pred body xs) (evalCompList pred body ys) := by
  let visit := fun x => match pred x with
    | .ok (.bool true) => match body x with
      | .ok n => some (some n)
      | _ => none
    | .ok (.bool false) => some none
    | _ => none
  have step (x : Val) (us : List Val) :
      evalCompList pred body (x :: us) = emit (visit x) (evalCompList pred body us) := by
    rw [evalCompList]
    unfold visit
    cases pred x with
    | err => rfl
    | ok v =>
      cases v <;> try rfl
      rename_i flag
      cases flag <;> cases body x <;> cases evalCompList pred body us <;> rfl
  induction perm with
  | nil => exact .some (.refl _)
  | cons x _ ih =>
    rw [step, step]
    rename_i l₁ l₂ _
    generalize evalCompList pred body l₁ = a, evalCompList pred body l₂ = c at ih ⊢
    cases ih <;> cases visit x with
    | none => exact .none
    | some a =>
      cases a <;> first | exact .none | exact .some (by assumption) | exact .some (.cons _ (by assumption))
  | swap x y us =>
    rw [step, step, step, step]
    generalize visit x = a, visit y = b
    cases a with
    | none =>
      cases b with
      | none => exact .none
      | some v => cases v <;> exact .none
    | some v =>
      cases b with
      | none => cases v <;> exact .none
      | some w =>
        cases v <;> cases w <;> cases evalCompList pred body us <;>
          first | exact .none | exact .some (List.Perm.refl _) | exact .some (List.Perm.swap _ _ _)
  | trans _ _ ab bc =>
    rename_i l₁ l₂ l₃ _ _
    generalize evalCompList pred body l₁ = a, evalCompList pred body l₂ = b,
      evalCompList pred body l₃ = c at ab bc ⊢
    cases ab <;> cases bc
    · rename_i x y u z v
      exact .some (List.Perm.trans u v)
    · exact .none

def asSet (ns : List Int) := Val.set (canonSet (ns.map Val.int))

private theorem setWP (h : Image s id key cx Δ d k b f e p t)
    (Q : PostCond (Tm .empty Δ (.set .int)) (.except String .pure)) :
    Triple (trUnion (k+5) .empty Δ cx .int [b.binder] e f)
      (Q.1 (Tm.comp (cx.name b.name.text) (b.term Δ) p t)) Q := by
  have dom := h.binder.domain
  have body := h.body
  simp only [Interval.binder, trUnion.eq_def]
  mvcgen [dom]
  cases eq : f with
  | none =>
    have pred := h.omitted eq
    simp only [setElem]
    mvcgen
    rw [h.binder.pattern]
    change (wp⟦do
      let v ← trAt (k+4) .empty (Δ.extend (cx.name b.name.text) .int) (cx.bind b.name.text) .int e
      pure (Tm.comp (cx.name b.name.text) (b.term Δ) (Tm.boolLit true) v)⟧ Q).down
    mvcgen [body]
    subst p
    assumption
  | some g =>
    have pred := h.predicate g eq
    simp only [setElem]
    mvcgen
    rw [h.binder.pattern]
    change (wp⟦do
      let w ← trAt (k+4) .empty (Δ.extend (cx.name b.name.text) .int) (cx.bind b.name.text) .bool g
      let v ← trAt (k+4) .empty (Δ.extend (cx.name b.name.text) .int) (cx.bind b.name.text) .int e
      pure (Tm.comp (cx.name b.name.text) (b.term Δ) w v)⟧ Q).down
    rw [pred]
    change (wp⟦do
      let v ← trAt (k+4) .empty (Δ.extend (cx.name b.name.text) .int) (cx.bind b.name.text) .int e
      pure (Tm.comp (cx.name b.name.text) (b.term Δ) p v)⟧ Q).down
    mvcgen [body] <;> assumption

theorem setOf (h : Image s id key cx Δ d k b f e p t) {sp : Span}
    (site : cx.tyAt sp = .ok (.set .int)) :
    Built key cx Δ (k+6) (.mk (.setOf e [b.binder] f) sp)
      (Tm.comp (cx.name b.name.text) (b.term Δ) p t)
      (fun ρ => image s d b f e ρ b.values) asSet where
  translate Q := by
    have spec := setWP h
    have plain : NamedLt.Plain cx.st := h.binder.layout.target.plain
    rw [tr, plain.want]
    simp only [site]
    change Triple (do
      let v ← trUnion (k+5) .empty Δ cx .int [b.binder] e f
      pure (⟨.set .int, v⟩ : STm .empty Δ)) _ _
    mvcgen [spec] <;> exact fun hp => hp
  evaluate := by
    intro ρ η env
    obtain ⟨xs, ev, order⟩ := h.binder.enumeration η
    have perm := compPerm (fun v => evalM elabCfg .empty (η.extend (cx.name b.name.text) v) p.e)
      (fun v => evalM elabCfg .empty (η.extend (cx.name b.name.text) v) t.e) (sortedPerm xs)
    rw [order, h.ordered env] at perm
    simp only [Tm.comp, evalM, ev]
    generalize evalCompList _ _ xs = out at perm ⊢
    generalize image s d b f e ρ b.values = src at perm ⊢
    cases src <;> simp only [Option.map] at perm
    · cases perm; rfl
    · cases perm with
      | some he =>
        have same := IR.canonSet_eq_of (IR.inc_canonSet _) (fun _ => mem_canonSet.trans he.mem_iff.symm)
        simp only [result, asSet, same]

def contains (xs : Option (List Int)) (q : Option Int) : Option Bool :=
  do return decide ((← q) ∈ (← xs))

/-- Membership takes the plain integer path at both dispatch sites. -/
theorem membership {sp outer : Span} {q : SExpr} {u : Tm .empty Δ .int}
    (layout : Layout s id cx key) (h : Image s id key cx Δ d k b f e p t)
    (site : cx.tyAt sp = .ok (.set .int)) (l : bvAt cx q.sp = none) (r : bvAt cx sp = none)
    (query : Number id cx key Δ d (k+5) q u) :
    ∃ v : Tm .empty Δ .bool,
      trAt (k+9) .empty Δ cx .bool
        (.mk (.binary .in_ q (.mk (.setOf e [b.binder] f) sp)) outer) = .ok v ∧
      ∀ {ρ η}, RelatedEnv key cx ρ η → evalM elabCfg .empty η v.e =
        result Val.bool (contains (image s d b f e ρ b.values) (number s d q ρ)) := by
  have a := setOf h site
  refine ⟨Tm.mem u (Tm.comp (cx.name b.name.text) (b.term Δ) p t), ?_, ?_⟩
  · have base := a.translate
    have arg := numberWP query layout
    rw [trAt.eq_def]
    simp only [tr, layout.target.plain.want]
    rw [trBinary]
    rw [l]
    simp only [_root_.Surface.Expr.sp, r]
    apply okOfWp
    mvcgen [base, arg] <;> trivial
    intro _ _ _ _ impossible
    cases impossible
  · intro ρ η env
    rw [Tm.mem, evalM_mem, a.evaluate env, readNumber (s := s) query env]
    cases number s d q ρ <;> cases image s d b f e ρ b.values <;>
      simp [result, memR, contains, asSet, mem_canonSet]

end Pipeline.Surface.Tr.Fragment.Preservation.Collections
