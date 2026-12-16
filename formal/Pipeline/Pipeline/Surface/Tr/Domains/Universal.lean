import Pipeline.Surface.Tr.Domains.Interval

/-! Experimental F0019 / #249. Universal quantification visits the same
bindings as choice. False stops evaluation before a later failing test. -/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Domains
open _root_.Surface TypedTLA Pipeline.SymEval Std.Do

abbrev Interval.scope (b : Interval) (cx : Cx) : Cx := cx.quantVar b.name.text

variable {s : Schema} {id d k : Nat} {cx : Cx} {key : String} {b : Interval} {Δ : TyEnv}
  {e : SExpr} {t : Tm .empty (Δ.extend ((b.scope cx).name b.name.text) .int) .bool}

def every (b : Interval) (s : Schema) (d : Nat) (ρ : Locals) (e : SExpr) : Option Value :=
  b.values.foldr (fun i rest =>
    match value s true d (b.push ρ i) (some .bool) e with
    | some (.scalar (.bool true)) => rest
    | some (.scalar (.bool false)) => some (.scalar (.bool false))
    | _ => none) (some (.scalar (.bool true)))

/-- A renamed scope has no old local under its new prefix. The lookup
table itself still records all the caller's targets. -/
theorem quantExtend {ρ η} {x : String} {i : Int} (env : RelatedEnv key cx ρ η)
    (ordinary : RelatedEnv key (cx.bind x) ((x, .scalar (.int i)) :: ρ)
      (η.extend (cx.name x) (.int i))) :
    RelatedEnv key ((cx.quantVar x).bind x) ((x, .scalar (.int i)) :: ρ)
      (η.extend ((cx.quantVar x).name x) (.int i)) := by
  have src : x ≠ "self" := by
    intro eq
    obtain ⟨_,bad,_⟩ := ordinary.self
    simp [eq] at bad
  have dst : (cx.quantVar x).name x ≠ "self" := by
    intro eq
    have dot : '.' ∈ "self".toList := by rw [← eq]; simp [Cx.name]
    exact absurd dot (by decide)
  have scope : RelatedEnv key (cx.quantVar x) ρ η := by
    unfold Cx.quantVar
    split
    · refine ⟨env.self, ?_⟩
      intro y hit
      exfalso
      apply cx.freshScope_avoids cx.fn y
      change cx.locals.lookup y = some (cx.freshScope cx.fn ++ "." ++ y) at hit
      obtain ⟨_,_,eq,_⟩ := List.lookup_eq_some_iff.mp hit
      simp [Cx.live,eq]
    · exact env
  exact scope.extend src dst i

private theorem universalWP (h : Derivation s id key cx Δ k b)
    (body : Guard id ((b.scope cx).bind b.name.text) key (Δ.extend ((b.scope cx).name b.name.text) .int)
      d (k+1) e t) (Q : PostCond (Tm .empty Δ .bool) (.except String .pure)) :
    Triple (trQuant (k+5) .empty Δ cx true [b.binder] [] e)
      (Q.1 (Tm.forallIn ((b.scope cx).name b.name.text) (b.term Δ) t)) Q := by
  have dom := h.domain
  simp only [Interval.binder, trQuant.eq_def]
  mvcgen [dom]
  change (wp⟦do
    let (x, lets, scope) ← bindPat (Φ := .empty) (k+4) (b.scope cx) b.pat .int .int
    let test ← wrapLets lets (Δ.extend x .int)
      (fun Γ' => trBlockAt (k+3) .empty Γ' scope .bool [] e)
    pure (Tm.forallIn x (b.term Δ) test)⟧ Q).down
  have pattern : bindPat (Φ := .empty) (k+4) (b.scope cx) b.pat .int .int =
      .ok ((b.scope cx).name b.name.text, [], (b.scope cx).bind b.name.text) := rfl
  rw [pattern]
  change (wp⟦do
    let test ← trBlockAt (k+3) .empty (Δ.extend ((b.scope cx).name b.name.text) .int)
      ((b.scope cx).bind b.name.text) .bool [] e
    pure (Tm.forallIn ((b.scope cx).name b.name.text) (b.term Δ) test)⟧ Q).down
  have layout : Layout s id ((b.scope cx).bind b.name.text) key :=
    ⟨h.layout.fields, ⟨h.layout.target.plain, h.layout.target.slot⟩, h.layout.self⟩
  simp only [trBlockAt.eq_def, trBlock.eq_def, body.term layout]
  assumption

/-- The result distinguishes a false predicate from an evaluation error. -/
theorem universal (h : Derivation s id key cx Δ k b)
    (body : Guard id ((b.scope cx).bind b.name.text) key (Δ.extend ((b.scope cx).name b.name.text) .int)
      d (k+1) e t) (inner outer : Span) :
    ∃ u : Tm .empty Δ .bool,
      trAt (k+7) .empty Δ cx .bool (.mk (.quant .all [b.binder] (.mk [] e inner)) outer) = .ok u ∧
      ∀ {ρ η}, RelatedEnv key cx ρ η →
        BooleanResult (every b s d ρ e) (evalM elabCfg .empty η u.e) := by
  refine ⟨Tm.forallIn ((b.scope cx).name b.name.text) (b.term Δ) t, ?_, ?_⟩
  · have spec := universalWP h body
    have plain : NamedLt.Plain cx.st := h.layout.target.plain
    rw [trAt.eq_def]
    simp only [tr, plain.want]
    apply okOfWp
    mvcgen [spec] <;> trivial
  · intro ρ η env
    obtain ⟨xs, ev, sorted⟩ := h.enumeration η
    rw [Tm.forallIn, evalM_forallIn, ev, quantR, sorted]
    unfold every
    induction b.values with
    | nil => exact .ok true
    | cons i is ih =>
      rw [List.foldr_cons, List.map_cons, evalForallList_cons]
      have extended : RelatedEnv key ((b.scope cx).bind b.name.text) (b.push ρ i)
          (η.extend ((b.scope cx).name b.name.text) (.int i)) :=
        quantExtend env (h.extend env i)
      rcases (body.evaluate s extended).casesOf with ⟨a,c⟩ | ⟨v,a,c⟩
      · rw [a,c]; exact .error
      · rw [a,c]
        cases v
        · exact .ok false
        · exact ih

end Pipeline.Surface.Tr.Fragment.Preservation.Domains
