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

/-- The binder and block locals use the inner prefix. An integer local
inherited from outside still needs its original lookup and type. -/
abbrev QuantGuard (id : Nat) (cx : Cx) (x key : String) (Δ : TyEnv) :=
  ScopedScalar (intTarget (some cx.fn)) id key ((cx.quantVar x).bind x)
    (Δ.extend ((cx.quantVar x).name x) .int) [] .bool

/-- Freshening does not rename an outer read. Even later block bindings
with other names cannot overwrite its target. -/
private theorem retained (cx : Cx) (x y : String) :
    intTarget (some cx.fn) (cx.quantVar x) y = cx.name y ∧
    (cx.locals.lookup y = some (cx.name y) → ∀ z, y ≠ z → cx.name y ≠ (cx.quantVar x).name z) := by
  by_cases collision : cx.name x ∈ cx.live
  · have apart (z : String) : cx.locals.lookup y ≠ some (cx.freshScope cx.fn ++ "." ++ z) := by
      intro h
      apply cx.freshScope_avoids cx.fn z
      obtain ⟨_,_,eq,_⟩ := List.lookup_eq_some_iff.mp h
      simp [Cx.live,eq]
    simp only [Cx.quantVar, if_pos collision]
    exact ⟨if_neg (apart y), fun hit z _ eq => apart z (hit.trans (congrArg some eq))⟩
  · simp only [Cx.quantVar,if_neg collision]
    exact ⟨ite_self _, fun _ z ne => by simp [Cx.name,ne]⟩

/-- Every previously readable unrelated integer local remains readable
at the same target, including when the quantifier shadows a local. -/
theorem outerRead {x : String} {p sp : Span} (y : Ident) (ne : y.text ≠ x)
    (hit : cx.resAtRec cx.unit p = some (.local_ y.text))
    (bound : cx.locals.lookup y.text = some (cx.name y.text))
    (typed : Δ (cx.name y.text) = some .int) :
    ∃ t, ScopedScalar (intTarget (some cx.fn)) id key ((cx.quantVar x).bind x)
      (Δ.extend ((cx.quantVar x).name x) .int) [] .int (d+1) (k+2)
      (.mk (.path ⟨[y],p⟩) sp) t ∧ t.e = .var (cx.name y.text) := by
  obtain ⟨original,apart⟩ := retained cx x y.text
  have target := (intTarget_other (some cx.fn) (cx.quantVar x) ne).trans original
  have slot : (Δ.extend ((cx.quantVar x).name x) .int)
      (intTarget (some cx.fn) ((cx.quantVar x).bind x) y.text) = some .int := by
    rw [target]
    simp [TyEnv.extend,apart bound x ne,typed]
  refine ⟨varTerm slot, .read (cx := (cx.quantVar x).bind x) (target := intTarget (some cx.fn))
    y hit ?_ slot, congrArg TypedTLA.Expr.var target⟩
  rw [target]
  simpa [Cx.bind,Cx.bindVar,Cx.quantVar,List.lookup,beq_eq_false_iff_ne.mpr ne] using bound

theorem quantExtend {ρ η} {x : String} {i : Int} (env : RelatedEnv key cx ρ η)
    (ordinary : RelatedEnv key (cx.bind x) ((x, .scalar (.int i)) :: ρ)
      (η.extend (cx.name x) (.int i))) :
    ValuesAt key ((cx.quantVar x).bind x) (Δ.extend ((cx.quantVar x).name x) .int) []
      ((x, .scalar (.int i)) :: ρ) (η.extend ((cx.quantVar x).name x) (.int i)) (some cx.fn) := by
  have src : x ≠ "self" := by
    intro eq
    obtain ⟨_,bad,_⟩ := ordinary.self
    simp [eq] at bad
  have base : ValuesAt key (cx.quantVar x) Δ [] ρ η (some cx.fn) := by
    refine ⟨env.self, ?_, ?_, fun _ h => by cases h⟩
    · intro y hit _
      have eq := (retained cx x y).1
      rw [eq] at hit ⊢
      exact env.names y hit
    · intro y hit
      obtain ⟨eq,apart⟩ := retained cx x y
      rw [eq] at hit ⊢
      exact apart hit
  have ext := base.extend src (.num i)
  exact ⟨ext.self, ext.names, ext.apart, fun _ h => by cases h⟩

private theorem universalWP (h : Derivation s id key cx Δ k b)
    (body : QuantGuard id cx b.name.text key Δ d (k+1) e t) (Q : PostCond (Tm .empty Δ .bool) (.except String .pure)) :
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
  simp only [trBlockAt.eq_def, trBlock.eq_def, GuardAt.term body layout]
  assumption

/-- The result distinguishes a false predicate from an evaluation error. -/
theorem universal (h : Derivation s id key cx Δ k b)
    (body : QuantGuard id cx b.name.text key Δ d (k+1) e t) (inner outer : Span) :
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
      have extended : ValuesAt key ((b.scope cx).bind b.name.text)
          (Δ.extend ((b.scope cx).name b.name.text) .int) [] (b.push ρ i)
          (η.extend ((b.scope cx).name b.name.text) (.int i)) (some cx.fn) :=
        quantExtend env (h.extend env i)
      rcases (GuardAt.evaluate body s extended (some .bool)).casesOf with ⟨a,c⟩ | ⟨v,a,c⟩
      · rw [a,c]; exact .error
      · rw [a,c]
        cases v
        · exact .ok false
        · exact ih

end Pipeline.Surface.Tr.Fragment.Preservation.Domains
