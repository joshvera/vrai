import Pipeline.Surface.Tr.Domains.Universal
import Pipeline.Surface.Tr.Binders.Domain

/-! Experimental F0019 / #249. One named binder and a supported action
block or statement-free guard, with the existing scalar receiver layout. -/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Binders
open _root_.Surface TypedTLA Pipeline.SymEval Std.Do
variable {s : Schema} {id d k : Nat} {cx : Cx} {key : String} {Δ : TyEnv}
  {ss : List SStmt} {e : SExpr} {x : Site} {dom : _root_.Surface.Domain}
  {u : Tm .empty Δ (.set .int)} {src : Source}

private theorem choiceWP (h : Ready s id key cx Δ k x dom u src) (inner outer : Span)
    {a : Ta .empty (Δ.extend (cx.name x.name.text) .int) .int}
    (body : blockTr (Δ.extend (cx.name x.name.text) .int) (cx.bind x.name.text) (k+3) ss e = .ok a)
    (Q : PostCond (Ta .empty Δ .int) (.except String .pure)) :
    Triple (stepTr Δ cx (k+6) (.mk (.any [x.binder dom] (.block (.mk ss e inner))) outer))
      (Q.1 (Ta.oneOf (cx.name x.name.text) u a)) Q := by
  have spec := h.domain
  have bypass := h.ordinary
  unfold stepTr
  simp only [Site.binder] at bypass ⊢
  simp only [trA.eq_def, trAny.eq_def, bypass]
  mvcgen [spec]
  change (wp⟦do
    let (v, lets, scope) ← bindPat (Φ := .empty) (k+4) cx x.pat .int .int
    let step ← wrapLetsA (Alg.act .empty .int) lets (Δ.extend v .int)
      (fun Γ' => blockTr Γ' scope (k+3) ss e)
    pure (Ta.oneOf v u step)⟧ Q).down
  change (wp⟦do
    let step ← blockTr (Δ.extend (cx.name x.name.text) .int) (cx.bind x.name.text) (k+3) ss e
    pure (Ta.oneOf (cx.name x.name.text) u step)⟧ Q).down
  rw [body]
  assumption

/-- Translation and agreement for any supported action block. -/
theorem choice (h : Ready s id key cx Δ k x dom u src)
    (body : Body id key (cx.bind x.name.text) (Δ.extend (cx.name x.name.text) .int)
      d (k+3) ss e) (inner outer : Span) :
    ∃ t : Ta .empty Δ .int,
      stepTr Δ cx (k+6) (.mk (.any [x.binder dom] (.block (.mk ss e inner))) outer) = .ok t ∧
      ∀ {ρ η}, RelatedEnv key cx ρ η →
        Same key (choose .int (src ρ) (fun v => execute s d (x.push ρ v) ss e)) (evalActionM elabCfg η t.a) := by
  obtain ⟨a, built, agrees⟩ := body.preserves h.layout
  refine ⟨Ta.oneOf (cx.name x.name.text) u a, ?_, ?_⟩
  · apply Domains.okOfWp
    have spec := choiceWP h inner outer built
    mvcgen [spec] <;> trivial
  · intro ρ η env
    rw [Ta.oneOf, evalActionM_oneOf]
    exact (h.visits env).choice fun i => agrees (h.extend env i)

/-- Only the quantifier body enters the hygienic scope. Its domain
and the action choice above still use the original context. -/
abbrev Site.scope (x : Site) (cx : Cx) := cx.quantVar x.name.text

variable {t : Tm .empty (Δ.extend ((x.scope cx).name x.name.text) .int) .bool}

private theorem quantifierWP (all : Bool) (h : Ready s id key cx Δ k x dom u src)
    (body : Guard id ((x.scope cx).bind x.name.text) key (Δ.extend ((x.scope cx).name x.name.text) .int)
      d (k+1) e t) (Q : PostCond (Tm .empty Δ .bool) (.except String .pure)) :
    Triple (trQuant (k+5) .empty Δ cx all [x.binder dom] [] e)
      (Q.1 (if all then Tm.forallIn ((x.scope cx).name x.name.text) u t
        else Tm.existsIn ((x.scope cx).name x.name.text) u t)) Q := by
  have spec := h.domain
  simp only [Site.binder, trQuant.eq_def]
  mvcgen [spec]
  change (wp⟦do
    let (v, lets, scope) ← bindPat (Φ := .empty) (k+4) (x.scope cx) x.pat .int .int
    let test ← wrapLets lets (Δ.extend v .int)
      (fun Γ' => trBlockAt (k+3) .empty Γ' scope .bool [] e)
    pure (if all then Tm.forallIn v u test else Tm.existsIn v u test)⟧ Q).down
  change (wp⟦do
    let test ← trBlockAt (k+3) .empty (Δ.extend ((x.scope cx).name x.name.text) .int)
      ((x.scope cx).bind x.name.text) .bool [] e
    pure (if all then Tm.forallIn ((x.scope cx).name x.name.text) u test
      else Tm.existsIn ((x.scope cx).name x.name.text) u test)⟧ Q).down
  have layout : Layout s id ((x.scope cx).bind x.name.text) key :=
    ⟨h.layout.fields, ⟨h.layout.target.plain, h.layout.target.slot⟩, h.layout.self⟩
  simp only [trBlockAt.eq_def, trBlock.eq_def, body.term layout]
  assumption

theorem quantifier (all : Bool) (h : Ready s id key cx Δ k x dom u src)
    (body : Guard id ((x.scope cx).bind x.name.text) key (Δ.extend ((x.scope cx).name x.name.text) .int)
      d (k+1) e t) (inner outer : Span) :
    ∃ v : Tm .empty Δ .bool,
      trAt (k+7) .empty Δ cx .bool
        (.mk (.quant (if all then .all else .exists_) [x.binder dom] (.mk [] e inner)) outer) = .ok v ∧
      ∀ {ρ η}, RelatedEnv key cx ρ η →
        BooleanResult (quantify all .int (src ρ) (fun v => value s true d (x.push ρ v) (some .bool) e))
          (evalM elabCfg .empty η v.e) := by
  refine ⟨if all then Tm.forallIn ((x.scope cx).name x.name.text) u t
    else Tm.existsIn ((x.scope cx).name x.name.text) u t,
    ?_, ?_⟩
  · have spec := quantifierWP all h body
    have plain : NamedLt.Plain cx.st := h.layout.target.plain
    cases all <;> rw [trAt.eq_def] <;> simp only [Bool.false_eq_true, ↓reduceIte, tr, plain.want] <;>
      apply Domains.okOfWp <;> mvcgen [spec] <;> trivial
  · intro ρ η env
    have agree := (h.visits env).quantifier all
      (f := fun v => value s true d (x.push ρ v) (some .bool) e)
      (g := fun v => evalM elabCfg .empty (η.extend ((x.scope cx).name x.name.text) v) t.e)
      (fun i => body.evaluate s (Domains.quantExtend env (h.extend env i)))
    cases all <;> simp only [Bool.false_eq_true, ↓reduceIte, Tm.forallIn, Tm.existsIn,
      evalM_forallIn, evalM_existsIn] <;> exact agree

end Pipeline.Surface.Tr.Fragment.Preservation.Binders
