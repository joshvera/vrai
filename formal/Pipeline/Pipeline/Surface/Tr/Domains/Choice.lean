import Pipeline.Surface.Tr.Domains.Interval

/-! Experimental F0019 / #249. Source choice enumerates every value,
including the suffix after an evaluation error. -/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Domains
open _root_.Surface TypedTLA Pipeline.SymEval Std.Do
variable {s : Schema} {id d k : Nat} {cx : Cx} {key : String} {b : Interval} {Δ : TyEnv}
  {ss : List SStmt} {e : SExpr}

def choose (b : Interval) (s : Schema) (d : Nat) (ρ : Locals) (ss : List SStmt) (e : SExpr) : Raw :=
  b.values.foldr (fun i acc => combine (execute s d (b.push ρ i) ss e) acc) ([], false)

private theorem choiceWP (h : Derivation s id key cx Δ k b) (inner outer : Span)
    {a : Ta .empty (Δ.extend (cx.name b.name.text) .int) .int}
    (body : blockTr (Δ.extend (cx.name b.name.text) .int) (cx.bind b.name.text) (k+3) ss e = .ok a)
    (Q : PostCond (Ta .empty Δ .int) (.except String .pure)) :
    Triple (stepTr Δ cx (k+6) (.mk (.any [b.binder] (.block (.mk ss e inner))) outer))
      (Q.1 (Ta.oneOf (cx.name b.name.text) (b.term Δ) a)) Q := by
  have dom := h.domain
  have bypass : mapsBinder b.binder = none := rfl
  unfold stepTr
  simp only [Interval.binder] at bypass ⊢
  simp only [trA.eq_def, trAny.eq_def, bypass]
  mvcgen [dom]
  change (wp⟦do
    let (x, lets, scope) ← bindPat (Φ := .empty) (k+4) cx b.pat .int .int
    let step ← wrapLetsA (Alg.act .empty .int) lets (Δ.extend x .int)
      (fun Γ' => blockTr Γ' scope (k+3) ss e)
    pure (Ta.oneOf x (b.term Δ) step)⟧ Q).down
  rw [h.pattern]
  change (wp⟦do
    let step ← blockTr (Δ.extend (cx.name b.name.text) .int) (cx.bind b.name.text) (k+3) ss e
    pure (Ta.oneOf (cx.name b.name.text) (b.term Δ) step)⟧ Q).down
  rw [body]
  assumption

/-- Translation and agreement for any supported action block. -/
theorem choice (h : Derivation s id key cx Δ k b)
    (body : Body id key (cx.bind b.name.text) (Δ.extend (cx.name b.name.text) .int)
      d (k+3) ss e) (inner outer : Span) :
    ∃ t : Ta .empty Δ .int,
      stepTr Δ cx (k+6) (.mk (.any [b.binder] (.block (.mk ss e inner))) outer) = .ok t ∧
      ∀ {ρ η}, RelatedEnv key cx ρ η →
        Same key (choose b s d ρ ss e) (evalActionM elabCfg η t.a) := by
  obtain ⟨a, built, agrees⟩ := body.preserves h.layout
  refine ⟨Ta.oneOf (cx.name b.name.text) (b.term Δ) a, ?_, ?_⟩
  · apply okOfWp
    have spec := choiceWP h inner outer built
    mvcgen [spec] <;> trivial
  · intro ρ η env
    obtain ⟨xs, ev, sorted⟩ := h.enumeration η
    rw [Ta.oneOf, evalActionM_oneOf, ev, oneR_ok, sorted]
    unfold choose
    induction b.values with
    | nil => exact ⟨[],rfl,rfl,rfl⟩
    | cons i is ih =>
      rw [List.foldr_cons, List.map_cons, evalOneOfList_cons]
      exact (agrees (h.extend env i)).append ih

end Pipeline.Surface.Tr.Fragment.Preservation.Domains
