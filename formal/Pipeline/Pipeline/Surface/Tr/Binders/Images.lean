import Pipeline.Surface.Tr.Binders.Domain
import Pipeline.Surface.Tr.Collections.Map

/-! Experimental F0019 / #249. A set visits the selected image, a map
visits its keys. Building the values remains strict even for keys(). -/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Binders
open _root_.Surface TypedTLA Std.Do Collections Pipeline.SymEval

variable {s : Schema} {id d k : Nat} {cx : Cx} {key : String} {Δ : TyEnv}
  {x : Site} {b : Domains.Interval} {e : SExpr} {f : Option SExpr} {sp : Span}
  {t : Tm .empty (Δ.extend (cx.name b.name.text) .int) .int}
  {p : Tm .empty (Δ.extend (cx.name b.name.text) .int) .bool}

theorem comprehension (layout : Layout s id cx key) (r : Reads cx x)
    (h : Image s id key cx Δ d k b f e p t) (site : cx.tyAt sp = .ok (.set .int)) :
    Ready s id key cx Δ (k+3) x (.in_ (.mk (.setOf e [b.binder] f) sp))
      (Tm.comp (cx.name b.name.text) (b.term Δ) p t)
      (fun ρ => (image s d b f e ρ b.values).map order) :=
  fromSet layout r rfl (Collections.setOf h site)

theorem mapKeys (layout : Layout s id cx key) (r : Reads cx x)
    (h : Image s id key cx Δ d k b none e (Tm.boolLit true) t)
    {y : Ident} (named : y.text = b.name.text) (path keySpan method outer : Span)
    (site : cx.checkTy sp = .ok (.map .int .int))
    (builtin : cx.resAtRec cx.unit method = none) :
    Ready s id key cx Δ (k+4) x
      (.in_ (.mk (.method (mapExpr b e y path keySpan sp) ⟨"keys",method⟩ []) outer))
      (Tm.mapDom (Tm.mapOf (cx.name b.name.text) (b.term Δ) t))
      (fun ρ => ((entries s d b e ρ).map (List.map Prod.fst)).map order) := by
  have ty : cx.tyAt sp = .ok (.map .int .int) := by rw [Cx.tyAt, site]; rfl
  have built := Collections.mapOf h named ty path keySpan
  apply fromSet (src := fun ρ => (entries s d b e ρ).map (List.map Prod.fst)) layout r rfl
  constructor
  · intro Q
    have spec := built.translate
    have translatedMap : tr (k+5) .empty Δ cx (mapExpr b e y path keySpan sp) =
        .ok ⟨_, Tm.mapOf (cx.name b.name.text) (b.term Δ) t⟩ := by
      apply Domains.okOfWp
      mvcgen [spec] <;> trivial
    unfold mapExpr at translatedMap ⊢
    rw [tr, layout.target.plain.want]
    simp only [trMethod.eq_def, _root_.Surface.Expr.sp, site, builtin, translatedMap]
    exact fun hp => hp
  · intro ρ η env
    rw [Tm.mapDom, evalM_mapDom, built.evaluate env]
    cases entries s d b e ρ with
    | none => rfl
    | some es => simp [result, asMap, domR, asSet, mapDomain, List.map_map, Function.comp_def]

end Pipeline.Surface.Tr.Fragment.Preservation.Binders
