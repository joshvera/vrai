import Pipeline.Surface.Tr.Collections.Image

/-! Experimental F0019 / #249. Both forms of integer indexing have the same
fuel cost and query translation. Their source lookup rules are distinct. -/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Collections
open _root_.Surface TypedTLA Pipeline.SymEval Std.Do Domains
variable {s : Schema} {id d k : Nat} {cx : Cx} {key : String} {Δ : TyEnv}
  {e q : SExpr} {u : Tm .empty Δ .int}

inductive Index {Δ : TyEnv} : (ty : Ty) →
    (Tm .empty Δ ty → Tm .empty Δ .int → Tm .empty Δ .int) → Prop where
  | keyed : Index (.map .int .int) Tm.mapIdx
  | positional : Index (.seq .int) Tm.seqIdx

theorem Built.index {α : Type} {ty : Ty} {v : Tm .empty Δ ty}
    {source : Locals → Option α} {encode : α → Val}
    {op : Tm .empty Δ ty → Tm .empty Δ .int → Tm .empty Δ .int}
    (h : Built key cx Δ (k+1) e v source encode) (kind : Index ty op)
    (layout : Layout s id cx key) (query : Number id cx key Δ d k q u) (sp : Span) :
    trAt (k+3) .empty Δ cx .int (.mk (.index e q) sp) = .ok (op v u) := by
  have arg := numberWP query layout
  have hit : trAt (k+1) .empty Δ cx .int q = .ok u := by
    apply okOfWp
    mvcgen [arg] <;> trivial
  rw [trAt.eq_def]
  simp only [tr, layout.target.plain.want]
  apply okOfWp
  cases kind <;> (have base := h.translate; mvcgen [base] <;> rw [hit] <;> exact rfl)

end Pipeline.Surface.Tr.Fragment.Preservation.Collections
