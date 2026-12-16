import Pipeline.Surface.Tr.Calls.Composition
import Pipeline.Surface.Tr.Collections.Set

/-! Experimental F0019 / #248. Use the #372 comprehension builder to supply
the receiver. Neither its translation nor the call's is a premise. -/

namespace Pipeline.Surface.Tr.Fragment.Calls
open _root_.Surface TypedTLA Preservation Preservation.Domains

/-- The method is applied to the computed set once. This is translation
success only, including when the selected image is empty. -/
theorem imageMin {s : Schema} {id d k : Nat} {cx : Cx} {key : String} {Δ : TyEnv}
    {b : Interval} {f : Option SExpr} {e : SExpr} {sp m outer : Span}
    {p : Tm .empty (Δ.extend (cx.name b.name.text) .int) .bool}
    {t : Tm .empty (Δ.extend (cx.name b.name.text) .int) .int}
    (layout : Layout s id cx key) (reads : Reads cx b)
    (test : Collections.Filter id (cx.bind b.name.text) key
      (Δ.extend (cx.name b.name.text) .int) d (k+3) f p)
    (body : Number id (cx.bind b.name.text) key
      (Δ.extend (cx.name b.name.text) .int) d (k+3) e t)
    (site : Site cx (.mk (.setOf e [b.binder] f) sp) m outer (.set .int)) :
    tr (k+8) .empty Δ cx
      (.mk (.method (.mk (.setOf e [b.binder] f) sp) ⟨"min",m⟩ []) outer) =
        .ok ⟨_,leastOf cx (Tm.comp (cx.name b.name.text) (b.term Δ) p t)⟩ := by
  have domain := derive (Δ := Δ) (k := k) layout reads
  have read : cx.tyAtRec cx.unit sp = some (.set .int) := site.checked
  have ty : cx.tyAt sp = .ok (.set .int) := by
    simp only [Cx.tyAt,Cx.checkTy,read]
    exact Slot.layout cx .set
  have recv := Collections.setOf (Collections.project domain test body) ty
  exact withReceiver (k := k+5) site
    (.minOf (Tm.comp (cx.name b.name.text) (b.term Δ) p t) (by intro z h; cases h))
    recv.translate (by simp)

end Pipeline.Surface.Tr.Fragment.Calls
