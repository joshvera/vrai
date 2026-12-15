import Pipeline.Surface.Tr.FragmentPositionWitness

/-! # Experimental F0019 / #248, body reads in the reordered file

Only reads inside the selected declaration are transferred. An earlier
request can change the table below the declaration's start.
-/

namespace Pipeline.Surface.Tr.Fragment.Positions
open _root_.Surface _root_.Surface.Check
open Witness.Action

variable {g : Graph} {f : SourceFile} {src : Source} {p : Positions} {id : Nat}
  {st checked last mid : St} {h : Header}

/-- The final translator can read exactly the resolutions and types
that the checker recorded on leaving this body, including mono priority. -/
structure BodyAt (h : Header) (mid last : St) : Prop where
  keep : Stable mid last
  res : ∀ {sp}, Syntax.Inside h.2.span sp → ∀ cx : Cx,
    {cx with st := last}.resAtRec 0 sp = {cx with st := mid}.resAtRec 0 sp
  ty : ∀ {sp}, Syntax.Inside h.2.span sp → ∀ cx : Cx,
    {cx with st := last}.tyAtRec 0 sp = {cx with st := mid}.tyAtRec 0 sp

theorem Result.at_header (r : p.Result g f src id st checked last)
    (mem : h ∈ f.ast.items.flatMap headers) :
    ∃ (c : CoveredBody h) (t : St) (hs : List Header), LoopReady src.layout id (h :: hs) t ∧
      BodyAt h (c.finish id t) last := by
  obtain ⟨c, t, hs, ready, stable, reads⟩ := r.site h mem
  exact ⟨c, t, hs, ready, stable, fun {_} pos cx => (reads _ pos cx).1,
    fun {_} pos cx => (reads _ pos cx).2.1⟩

theorem BodyAt.action {s : Schema} {next : Bool} {c : CoveredBody h} {hs : List Header}
    (atBody : BodyAt h (c.finish id st) last) (a : Active h id next)
    (ready : LoopReady s id (h :: hs) st) :
    Reads h (c.finish id st) (context next h last) := by
  let cx := context next h last
  have state : cx.st = last := (context_frame next h last).1
  have unit : cx.unit = 0 := (context_frame next h last).2
  have eq : {cx with st := last} = cx := by rw [← state]
  obtain ⟨ty, res⟩ := a.mono c st
  have clear := ready.clear h (.head _)
  constructor
  · intro sp pos
    have read := atBody.ty pos cx
    rw [eq] at read
    change cx.tyAtRec cx.unit sp = _
    rw [unit, read, Cx.tyAtRec]
    simp only [ty, (clear sp pos).monoTy]
    rfl
  · intro sp pos
    have read := atBody.res pos cx
    rw [eq] at read
    change cx.resAtRec cx.unit sp = _
    rw [unit, read, Cx.resAtRec]
    simp only [res, (clear sp pos).monoRes]
    rfl

theorem BodyAt.comparison {a : NamedLt} (atBody : BodyAt h mid last)
    (saved : a.Recorded id h mid) (pos : a.Positions h.2.span) :
    a.Recorded id h last :=
  let cx := NamedLt.context h last
  ⟨by rw [atBody.keep.defs]; exact saved.definition,
    (atBody.res pos.base.pathSpan cx).trans saved.name,
    (atBody.ty pos.base.span cx).trans saved.base,
    (atBody.ty pos.proj cx).trans saved.proj,
    (atBody.ty pos.rhs cx).trans saved.rhs,
    (atBody.ty pos.root cx).trans saved.root⟩

end Pipeline.Surface.Tr.Fragment.Positions
