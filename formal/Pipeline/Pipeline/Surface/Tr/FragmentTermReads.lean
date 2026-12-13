import Pipeline.Surface.Tr.FragmentTermLayout

/-! # Experimental F0019 / #248, selected body reads after model lowering -/

namespace Pipeline.Surface.Tr.Fragment.Inventory
open _root_.Surface _root_.Surface.Check Witness.Action
open Positions (BodyAt)

variable {f : SourceFile} {s : Schema} {src : Source} {b : Binding} {id : Nat} {checked last : St}
  {h : Header} {c : CoveredBody h}

/-- Keep the exact declaration key when a named state parameter is
bound to self. The synthetic tables are indexed by this key. -/
theorem context_key (next : Bool) (h : Header) (last : St) :
    (context next h last).key = headerKey h := by
  cases next
  · rfl
  simp only [context, ↓reduceIte, NamedLt.bound, Cx.bindState]
  split <;> rfl

theorem action_hits {next : Bool} {hs : List Header} {st : St}
    (a : Shape h id next) (ready : LoopReady s id (h :: hs) st)
    (body : BodyAt h (c.finish id st) last) :
    Hits h (c.finish id st) (context next h last) := by
  cases syn : lawCopy h.1 h.2 with
  | false => exact (body.action ⟨a.act, syn, a.arity⟩ ready).hits syn
  | true =>
    let cx := context next h last
    have state : cx.st = last := (context_frame next h last).1
    have unit : cx.unit = 0 := (context_frame next h last).2
    have key : cx.key = headerKey h := context_key next h last
    have eq : {cx with st := last} = cx := by rw [← state]
    constructor
    · intro p v pos hit
      have read := body.ty pos cx
      rw [eq] at read
      change cx.tyAtRec cx.unit p = _
      rw [unit, read, Cx.tyAtRec]
      rw [ite_eq_left syn] at hit
      simp only [key, hit]
      rfl
    · intro p v pos hit
      have read := body.res pos cx
      rw [eq] at read
      change cx.resAtRec cx.unit p = _
      rw [unit, read, Cx.resAtRec]
      rw [ite_eq_left syn] at hit
      simp only [key, hit]
      rfl

/-- Reads of any declaration at its exit state survive both the
remaining bodies and all request writes. -/
theorem body_at {mid : St} (mem : h ∈ f.ast.items.flatMap headers)
    (earlier : Earlier h.2.span.hi mid checked) (keep : Stable checked last)
    (reads : Positions.BodyReads f checked last) : BodyAt h mid last := by
  have fn : h.2 ∈ f.ast.items.flatMap Syntax.functions := by
    obtain ⟨item, present, found⟩ := List.mem_flatMap.mp mem
    refine List.mem_flatMap.mpr ⟨item, present, ?_⟩
    cases item <;> simp only [headers, Syntax.functions] at * <;> try contradiction
    · obtain ⟨a, ha, pair⟩ := List.mem_map.mp found
      cases pair
      exact ha
    · rw [List.mem_singleton.mp found]
      exact .head _
  refine ⟨earlier.toStable.trans keep,?_,?_⟩
  · intro p pos cx
    have lt := Nat.lt_of_lt_of_le pos.2.1 pos.2.2
    refine (reads _ fn p pos cx).1.trans ?_
    simp only [Cx.resAtRec, earlier.monoRes p lt, earlier.res p lt]
  · intro p pos cx
    have lt := Nat.lt_of_lt_of_le pos.2.1 pos.2.2
    refine (reads _ fn p pos cx).2.1.trans ?_
    simp only [Cx.tyAtRec, earlier.monoTy p lt, earlier.ty p lt]

/-- The visit selected by the same path as the independent request.
This works for both free declarations and methods. -/
theorem Chosen.visit (pick : Chosen f src b)
    (sites : ∀ k ∈ f.ast.items.flatMap headers, ∃ d, Witness.Site src.layout id k d checked)
    (keep : Stable checked last) (reads : Positions.BodyReads f checked last) :
    ∃ (o : Option Ident) (d : CoveredBody (o, b.decl)) (t : St) (hs : List Header),
      headerKey (o,b.decl) = "::".intercalate b.path ∧
      LoopReady src.layout id ((o,b.decl) :: hs) t ∧ BodyAt (o,b.decl) (d.finish id t) last := by
  obtain ⟨o, mem, path⟩ := pick.header
  obtain ⟨d, ⟨t, hs, ready, earlier⟩⟩ := sites _ mem
  refine ⟨o,d,t,hs,?_,ready,body_at mem earlier keep reads⟩
  rw [← path]
  cases o <;> rfl

end Pipeline.Surface.Tr.Fragment.Inventory
