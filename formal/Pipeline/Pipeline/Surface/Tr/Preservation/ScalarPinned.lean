import Pipeline.Surface.Tr.FragmentScalarIdentity
import Pipeline.Surface.Tr.Preservation.ScalarVerdict

/-! # Experimental #249/#273, the two scalar source exports

The total reader consumes the pinned UTF-8 bytes, including the request
inventory. Recognition of external IR text remains a separate premise.
-/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases.ScalarDemo.Pinned
open ScalarExport (bytes decodeBytes literal)
open Export (context)

theorem same_request (q : Int) : ScalarExport.request q = request q := rfl

theorem selection (primary : Bool) (q : Int) (model name : String) :
    decodeBytes (bytes primary) = some ⟨request q,model,name⟩ ↔
      q = literal primary ∧ model = "demo" ∧ name = "S::safe" := by
  rw [ScalarExport.exact_bytes,← same_request q,Option.some.injEq,ScalarExport.Export.mk.injEq]
  exact ⟨fun ⟨g,m,n⟩ => ⟨(ScalarExport.request_injective g).symm,m.symm,n.symm⟩,
    fun ⟨g,m,n⟩ => ⟨congrArg ScalarExport.request g.symm,m.symm,n.symm⟩⟩

/-- Check the requested inventory before running the actual translator.
The invariant is qualified in the inventory and unqualified in TFull. -/
def translate (input : ByteArray) (model name : String) : Option TFull := do
  let e ← decodeBytes input
  guard (e.model = model ∧ e.invariant = name)
  (accept e.graph model).toOption

theorem wrong_request (primary : Bool) {model name : String}
    (wrong : model ≠ "demo" ∨ name ≠ "S::safe") :
    translate (bytes primary) model name = none := by
  have bad : ¬ ("demo" = model ∧ "S::safe" = name) := by
    rintro ⟨rfl,rfl⟩
    simp at wrong
  simp [translate,ScalarExport.exact_bytes,guard,bad]

structure Result (primary : Bool) (p : SpockIR.Program) (src : Source) (t : TFull) : Prop where
  read : decodeBytes (bytes primary) = some ⟨request (literal primary),"demo","S::safe"⟩
  accepted : accept (request (literal primary)) "demo" = .ok t
  translated : translate (bytes primary) "demo" "S::safe" = some t
  link : Family p (literal primary) src t
  named : t.invNames = ["safe"]
  replay : Pipeline.Witness.replayNamedInvC t.model.M [.int (literal primary),.int 0] 0 = primary
  safe : Pipeline.SafeC t.model.M ↔ primary = false
  source : (∀ r, sourceReach src r → predicate src.layout src.invariant r = some true) ↔
    primary = false
  typed : (∀ s, typedReach t.model.M s →
    t.model.M.allOf (Pipeline.Model.env s) t.model.M.invs = some true) ↔ primary = false
  exported : (∀ s, (context p).Reach s → (context p).predicate 1 s = .ok true) ↔
    primary = false

/-- Both verdicts use the very same source and accepted model as the
reset, admitted expansions and constrained IR transport in the family. -/
theorem both (primary : Bool) :
    ∃ src t, Result primary (Export.fixture (literal primary)) src t := by
  obtain ⟨g,src,eq,v,_⟩ := ScalarExport.selected primary
  rw [ScalarExport.graph_eq,same_request,Option.some.injEq] at eq
  subst g
  obtain ⟨t,h⟩ := family v
  obtain ⟨_,_,_,_,_,_,_,ok,_⟩ := h.link.scalar.accepted
  have read := (selection primary _ _ _).mpr ⟨rfl,rfl,rfl⟩
  have small : literal primary < 2 ↔ primary = false := by cases primary <;> decide
  obtain ⟨s,m,i⟩ := h.named
  refine ⟨src,t,read,ok,?_,h,h.link.scalar.names,h.replay.2.2.trans ?_,h.safe.trans small,
    s.trans small,m.trans small,i.trans small⟩
  · simp [translate,read,guard,ok,Except.toOption]
  · cases primary <;> decide

/-- The same decoded program cannot transport both requests, independently
of which reader produced it. Only the reset expansion is needed. -/
theorem Result.unique {p : SpockIR.Program} {primary other : Bool}
    {x y : Source} {t u : TFull} (a : Result primary p x t) (b : Result other p y u) :
    primary = other := by
  have edge := a.link.first.2.2.1.symm.trans b.link.first.2.2.1
  simp [Export.state] at edge
  revert edge
  cases primary <;> cases other <;> decide

/-- Even matching model and invariant names do not suffice. The admitted
successor of reset distinguishes the two recognized programs. -/
theorem paired_iff (primary other : Bool) {ir : String}
    (pass : Export.check ir = some (literal other)) :
    (∃ p src t, Export.decode ir = .ok p ∧ Result primary p src t) ↔ primary = other := by
  constructor
  · rintro ⟨p,src,t,decoded,a⟩
    have eq := Except.ok.inj (decoded.symm.trans (Export.checked.mp pass))
    subst p
    obtain ⟨_,_,b⟩ := both other
    exact a.unique b
  · rintro rfl
    obtain ⟨src,t,a⟩ := both primary
    exact ⟨_,src,t,Export.checked.mp pass,a⟩

end Pipeline.Surface.Tr.Fragment.Preservation.Cases.ScalarDemo.Pinned
