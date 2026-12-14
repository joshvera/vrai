import Pipeline.Surface.Tr.Preservation.ScalarIRCapture

/-! # Experimental #249/#273, check a supplied pair of scalar exports

Both byte arrays go through the restricted total readers. Recognition is
of the decoded values. Source spans are fixed, including [153,154) for q.
The IR reader consumes spans and files but Program does not retain them.
-/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases.ScalarDemo.BytePair

/-- Expand the same graph constructor as the source pins into a pattern.
Only the literal varies. The equality in the result obliges the match to
account for all the fields, including the nested spans. -/
@[match_pattern] private def shape (q : Int) := ScalarExport.request q

private def extract (g : _root_.Surface.Graph) : Option { q : Int // g = request q } :=
  match g with
  | shape q => some ⟨q,rfl⟩
  | _ => none

def recover (g : _root_.Surface.Graph) : Option Int := (extract g).map Subtype.val

theorem exact_source {g : _root_.Surface.Graph} {q : Int} :
    recover g = some q ↔ g = request q := by
  constructor
  · intro h
    obtain ⟨⟨_,hk⟩,_,eq⟩ := Option.map_eq_some_iff.mp h
    exact hk.trans (congrArg request eq)
  · rintro rfl
    rfl

structure Verdict where
  q : Int
  safe : Bool
  deriving BEq, Repr

/-- None is refusal. A successful false verdict reports a named violation.
Both readers support unsigned decimal literals of at most nine digits.
The explicit range check also ensures room for both checked increments. -/
def check (source ir : ByteArray) : Option Verdict := do
  let e ← ScalarExport.decodeBytes source
  guard (e.model = "demo" ∧ e.invariant = "S::safe")
  let q ← recover e.graph
  let p ← IRReader.decode ir
  let k ← Export.literal p
  guard (q = k ∧ 0 ≤ q ∧ q ≤ 999999999)
  return ⟨q,decide (q < 2)⟩

theorem check_iff {source ir : ByteArray} {q : Int} {safe : Bool} :
    check source ir = some ⟨q,safe⟩ ↔
      ScalarExport.decodeBytes source = some ⟨request q,"demo","S::safe"⟩ ∧
      IRReader.decode ir = some (Export.fixture q) ∧
      (0 ≤ q ∧ q ≤ 999999999) ∧ safe = decide (q < 2) := by
  have passed (a : Prop) [Decidable a] (u : Unit) : (guard a : Option Unit) = some u ↔ a := by
    cases u
    by_cases h : a <;> simp [guard,h]
  simp only [check,Option.bind_eq_bind,Option.bind_eq_some_iff,passed,exact_source,
    Export.exact_program,Option.pure_def,Option.some.injEq,Verdict.mk.injEq]
  constructor
  · rintro ⟨⟨g,m,n⟩,read,_,⟨rfl,rfl⟩,x,hg,p,decode,k,hp,_,⟨rfl,range⟩,rfl,rfl⟩
    change g = request x at hg
    subst g p
    exact ⟨read,decode,range,rfl⟩
  · rintro ⟨read,decode,range,rfl⟩
    exact ⟨_,read,(),⟨rfl,rfl⟩,q,rfl,_,decode,q,rfl,(),⟨rfl,range⟩,rfl,rfl⟩

/-- One accepted model for all readings. The named replay uses newest
state first. The retained constraint admits the endpoint and its loop. -/
structure Evidence (source ir : ByteArray) (v : Verdict) (src : Source) (t : TFull) : Prop where
  input : ScalarExport.decodeBytes source = some ⟨request v.q,"demo","S::safe"⟩
  program : IRReader.decode ir = some (Export.fixture v.q)
  valid : Valid (request v.q) "demo" src
  accepted : accept (request v.q) "demo" = .ok t
  translated : Pinned.translate source "demo" "S::safe" = some t
  named : t.invNames = ["safe"]
  link : Family (Export.fixture v.q) v.q src t
  room : i64 (v.q+1) = true ∧ i64 (v.q+1+1) = true
  last : Export.AtState (Export.fixture v.q) v.q src t v.q v.safe
  safe : Pipeline.SafeC t.model.M ↔ v.safe = true
  replay : Pipeline.Witness.replayNamedInvC t.model.M [.int v.q,.int 0] 0 = !v.safe
  sourceHolds : (∀ r, sourceReach src r → predicate src.layout src.invariant r = some true) ↔
    v.safe = true
  typedHolds : (∀ s, typedReach t.model.M s →
    t.model.M.allOf (Pipeline.Model.env s) t.model.M.invs = some true) ↔ v.safe = true
  irHolds : (∀ s, (Export.context (Export.fixture v.q)).Reach s →
    (Export.context (Export.fixture v.q)).predicate 1 s = .ok true) ↔ v.safe = true

theorem sound {source ir : ByteArray} {v : Verdict} (hit : check source ir = some v) :
    ∃ src t, Evidence source ir v src t := by
  obtain ⟨q,safe⟩ := v
  obtain ⟨read,decode,⟨lo,hi⟩,rfl⟩ := check_iff.mp hit
  have fit : i64 q = true := by simp [i64]; omega
  have bound : q ≤ SpockIR.i64max - 2 := by unfold SpockIR.i64max; omega
  obtain ⟨src,valid⟩ := (valid_iff q).mpr fit
  obtain ⟨t,h⟩ := family valid
  obtain ⟨_,_,_,_,_,_,_,ok,_⟩ := h.link.scalar.accepted
  have small : q < 2 ↔ decide (q < 2) = true := by simp
  obtain ⟨s,m,i⟩ := h.named
  refine ⟨src,t,read,decode,valid,ok,?_,h.link.scalar.names,h,(room fit).mpr bound,h.last bound,
    h.safe.trans small,h.replay.2.2.trans ?_,s.trans small,m.trans small,i.trans small⟩
  · simp [Pinned.translate,read,guard,ok,Except.toOption]
  · exact decide_not

/-- Evaluate both original pairs and both swaps. -/
theorem captures (primary other : Bool) :
    check (ScalarExport.bytes primary) (IRCapture.bytes other) =
      if primary = other then some ⟨ScalarExport.literal primary,!primary⟩ else none := by
  unfold check
  rw [ScalarExport.exact_bytes,Pinned.same_request,IRCapture.exact_bytes]
  have found := exact_source.mpr (rfl : request (ScalarExport.literal primary) = _)
  simp only [Option.bind_eq_bind,Option.bind_some,found]
  cases primary <;> cases other <;> rfl

end Pipeline.Surface.Tr.Fragment.Preservation.Cases.ScalarDemo.BytePair
