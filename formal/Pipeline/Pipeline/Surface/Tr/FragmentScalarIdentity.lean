import Pipeline.Surface.Tr.FragmentScalarPins
import Pipeline.Surface.Tr.FragmentWitness

/-! # Experimental #273, identity of the two scalar exports -/

namespace Pipeline.Surface.Tr.Fragment.ScalarExport
open _root_.Surface

/-- Same constructor term as the scalar preservation case. No dependencies
on the preservation proofs or on the reader. -/
def request (q : Int) : Graph :=
  let add := Expr.mk (.binary .add (Witness.field 128) (.mk (.int 1) ⟨137,138⟩)) ⟨128,138⟩
  let sum := Expr.mk (.binary .add add (.mk (.int 1) ⟨141,142⟩)) ⟨128,142⟩
  let ss := [
    Stmt.let_ (.mk (.path (Witness.path "x" 122)) ⟨122,123⟩) none sum ⟨118,143⟩,
    Stmt.let_ (.mk (.path (Witness.path "x" 149)) ⟨149,150⟩) none (.mk (.int q) ⟨153,154⟩) ⟨145,155⟩]
  let e := Witness.ret 168 178 (Witness.ref "x" 175)
  let i := Witness.methods "val"
  Witness.withMethods { i with items := i.items.map fun f =>
    if f.name.text == "step" then { f with body := .mk ss e ⟨112,233⟩ } else f }

def literal (primary : Bool) : Int := if primary then 2 else 1

theorem primary_read : Reader.read.run ((chunks true).flatMap Chunk.chars) =
    some (⟨request 2,"demo","S::safe"⟩,[]) := by rfl

theorem control_read : Reader.read.run ((chunks false).flatMap Chunk.chars) =
    some (⟨request 1,"demo","S::safe"⟩,[]) := by rfl

theorem decode_of_read {xs : List Chunk} {out : Export}
    (run : Reader.read.run (xs.flatMap Chunk.chars) = some (out,[])) :
    decode (text xs) = some out := by
  unfold decode
  rw [characters,run]

theorem exact_export (primary : Bool) :
    decode (pinned primary) = some ⟨request (literal primary),"demo","S::safe"⟩ := by
  cases primary
  · exact decode_of_read control_read
  · exact decode_of_read primary_read

def decodeBytes (bytes : ByteArray) : Option Export :=
  (String.fromUTF8? bytes).bind decode

theorem decode_utf8 (s : String) : decodeBytes s.toUTF8 = decode s := by
  unfold decodeBytes String.fromUTF8?
  rw [dite_eq_left (show s.toUTF8.IsValidUTF8 from s.isValidUTF8)]
  rfl

def bytes (primary : Bool) := (pinned primary).toUTF8

theorem exact_bytes (primary : Bool) :
    decodeBytes (bytes primary) = some ⟨request (literal primary),"demo","S::safe"⟩ :=
  (decode_utf8 (pinned primary)).trans (exact_export primary)

/-- Consumers can rewrite with this equality directly. File, module,
inventory-independent graph fields and every nested span are included. -/
def graphOf (b : ByteArray) := (decodeBytes b).map Export.graph

theorem graph_eq (primary : Bool) :
    graphOf (bytes primary) = some (request (literal primary)) := by
  unfold graphOf
  rw [exact_bytes]
  rfl

theorem request_injective {i j : Int} (h : request i = request j) : i = j := by
  cases h
  rfl

theorem request_iff (primary : Bool) (q : Int) :
    graphOf (bytes primary) = some (request q) ↔ q = literal primary := by
  rw [graph_eq,Option.some.injEq]
  exact ⟨fun h => (request_injective h).symm,fun h => congrArg request h.symm⟩

theorem no_swap (primary : Bool) :
    graphOf (bytes primary) ≠ some (request (literal (!primary))) := by
  rw [Ne,request_iff]
  cases primary <;> decide

theorem distinct : bytes true ≠ bytes false := by
  intro h
  exact no_swap true ((congrArg graphOf h).trans (graph_eq false))

/-- Use the independent source judgment on the graph identified by the
bytes. Report all selections, including the constraint and invariant. -/
theorem selected (primary : Bool) :
    ∃ g src, graphOf (bytes primary) = some g ∧ Valid g "demo" src ∧
      src.size.nodes = 58 ∧ src.size.depth = 9 ∧
      src.init.path = ["S","start"] ∧ src.next.path = ["S","step"] ∧
      src.constraint.path = ["S","allowed"] ∧ src.invariant.path = ["S","safe"] := by
  have ok : ((bounded (request (literal primary)) "demo").map fun s =>
      s.size.nodes == 58 && s.size.depth == 9 && s.init.path == ["S","start"] &&
      s.next.path == ["S","step"] && s.constraint.path == ["S","allowed"] &&
      s.invariant.path == ["S","safe"]) = some true := by
    cases primary <;> decide +kernel
  obtain ⟨s,v,eq⟩ := Option.map_eq_some_iff.mp ok
  simp only [Bool.and_eq_true,beq_iff_eq,and_assoc] at eq
  exact ⟨_,s,graph_eq primary,bounded_iff.mp v,eq⟩

end Pipeline.Surface.Tr.Fragment.ScalarExport
