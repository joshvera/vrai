import Pipeline.Surface.Tr.Preservation.Next

/-!
# Experimental #249, bounded discriminators

These are synthetic parsed trees with disjoint spans in #248's witness
file. No proposition here asserts a parser or exporter produced them.
-/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases
open _root_.Surface
open Witness (ident path ref field ret methods withMethods)

def implementation (ss : List SStmt) (e : SExpr) : ImplItem :=
  let i := methods "val"
  { i with items := i.items.map fun f =>
      if f.name.text == "step" then { f with body := .mk ss e ⟨112,233⟩ } else f }

def graph (ss : List SStmt) (e : SExpr) := withMethods (implementation ss e)

def result (lo : Nat) (n : Int) := ret lo (lo+10) (.mk (.int n) ⟨lo+7,lo+8⟩)

def strict : SExpr :=
  .mk (.binary .lt (field 128) (.mk (.int 0) ⟨137,138⟩)) ⟨128,138⟩

def guarded (e : SExpr) := graph [.require e ⟨119,178⟩] (result 185 1)

def overflow : SExpr :=
  let sum := _root_.Surface.Expr.mk (.binary .add (.mk (.int 9223372036854775807) ⟨141,160⟩)
    (.mk (.int 1) ⟨163,164⟩)) ⟨141,164⟩
  .mk (.binary .lt sum (.mk (.int 0) ⟨167,168⟩)) ⟨141,168⟩

def branch (e : SExpr) : SExpr :=
  .mk (.block (.mk [.require e ⟨133,169⟩] (result 171 2) ⟨131,183⟩)) ⟨131,183⟩

def choice (arms : List SExpr) : SExpr := .mk (.any [] (.arms arms)) ⟨114,230⟩

def mixed := choice [result 119 1, branch overflow]

def disabled := branch (.mk (.bool false) ⟨141,146⟩)

def matching (tag : String) : SExpr :=
  .mk (.match_ (ref tag 121) [
    .mk (.mk (.path (path "A" 125)) ⟨125,126⟩) disabled ⟨125,183⟩,
    .mk (.mk .wild ⟨189,190⟩) (result 194 1) ⟨189,204⟩]) ⟨115,207⟩

def observed (g : Graph) (n : Int) (out : Raw) : Prop :=
  ∃ src, Valid g "demo" src ∧ successors src (row "n" n) = out

theorem observed_iff {g : Graph} {n : Int} {out : Raw} :
    observed g n out ↔ (bounded g "demo").map (fun s => successors s (row "n" n)) = some out := by
  simp only [observed, ← bounded_iff, Option.map_eq_some_iff]

theorem strict_boundary :
    observed (guarded strict) 0 ([], false) ∧
    observed (guarded strict) (-1) ([row "n" 1], false) := by
  simp only [observed_iff]
  decide +kernel

theorem mixed_error : observed (graph [] mixed) 0 ([row "n" 1], true) := by
  rw [observed_iff]
  decide +kernel

theorem first_arm :
    observed (graph [] (matching "A")) 0 ([], false) ∧
    observed (graph [] (matching "B")) 0 ([row "n" 1], false) := by
  simp only [observed_iff]
  decide +kernel

end Pipeline.Surface.Tr.Fragment.Preservation.Cases
