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

def graphAt (req : InputFile) (ss : List SStmt) (e : SExpr) : Graph :=
  methodsAt req (implementation ss e)

def graph (ss : List SStmt) (e : SExpr) := graphAt .demo ss e

theorem original_graph (ss e) : graph ss e = withMethods (implementation ss e) := rfl

/-- Moving the file and model token preserves bounded source admission.
No checker result is transported. -/
theorem bounded_at (req : InputFile) (ss e) :
    bounded (graphAt req ss e) req.key = bounded (graph ss e) "demo" :=
  bounded_methods req _

theorem reselect (req : InputFile) {ss e src} (v : Valid (graph ss e) "demo" src) :
    Valid (graphAt req ss e) req.key src := by
  rwa [← bounded_iff, bounded_at, bounded_iff]

/-- Only the source selection is shared. The checker must run on the
original input, including its own file name and model token. -/
theorem template {req ss e src} (v : Valid (graphAt req ss e) req.key src) :
    Valid (withMethods (implementation ss e)) "demo" src :=
  method_template v

def result (lo : Nat) (n : Int) := ret lo (lo+10) (.mk (.int n) ⟨lo+7,lo+8⟩)

def strict : SExpr :=
  .mk (.binary .lt (field 128) (.mk (.int 0) ⟨137,138⟩)) ⟨128,138⟩

def guardedFor (req : InputFile) (e : SExpr) := graphAt req [.require e ⟨119,178⟩] (result 185 1)
def guarded (e : SExpr) := guardedFor .demo e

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

def observed (g : Graph) (n : Int) (out : Raw) (name : String := "demo") : Prop :=
  ∃ src, Valid g name src ∧ successors src (row "n" n) = out

theorem observed_iff {name : String} {g : Graph} {n : Int} {out : Raw} :
    observed g n out name ↔ (bounded g name).map (fun s => successors s (row "n" n)) = some out := by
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
