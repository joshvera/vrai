import Pipeline.Surface.Tr.Preservation.Direct
import Pipeline.Surface.Tr.Preservation.GuardedSeries

/-! # Experimental #249, deriving each alternative from its source check -/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases.ChoiceList
open _root_.Surface LocalTail
open Mixed (write)

/-- At the outer choice the checker has taken two steps from 100000.
The offset 99968 lets the existing block and return rules account for
their own costs. Each arm starts with source depth 15 and translation
fuel 996 after the outer let and choice. -/
structure Checked (e : SExpr) (w : Writes) : Prop where
  fit : Fits e.sp w
  run : ∀ {s h id st}, Recording.Slots s h id st w.types → Nested.Available ["x"] [] st →
    (Check.stepBranchAt (99968+30) e (.def_ id)).run st =
      .ok ((),write id (headerKey h) st w.types w.names)
  form : ∀ {id cx Δ}, Visible [("x",.int)] cx Δ → cx.fn = "step" →
    Mixed.Reads id cx w.types → NumericSites cx → Mixed.Names cx w.names →
    Preservation.Body id "n" cx Δ 15 996 [] e

variable {s : Schema} {e : SExpr} {w : Writes}

theorem Checked.ofAt (a : CheckedAt 99968 15 996 e w) : Checked e w :=
  ⟨a.fit,a.run,a.form⟩

theorem Checked.block {p b} (fit : Fits p w) (a : Levels.Layer 99968 14 994 b w) :
    Checked (blockAt p b) w := by
  exact .ofAt (.block fit a)

theorem guarded_checked {lo pos l r sp n} (test : Test "x" (.mk (.binary .lt l r) sp) w n)
    (loc : Syntax.Located ⟨lo,pos⟩ (.mk (.binary .lt l r) sp))
    (inside : Syntax.Inside ⟨143,230⟩ ⟨lo,pos+11⟩)
    (input : Input s (guardedRead lo pos (.mk (.binary .lt l r) sp))) :
    Checked (guardedRead lo pos (.mk (.binary .lt l r) sp)) (w.thenWrite (localResult pos)) := by
  exact .ofAt (guarded_checked_at (j := 0) test loc inside input rfl rfl rfl)

theorem bind_checked {lo pos flat n} (tree : Operand e w flat n) (bare : Unambiguous e)
    (loc : Syntax.Located ⟨lo,pos⟩ e) (inside : Syntax.Inside ⟨143,230⟩ (compute lo pos e).sp)
    (enums : s.enums = [("E",["A","B"])]) (input : Input s (compute lo pos e)) :
    Checked (compute lo pos e) (w.thenWrite (localResult pos)) := by
  exact .ofAt (bind_checked_at (j := 0) tree bare loc inside enums input rfl rfl rfl)

theorem nestedStatements {g start ss qs}
    (shape : start+4*qs.length ≤ 168 → Statements g ss (start+4*qs.length) w)
    (enums : s.enums = [("E",["A","B"])]) (lower : 143 ≤ start)
    (room : qs.length ≤ 2 → start+4*qs.length ≤ 168) (input : Input s (nestedAt start ss qs)) :
    qs.length ≤ 2 ∧ Checked (nestedAt start ss qs) (Levels.marks start w qs) := by
  unfold nestedAt at input
  obtain ⟨_,hit,depth⟩ := input.block
  obtain ⟨bound,fit,layer⟩ := Levels.descendStatements (qs := qs) (i := 0) (lo := start) (m := 99968)
    (k := 994) shape enums Aligned.start hit (by omega) lower (by simpa) rfl rfl rfl
  exact ⟨by omega,Checked.block fit layer⟩

theorem nested_checked {start ss qs} (shape : Series ss (start+4*qs.length) w)
    (enums : s.enums = [("E",["A","B"])]) (lower : 143 ≤ start)
    (room : qs.length ≤ 2 → start+4*qs.length ≤ 168) (input : Input s (nestedAt start ss qs)) :
    qs.length ≤ 2 ∧ Checked (nestedAt start ss qs) (Levels.marks start w qs) := by
  exact nestedStatements (g := false) (Statements.of_series shape) enums lower room input

theorem guarded_nested_checked {start ss qs} (shape : Guarded ss (start+4*qs.length) w)
    (enums : s.enums = [("E",["A","B"])]) (lower : 143 ≤ start)
    (input : Input s (nestedAt start ss qs)) :
    qs.length ≤ 2 ∧ Checked (nestedAt start ss qs) (Levels.marks start w qs) := by
  exact nestedStatements (g := true) (fun _ => shape) enums lower
    (fun _ => Nat.le_of_lt shape.room) input

theorem Arm.checked (shape : Arm e w) (enums : s.enums = [("E",["A","B"])])
    (field : s.fields.lookup "n" = some .int)
    (inside : Syntax.Inside ⟨143,230⟩ e.sp) (input : Input s e) : Checked e w := by
  cases shape with
  | read pos =>
    exact .ofAt ((Leaf.read pos).checked (j := 0) enums field inside input rfl rfl rfl)
  | literal pos n =>
    exact .ofAt ((Leaf.literal pos n).checked (j := 0) enums field inside input rfl rfl rfl)
  | localChoice p inner =>
    have wide := inner.width (by simp)
    change Syntax.Inside ⟨143,230⟩ p at inside
    have first := InputAt.children (j := 0) (d := 14) (p := p) (s := s) input
    have arms := inner.scoped (j := 1) (d := 14) (m := 99966) (k := 994) enums field
      Aligned.start Earlier.start (Nat.le_trans inside.1 (Nat.le_succ _)) inside.2.2
      first.2.2 (by decide) (by decide) (by decide) (by omega)
    have arm := arms.choice (p := p) (by omega)
    exact ⟨arm.fit,arm.run,arm.form⟩
  | lexical z ok pre room =>
    have arm := ScopedArm.namedIn (j := 0) (m := 99968) (d := 15) (k := 996) ok pre room
      enums (.inr field) Aligned.start Earlier.start inside.1 inside.2.2 input
      (by decide) (by decide) (by decide) (by omega)
    exact ⟨arm.fit,arm.run,arm.form⟩
  | direct p inner =>
    have wide := inner.width (by simp)
    change Syntax.Inside ⟨143,230⟩ p at inside
    have first := InputAt.children (j := 0) (d := 14) (p := p) (s := s) input
    have arms := inner.checked (m := 99966) (k := 994) enums field
      (Nat.le_trans inside.1 (Nat.le_succ _)) inside.2.2 first.2.2 rfl rfl rfl
    exact .ofAt (arms.choice (p := p) (by omega))
  | after p inner pre room =>
    have wide := inner.width (by simp)
    have arm := ScopedArm.after (j := 0) (m := 99968) (d := 15) (k := 996) p pre
      (by omega) room (inner.scoped enums field) enums Aligned.start inside.1 inside.2.2
      input (by decide) (by decide) (by decide) (by omega)
    exact ⟨arm.fit,arm.run,arm.form⟩
  | named z ok pre room =>
    exact .ofAt ((Leaf.named z ok pre room).checked (j := 0) enums field inside input rfl rfl rfl)
  | sequence shape room =>
    exact .ofAt ((Leaf.sequence shape room).checked (j := 0) enums field inside input rfl rfl rfl)
  | prefixed shape =>
    obtain ⟨fit,layer⟩ := shape.layer enums inside.1 input
    exact Checked.block fit layer
  | requireSeries test loc rest =>
    obtain ⟨fit,layer⟩ := guarded_layer test loc rest enums inside.1 input
    exact Checked.block fit layer
  | requireLt test loc => exact guarded_checked test loc inside input
  | bind tree bare loc => exact bind_checked tree bare loc inside enums input
  | guarded start qs shape =>
    exact (guarded_nested_checked (start := start) (qs := qs) shape enums inside.1 input).2
  | nested qs shape =>
    exact (nested_checked (start := 143) (qs := qs) shape enums (by decide) (by omega) input).2
  | placed start qs shape room =>
    exact (nested_checked (start := start) (qs := qs) shape enums inside.1 (fun _ => room) input).2

end Pipeline.Surface.Tr.Fragment.Preservation.Cases.ChoiceList
