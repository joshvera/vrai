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

/-- Normalize the outer syntax to the four nonempty DirectIn cases.
The fixed-start Series may be empty, so its room comes from the end
of the enclosing block. All other conversions are independent of size. -/
theorem Arm.casesIn (shape : Arm e w) (bound : e.sp.hi ≤ 230)
    {motive : SExpr → Writes → Prop}
    (leaf : ∀ {e w}, Leaf e w → motive e w)
    (named : ∀ {lo pos hi ss w ns z}, LocalName z →
      PrefixIn pos (nameResult z pos) ["x"] ns ss lo w → nameEnd z pos < hi →
      motive (blockAt ⟨lo,hi⟩ (ss,readName z pos)) w)
    (fork : ∀ (p : Span) {a as w}, DirectIn ["x"] (p.lo+1) p.hi (a::as) w →
      motive (anyAt p (a::as)) w)
    (after : ∀ (p : Span) {lo hi ss a as ns u w}, PrefixIn p.lo u ["x"] ns ss lo w →
      DirectIn ns (p.lo+1) p.hi (a::as) u → p.hi < hi →
      motive (blockAt ⟨lo,hi⟩ (ss,anyAt p (a::as))) w) : motive e w := by
  cases shape with
  | read pos => exact leaf (.read pos)
  | literal pos n => exact leaf (.literal pos n)
  | bind tree bare loc => exact leaf (.bind tree bare loc)
  | requireLt test loc => exact leaf (.requireLt test loc)
  | sequence shape room => exact leaf (.sequence shape room)
  | named z ok pre room => exact leaf (.named z ok pre room)
  | lexical _ ok pre room => exact named ok pre room
  | direct p inner => exact fork p (inner.inScope ["x"])
  | localChoice p inner => exact fork p inner
  | after p inner pre room =>
    obtain ⟨ns,indexed⟩ := pre.inScope ["x"]
    exact after p indexed (inner.inScope ns) room
  | prefixed shape => exact leaf (.sequence shape.atReturn (by decide))
  | @requireSeries lo stmt _ _ _ _ _ _ _ test loc rest =>
    exact leaf (.sequence (Guarded.test (stmt := stmt) test loc rest).atReturn (by decide))
  | guarded start qs shape => exact leaf (.levels start qs shape)
  | placed start qs shape room => exact leaf (.levels start qs (Statements.of_series shape room))
  | nested qs shape =>
    change Levels.stop qs.length ≤ 230 at bound
    unfold Levels.stop at bound
    exact leaf (.levels 143 qs (Statements.of_series shape (by omega)))

theorem Arm.checked (shape : Arm e w) (enums : s.enums = [("E",["A","B"])])
    (field : s.fields.lookup "n" = some .int)
    (inside : Syntax.Inside ⟨143,230⟩ e.sp) (input : Input s e) : Checked e w := by
  have bound : e.sp.hi ≤ 230 := inside.2.2
  revert inside input
  refine shape.casesIn bound (motive := fun e w =>
    Syntax.Inside ⟨143,230⟩ e.sp → Input s e → Checked e w) ?_ ?_ ?_ ?_
  · intro e w leaf inside input
    exact .ofAt (leaf.checked (j := 0) enums field inside input rfl rfl rfl)
  · intro lo pos hi ss w ns z ok pre room inside input
    have arm := ScopedArm.namedIn (j := 0) (m := 99968) (d := 15) (k := 996) ok pre room
      enums (.inr field) Aligned.start Earlier.start inside.1 inside.2.2 input
      (by decide) (by decide) (by decide) (by omega)
    exact ⟨arm.fit,arm.run,arm.form⟩
  · intro p a as w inner inside input
    have wide := inner.width (by simp)
    change Syntax.Inside ⟨143,230⟩ p at inside
    have first := InputAt.children (j := 0) (d := 14) (p := p) (s := s) input
    have arms := inner.scoped (j := 1) (d := 14) (m := 99966) (k := 994) enums field
      Aligned.start Earlier.start (Nat.le_trans inside.1 (Nat.le_succ _)) inside.2.2
      first.2.2 (by decide) (by decide) (by decide) (by omega)
    have arm := arms.choice (p := p) (by omega)
    exact ⟨arm.fit,arm.run,arm.form⟩
  · intro p lo hi ss a as ns u w pre inner room inside input
    have wide := inner.width (by simp)
    have arm := ScopedArm.afterIn (j := 0) (m := 99968) (d := 15) (k := 996) p pre
      (by omega) room (inner.scoped enums field) enums Aligned.start Earlier.start inside.1
      inside.2.2 input (by decide) (by decide) (by decide) (by omega)
    exact ⟨arm.fit,arm.run,arm.form⟩

theorem Arm.prepend {lo hi es v} (shape : Arm e w) (left : lo ≤ e.sp.lo)
    (right : e.sp.hi < hi) (upper : hi ≤ 230) (tail : DirectIn ["x"] e.sp.hi hi es v) :
    DirectIn ["x"] lo hi (e::es) (w.thenWrite v) := by
  have bound := Nat.le_trans (Nat.le_of_lt right) upper
  revert left right tail
  refine shape.casesIn bound (motive := fun e w => lo ≤ e.sp.lo → e.sp.hi < hi →
    DirectIn ["x"] e.sp.hi hi es v → DirectIn ["x"] lo hi (e::es) (w.thenWrite v)) ?_ ?_ ?_ ?_
  · exact fun leaf => .cons leaf
  · exact fun ok pre room left => .named _ ok pre left room
  · intro p a as w inner; exact .fork p inner
  · intro p start stop ss a as ns u w pre inner room left
    exact .after p pre inner left room

end Pipeline.Surface.Tr.Fragment.Preservation.Cases.ChoiceList
