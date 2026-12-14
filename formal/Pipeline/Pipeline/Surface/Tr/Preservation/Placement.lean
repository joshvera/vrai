import Pipeline.Surface.Tr.Preservation.ChoiceList

/-!
# Experimental #249, space before and inside a nested alternative

The start of the nested block must follow all earlier siblings. The
innermost return still begins at 168, independent of the enclosing arms.
These bounds apply to this witness layout and the supported Arm grammar.
-/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases.ChoiceList
open _root_.Surface LocalTail

theorem Arm.width {e w} (a : Arm e w) : e.sp.lo + 10 ≤ e.sp.hi := by
  cases a with
  | read | literal => exact Nat.le_refl _
  | direct p inner =>
    have wide := inner.width (by simp)
    change p.lo + 10 ≤ p.hi
    omega
  | @bind lo pos _ _ _ _ _ _ loc | @requireLt lo pos _ _ _ _ _ _ loc =>
    have part := Mixed.within loc
    unfold Syntax.Inside at part
    change lo + 10 ≤ pos + 11
    dsimp at part
    omega
  | @requireSeries lo _ _ _ sp _ _ _ _ _ loc _ =>
    have part : Syntax.Inside ⟨lo,168⟩ sp := Mixed.within loc
    unfold Syntax.Inside at part
    change lo + 10 ≤ 181
    dsimp at part
    omega
  | @prefixed lo _ _ shape =>
    have room := shape.room
    change lo + 10 ≤ 181
    omega
  | nested qs _ =>
    change 143 + 10 ≤ Levels.stop qs.length
    unfold Levels.stop
    omega
  | guarded start qs shape =>
    have room := shape.room
    change start + 10 ≤ Levels.stop qs.length
    unfold Levels.stop
    omega
  | placed start qs _ room =>
    change start + 10 ≤ Levels.stop qs.length
    unfold Levels.stop
    omega

theorem Arms.before {lo pre e post w} (shape : Arms lo (pre ++ e::post) w) :
    lo + 10*pre.length ≤ e.sp.lo ∧ ∃ u, Arm e u := by
  induction pre generalizing lo w with
  | nil =>
    cases shape with
    | cons arm placed _ => exact ⟨placed.1,_,arm⟩
  | cons a pre ih =>
    cases shape with
    | cons arm placed rest =>
      obtain ⟨bound,hit⟩ := ih rest
      have space := arm.width
      have left : lo ≤ a.sp.lo := placed.1
      rw [List.length_cons]
      exact ⟨by omega,hit⟩

private theorem nested_bounds {s e w start ss qs} (a : Arm e w)
    (enums : s.enums = [("E",["A","B"])]) (input : Input s e)
    (lower : 143 ≤ e.sp.lo) (eq : e = nestedAt start ss qs) :
    qs.length ≤ 2 ∧ start + 4*qs.length ≤ 168 := by
  cases a with
  | read | literal | direct => cases eq
  | bind | requireLt =>
    cases qs <;> simp [compute,guardedRead,nestedAt,blockAt,Levels.body,Levels.stop,readX,useX,
      Witness.ret,Levels.choiceAt,branchX] at eq
    omega
  | @requireSeries lo _ _ _ sp _ _ _ _ _ loc _ =>
    have part : Syntax.Inside ⟨lo,168⟩ sp := Mixed.within loc
    have left : lo = start := congrArg (fun x : SExpr => x.sp.lo) eq
    have right : 181 = Levels.stop qs.length := congrArg (fun x : SExpr => x.sp.hi) eq
    unfold Levels.stop at right
    unfold Syntax.Inside at part
    dsimp at part
    omega
  | @prefixed lo _ _ shape =>
    have room := shape.room
    have left : lo = start := congrArg (fun x : SExpr => x.sp.lo) eq
    have right : 181 = Levels.stop qs.length := congrArg (fun x : SExpr => x.sp.hi) eq
    unfold Levels.stop at right
    omega
  | nested ns shape =>
    have depth := (nested_checked (start := 143) (qs := ns) shape enums lower (by omega) input).1
    have left : 143 = start := congrArg (fun x : SExpr => x.sp.lo) eq
    have right : Levels.stop ns.length = Levels.stop qs.length :=
      congrArg (fun x : SExpr => x.sp.hi) eq
    unfold Levels.stop at right
    omega
  | guarded p ns shape =>
    have depth := (guarded_nested_checked (start := p) (qs := ns) shape enums lower input).1
    have room := shape.room
    have left : p = start := congrArg (fun x : SExpr => x.sp.lo) eq
    have right : Levels.stop ns.length = Levels.stop qs.length :=
      congrArg (fun x : SExpr => x.sp.hi) eq
    unfold Levels.stop at right
    omega
  | placed p ns shape room =>
    have depth := (nested_checked (start := p) (qs := ns) shape enums lower (fun _ => room) input).1
    have left : p = start := congrArg (fun x : SExpr => x.sp.lo) eq
    have right : Levels.stop ns.length = Levels.stop qs.length :=
      congrArg (fun x : SExpr => x.sp.hi) eq
    unfold Levels.stop at right
    omega

/-- At most two siblings can precede the nested arm. If it uses both
shifts, at most one can precede it. Neither limit is a caller premise. -/
theorem placement {pre post start ss qs w src}
    (shape : Arms 143 (pre ++ nestedAt start ss qs :: post) w)
    (v : Valid (model (pre ++ nestedAt start ss qs :: post)) "demo" src) :
    143 + 10*pre.length ≤ start ∧ start + 4*qs.length ≤ 168 ∧
    qs.length ≤ 2 ∧ pre.length ≤ 2 ∧ (qs.length = 2 → pre.length ≤ 1) := by
  obtain ⟨enums,_,_,each⟩ := inputs v
  obtain ⟨left,_,arm⟩ := shape.before
  change 143 + 10*pre.length ≤ start at left
  have hit := each (nestedAt start ss qs) (by simp)
  obtain ⟨depth,space⟩ := nested_bounds arm enums hit (by change 143 ≤ start; omega)
    (start := start) (ss := ss) (qs := qs) rfl
  omega

end Pipeline.Surface.Tr.Fragment.Preservation.Cases.ChoiceList
