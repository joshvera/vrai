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
  | @after start stop _ _ _ _ _ p inner pre room =>
    have wide := inner.width (by simp)
    have left := pre.room
    change start + 10 ≤ stop
    omega
  | named z ok pre room => exact (Leaf.named z ok pre room).width
  | sequence shape room => exact (Leaf.sequence shape room).width
  | @lexical lo pos hi _ _ _ z _ pre room =>
    have := pre.room
    change lo + 10 ≤ hi
    unfold nameEnd at room
    omega
  | direct p inner | localChoice p inner =>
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

/-- The legacy depth bound follows from the independent block check
even when a different syntax witness describes the same expression. -/
theorem Input.nestedDepth {s start ss qs} (input : Input s (nestedAt start ss qs)) :
    qs.length ≤ 2 := by
  unfold nestedAt at input
  obtain ⟨_,hit,size⟩ := input.block
  suffices ∀ {lo env t p d i} (ns : List Int),
      Fragment.block s true (expr s true d) env true (some .state)
        (.mk (Levels.body lo ss ns).1 (Levels.body lo ss ns).2 p) = some t →
      t.size.depth + 3*i ≤ 10 → d+2*i = 14 → i+ns.length ≤ 2 by
    simpa using this (i := 0) (lo := start) qs hit size rfl
  intro lo env t p d i ns run budget depth
  induction ns generalizing lo env t p d i with
  | nil =>
    have bound := (statement_loop run).1
    simp only [List.length_nil]
    omega
  | cons q qs ih =>
    obtain ⟨d,rfl⟩ : ∃ a, d = a+2 := ⟨d-2,by omega⟩
    simp only [Levels.body,Levels.shadow,Levels.shift,Levels.choiceAt] at run
    obtain ⟨v,hit,small⟩ := branch_input (binder := lo) (d := d) run
    have bound := ih (lo := lo+4) (i := i+1) hit (by omega) (by omega)
    simp only [List.length_cons]
    omega

private theorem leaf_room {e w start ss qs} (leaf : Leaf e w) (eq : e = nestedAt start ss qs) :
    start + 4*qs.length ≤ 168 := by
  cases leaf with
  | read | localRead | literal => cases eq
  | bind | requireLt =>
    cases qs <;> simp [compute,guardedRead,nestedAt,blockAt,Levels.body,Levels.stop,readX,useX,
      Witness.ret,Levels.choiceAt,branchX] at eq
    omega
  | named _ _ pre _ =>
    have room := pre.room
    cases qs <;> simp [nestedAt,blockAt,Levels.body,readName,useX,Witness.ret,Witness.ref,
      Witness.path,Witness.ident,Levels.choiceAt,branchX] at eq
    simp only [List.length_nil]
    omega
  | sequence shape _ =>
    have room := shape.room
    cases qs <;> simp [nestedAt,blockAt,Levels.body,readX,useX,Witness.ret,Levels.choiceAt,branchX] at eq
    simp only [List.length_nil]
    omega
  | levels p ns shape =>
    have room := shape.room
    have left : p = start := congrArg (fun x : SExpr => x.sp.lo) eq
    have right : Levels.stop ns.length = Levels.stop qs.length :=
      congrArg (fun x : SExpr => x.sp.hi) eq
    unfold Levels.stop at right
    omega

/-- The first child of a legacy choice leads to the next block.
Follow it until the syntax witness fixes the return at 168. -/
theorem Direct.nestedRoom {lo hi start ss qs es w}
    (shape : Direct lo hi (nestedAt start ss qs :: es) w) : start + 4*qs.length ≤ 168 := by
  induction qs generalizing lo hi start es w with
  | nil =>
    generalize eq : nestedAt start ss [] = e at shape
    cases shape with
    | cons leaf _ _ _ => exact leaf_room leaf eq.symm
    | fork | after => cases eq
  | cons q qs ih =>
    generalize eq : nestedAt start ss (q::qs) = e at shape
    cases shape with
    | cons leaf _ _ _ => exact leaf_room leaf eq.symm
    | fork => cases eq
    | after p inner pre _ _ _ _ =>
      cases eq
      have room := ih (start := start+4) inner
      simp only [List.length_cons]
      omega

/-- An outer prefix may coincide with a legacy shifted block. The
singleton list below uses a fresh upper endpoint only to inspect the
syntax of that block, without imposing a new gap after the outer arm. -/
theorem Arm.nestedBounds {s start ss qs w} (arm : Arm (nestedAt start ss qs) w)
    (input : Input s (nestedAt start ss qs)) :
    qs.length ≤ 2 ∧ start + 4*qs.length ≤ 168 := by
  have limit := input.nestedDepth
  refine ⟨limit,?_⟩
  generalize eq : nestedAt start ss qs = e at arm
  have left : start = e.sp.lo := congrArg (fun x : SExpr => x.sp.lo) eq
  have right : Levels.stop qs.length = e.sp.hi := congrArg (fun x : SExpr => x.sp.hi) eq
  cases arm with
  | read | literal | direct | localChoice => cases eq
  | lexical _ _ pre _ =>
    have room := pre.room
    have eq := eq.symm
    cases qs <;> simp [nestedAt,blockAt,Levels.body,readName,useX,Witness.ret,Witness.ref,
      Witness.path,Witness.ident,Levels.choiceAt,branchX] at eq
    simp only [List.length_nil]
    omega
  | named z ok pre room => exact leaf_room (.named z ok pre room) eq.symm
  | sequence shape room => exact leaf_room (.sequence shape room) eq.symm
  | bind tree bare loc => exact leaf_room (.bind tree bare loc) eq.symm
  | requireLt test loc => exact leaf_room (.requireLt test loc) eq.symm
  | @after lo hi _ _ _ _ _ p inner pre room =>
    have tree := Direct.after p inner pre (Nat.le_refl lo) room (Nat.lt_succ_self hi) (.nil _ _)
    rw [← eq] at tree
    exact tree.nestedRoom
  | @requireSeries lo _ _ _ sp _ _ _ _ _ loc _ =>
    have part : Syntax.Inside ⟨lo,168⟩ sp := Mixed.within loc
    simp only [guardedSeries,blockAt,Expr.sp,Levels.stop,Syntax.Inside] at left right part
    omega
  | @prefixed lo _ _ shape =>
    have room := shape.room
    simp only [blockAt,Expr.sp,Levels.stop] at left right
    omega
  | nested ns shape =>
    change start = 143 at left
    omega
  | guarded p ns shape => exact leaf_room (.levels p ns shape) eq.symm
  | placed p ns shape room =>
    simp only [nestedAt,blockAt,Expr.sp,Levels.stop] at left right
    omega

/-- Every enclosing shift moves the first child four bytes to the
right. At the bottom even an empty series must start by useX. -/
theorem nested_room {outer start ss qs} (loc : Syntax.Located outer (nestedAt start ss qs)) :
    start + 4*qs.length ≤ 168 := by
  induction qs generalizing outer start with
  | nil => exact (prefix_sites (ss := ss) (e := useX) loc).room
  | cons q qs ih =>
    have child := (choice_ranges (p := ⟨start+3,Levels.site qs.length+11⟩)
      (es := [nestedAt (start+4) ss qs,readX (Levels.site qs.length)]) loc.group).cons.1
    have := ih child
    simp only [List.length_cons]
    omega

/-- At most two siblings can precede the nested arm. If it uses both
shifts, at most one can precede it. Neither limit is a caller premise. -/
theorem placement {req : InputFile} {pre post start ss qs w src}
    (shape : Arms 143 (pre ++ nestedAt start ss qs :: post) w)
    (v : Valid (modelFor req (pre ++ nestedAt start ss qs :: post)) req.key src) :
    143 + 10*pre.length ≤ start ∧ start + 4*qs.length ≤ 168 ∧
    qs.length ≤ 2 ∧ pre.length ≤ 2 ∧ (qs.length = 2 → pre.length ≤ 1) := by
  obtain ⟨_,_,_,each⟩ := inputs v
  obtain ⟨left,_,_⟩ := shape.before
  change 143 + 10*pre.length ≤ start at left
  have hit := each (nestedAt start ss qs) (by simp)
  have depth := hit.nestedDepth
  have space := nested_room ((root_ranges v).1 (nestedAt start ss qs) (by simp)).1
  omega

end Pipeline.Surface.Tr.Fragment.Preservation.Cases.ChoiceList
