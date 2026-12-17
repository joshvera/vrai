import Pipeline.Surface.Tr.Whole.Records.BodyStmtApartAction
import Pipeline.Surface.Tr.Whole.Records.BodyStmtGuard

/-! F0019, #440. Pattern checks may populate declaration caches, but
specialized function writes in statements come from their expressions. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Apart
open _root_.Surface
open _root_.Surface.Check (St M)
open BodyLimits.Occurrence
open Sites
variable {r : Slot} {α : Type}

theorem Safe.defOf a : Safe r (Check.defOf a) := by
  unfold Check.defOf
  check_apart

theorem Safe.showQ a : Safe r (Check.showQ a) := by
  unfold Check.showQ
  check_apart

theorem Safe.bvWant a b c : Safe r (Check.bvWant a b c) := by
  unfold Check.bvWant
  check_apart

theorem Safe.expectTy a b c : Safe r (Check.expectTy a b c) := by
  unfold Check.expectTy
  check_apart

theorem Safe.variantCtors a : Safe r (Check.variantCtors a) := by
  unfold Check.variantCtors
  check_apart

theorem Safe.structFields a : Safe r (Check.structFields a) := by
  unfold Check.structFields
  check_apart

theorem Safe.structPattern a b c d e f : Safe r (Check.structPattern a b c d e f) := by
  unfold Check.structPattern
  check_apart

theorem Safe.bind a b c : Safe r (Check.bind a b c) := by
  unfold Check.bind
  check_apart

theorem Safe.addRef a : Safe r (Check.addRef a) := by
  unfold Check.addRef
  check_apart

theorem Safe.addStep a : Safe r (Check.addStep a) := by
  unfold Check.addStep
  check_apart

theorem Safe.enter : Safe r (Check.enter) := by
  unfold Check.enter
  check_apart

theorem Safe.leave : Safe r (Check.leave) := by
  unfold Check.leave
  check_apart

theorem Safe.scope {f : M α} (h : Safe r f) : Safe r (Check.scope f) := by
  unfold Check.scope
  check_apart

theorem Safe.missing t ps : Safe r (Check.missing t ps) := by
  intro s t a h; cases missingState h; exact id

theorem Safe.resolveCtorAt (d p w) : Safe r (Check.resolveCtorAt d p w) := by
  cases d <;> rw [Check.resolveCtorAt.eq_def] <;> dsimp only <;> check_apart

theorem Safe.letPatternAt (d p ty o) : Safe r (Check.letPatternAt d p ty o) := by
  induction d generalizing p ty o with
  | zero => rw [Check.letPatternAt.eq_def]; exact failure
  | succ d ih =>
    rw [Check.letPatternAt.eq_def]
    dsimp only
    check_apart

theorem Safe.patternAt (d p ty bound) : Safe r (Check.patternAt d p ty bound) := by
  induction d generalizing p ty bound with
  | zero => rw [Check.patternAt.eq_def]; exact failure
  | succ d ih =>
    rw [Check.patternAt.eq_def]
    dsimp only
    check_apart

theorem Safe.positional args : Safe r (Check.positional args) := by
  unfold Check.positional
  check_apart

theorem annotation {n d ann} (values : Values r)
    (room : AtMost (resolution r.sp) (Option.forM ann (fun a => visit n (.ty a))) 0) :
    Safe r (Option.mapM (Check.tyAt d) ann) := by
  cases ann with
  | none => exact ret
  | some a =>
    rw [Option.mapM_some,← bind_pure_comp]
    exact seq (ty values (n := n) room) fun _ => ret

theorem statement {n d stmt} (values : Values r)
    (room : AtMost (resolution r.sp) (BodyHistory.Slots.statements n stmt) 0) :
    Safe r (Check.stepStmtAt d stmt) := by
  cases d with
  | zero => rw [Check.stepStmtAt.eq_def]; exact failure
  | succ d =>
    rw [Check.stepStmtAt.eq_def]
    cases stmt with
    | require x sp =>
      have expr := values d x (some .bool) ⟨n,room⟩
      dsimp only
      check_apart
    | requireLet p x sp =>
      rw [BodyHistory.Slots.statements] at room
      have expr := values d x none ⟨n,(room.split node node).2⟩
      dsimp only
      check_apart
    | let_ p ann x sp =>
      rw [BodyHistory.Slots.statements] at room
      have rest := (room.split node (AtLeast.seq (optional fun _ => node) node)).2
      obtain ⟨first,last⟩ := rest.split (optional fun _ => node) node
      have rhs : Clear r.sp (.expr x) := ⟨n,last⟩
      have probe := action (d := d) values rhs
      dsimp only
      apply seq (annotation values first)
      intro want
      have expr := values d x want rhs
      split
      case h_2 => check_apart
      case h_1 c loc args shape =>
        split
        case isFalse => check_apart
        apply seq (Safe.positional _)
        intro u
        split
        case h_2 => exact failure
        case h_1 _ name setE =>
          obtain ⟨kind,pos⟩ := x
          cases shape
          have draw := values d setE (want.map .set) ((callParts rhs).2 name setE (.head _))
          check_apart

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Apart
