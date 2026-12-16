import Pipeline.Surface.Tr.FragmentPositionFront

/-! # Experimental F0019 / #248, model before spec between two impls -/

namespace Pipeline.Surface.Tr.Fragment.Witness
open _root_.Surface _root_.Surface.Check

def splitPositions : Positions :=
  ⟨⟨286,294⟩, ⟨297,301⟩, ⟨⟨304,305⟩, ⟨309,314⟩, ⟨304,314⟩, ⟨304,314⟩⟩, ⟨297,315⟩,
   ⟨316,320⟩, ⟨⟨323,324⟩, ⟨328,332⟩, ⟨323,332⟩, ⟨323,332⟩⟩, ⟨316,333⟩, ⟨281,335⟩,
   ⟨164,168⟩, ⟨182,190⟩, ⟨182,190⟩, ⟨175,191⟩,
   ⟨196,207⟩, ⟨⟨211,212⟩, ⟨217,224⟩, ⟨211,224⟩, ⟨211,224⟩⟩, ⟨210,225⟩, ⟨196,226⟩,
   ⟨231,241⟩, ⟨⟨245,246⟩, ⟨251,255⟩, ⟨245,255⟩, ⟨245,255⟩⟩, ⟨244,256⟩, ⟨231,257⟩,
   ⟨262,270⟩, ⟨273,277⟩, ⟨262,278⟩, ⟨158,280⟩⟩

def lateInit : IntRecord :=
  ⟨ident "S" 371, ⟨371,372⟩, ident "n" 375, 0, ⟨378,379⟩, ⟨371,381⟩⟩

def lateHeader : Header :=
  (some (ident "S" 341), ⟨false, .action, ident "start" 356, none, [], ty "S" 367,
    .mk [] lateInit.term ⟨369,383⟩, ⟨349,383⟩, []⟩)

def splitFile : SourceFile :=
  let first := {pairedMethods with items := pairedMethods.items.take 3, span := ⟨37,157⟩}
  let last := {pairedMethods with ty := ident "S" 341, items := [lateHeader.2], span := ⟨336,385⟩}
  let f := fileOf pairedMethods
  {f with ast := ⟨f.ast.items.take 2 ++
    [.impl first, .model splitPositions.model, .spec splitPositions.spec, .impl last]⟩}

def splitGraph : Graph := {withMethods pairedMethods with files := [splitFile]}

/-- The initializer follows every request and the other three methods
precede every request. The selected methods span both impls. -/
theorem split_front :
    ∃ src id st checked last, Valid splitGraph "demo" src ∧
      splitPositions.Result splitGraph splitFile src id st checked last := by
  have valid : ∃ src, Valid splitGraph "demo" src := by
    simp only [← bounded_iff, ← Option.isSome_iff_exists]
    decide +kernel
  obtain ⟨src, v⟩ := valid
  have limit : limitLt.Shape limitHeader :=
    ⟨rfl, rfl, ⟨ident "B" 94, ty "S" 97, ⟨94,98⟩, rfl⟩, ⟨⟨108,118⟩, rfl⟩⟩
  obtain ⟨id, st, result⟩ := Positions.front v (f := splitFile) rfl (p := splitPositions) ⟨rfl, rfl⟩
    (firstVisits 1 ++ [⟨limitHeader, .comparison limitLt limit⟩,
      ⟨shadowHeader, .comparison shadowLt shadow_shape⟩,
      ⟨lateHeader, .literal lateInit rfl (sp := ⟨369,383⟩) rfl⟩]) rfl
  exact ⟨src, id, st, _, _, v, result⟩

end Pipeline.Surface.Tr.Fragment.Witness
