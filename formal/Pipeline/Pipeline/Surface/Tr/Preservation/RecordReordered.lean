import Pipeline.Surface.Tr.Preservation.RecordPair

/-! Experimental #249. Declare z, x, y and write y, x, z. The same
single-field spread now replaces the middle component of a nested pair. -/

namespace Pipeline.Surface.Tr.Fragment.Preservation.IntLayout.Example
open _root_.Surface TypedTLA

def z : Ident := ⟨"z",19,20⟩
def triple := ["z","x","y"]
def reversed : Entries := initial ++ [(z,some (.mk (.int 6) ⟨23,24⟩))]

theorem reordered :
    Result triple (make reversed) old ∧
    Result triple edit (override writes new old) ∧
    Read triple edit z 6 ∧ Read triple edit x 9 ∧ Read triple edit y 8 ∧
    ¬ ∃ t : Tm .empty (env triple) (shape triple),
      tr 5 .empty (env triple) (context triple) edit = .ok ⟨_,t⟩ ∧
      evalM elabCfg .empty (store triple) t.e = .ok (.pair (.int 6) (.pair (.int 8) (.int 9))) := by
  have layout : Layout triple (context triple) 0 :=
    ⟨by decide,⟨"S",rfl⟩,rfl,by decide⟩
  have written : Written triple (spec triple) 1 3 (locals triple) (context triple)
      (env triple) (store triple) old reversed := by
    refine ⟨rfl,by decide,by simp [names,reversed,initial,x,y,z,triple],?_⟩
    intro p hp
    rcases List.mem_append.mp hp with first | last
    · exact entries triple p first
    · obtain rfl := List.mem_singleton.mp last
      apply literal rfl rfl plain
      simp only [bvAt,Cx.tyAtRec,context,Std.HashMap.get?_insert]
      simp
  have r := receiver_input triple
  have h := patch triple (by decide)
  have upd := update layout h r declared plain owner
  refine ⟨construct layout written (by simp [names,reversed,initial,x,y,z,triple]) declared plain owner,
    upd,unchanged layout h r declared plain owner (by decide) (by decide) plain,
    project layout upd (by decide) declared plain,
    unchanged layout h r declared plain owner (by decide) (by decide) plain, rejects upd ?_⟩
  change Val.pair (.int 6) (.pair (.int 9) (.int 8)) ≠ _
  intro wrong
  cases wrong

end Pipeline.Surface.Tr.Fragment.Preservation.IntLayout.Example
