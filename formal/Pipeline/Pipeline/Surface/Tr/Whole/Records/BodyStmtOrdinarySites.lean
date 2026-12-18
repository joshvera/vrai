import Pipeline.Surface.Tr.Whole.Records.BodyStmtInstall
import Pipeline.Surface.Tr.Whole.Records.BodyStmtApartAction

/-! F0019, #440. Exclude ordinary writes at disjoint resolution
sites. A declaration lookup can switch back into the reserved unit
even when the caller itself cannot write there. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Ordinary
open _root_.Surface
open _root_.Surface.Check (St M)
open BodyLimits.Occurrence Sites

variable {s t : St} {u : Nat} {sp : Span} {k : String}

def Active (s : St) (u : Nat) := Log.owner s = none ∧ s.cur = u

theorem note {pos tag} (run : (Check.noteRes pos tag).run s = .ok ((),t))
    (apart : Active s u → tag = .fn k → resolution pos ≠ resolution sp) :
    ¬ Installs u sp k s t := by
  intro write
  obtain ⟨_,plain,real,unit,rfl,rfl⟩ := write.note run
  exact apart ⟨by simp [Log.owner,plain,real],unit⟩ rfl rfl

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Ordinary
