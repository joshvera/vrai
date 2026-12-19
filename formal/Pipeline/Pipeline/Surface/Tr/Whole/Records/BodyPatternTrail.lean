import Surface.Check.Base

/-! F0019, #440. Pattern recording history shared by the checker
effects and the quantified binder readback proof. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyQuant
open _root_.Surface
open _root_.Surface.Check (St)

/-- The remaining history obligation concerns the interval after this
write. Steps outside notePat may add conflicts in any table. -/
inductive PatternTrail : St → St → Prop where
  | other {s z : St} (plain : z.patTy = s.patTy) (mono : z.monoPat = s.monoPat)
      (keep : ∀ k, s.typeClash.contains k = true → z.typeClash.contains k = true) :
      PatternTrail s z
  | note {s z : St} {p a} (run : (Check.notePat p a).run s = .ok ((),z)) : PatternTrail s z
  | trans {s m z : St} (left : PatternTrail s m) (right : PatternTrail m z) : PatternTrail s z

theorem PatternTrail.refl (s : St) : PatternTrail s s := .other rfl rfl (fun _ h => h)

local instance : LawfulBEq Check.TypeSite where
  rfl := by intro x; cases x <;> rfl
  eq_of_beq := by intro a b; cases a <;> cases b <;> intro h <;> first | rfl | contradiction

namespace PatternTrail
variable {s t a b : St}

theorem same (plain : t.patTy = s.patTy) (mono : t.monoPat = s.monoPat)
    (flags : t.typeClash = s.typeClash) : PatternTrail s t :=
  .other plain mono (by rw [flags]; exact fun _ h => h)

/-- Expression and coercion writes share the conflict table. -/
theorem after {site owner sp ty}
    (plain : t.patTy = s.patTy) (mono : t.monoPat = s.monoPat)
    (flags : t.typeClash = s.afterType site owner sp ty) : PatternTrail s t := by
  apply other plain mono
  intro k hit
  rw [flags]
  cases site <;> cases owner <;> simp only [St.afterType] <;> split <;>
    first | exact hit | rw [Std.HashSet.contains_insert,hit,Bool.or_true]

theorem scope (h : PatternTrail s t) (enter : PatternTrail a s)
    (leave : PatternTrail t b) : PatternTrail a b := enter.trans (h.trans leave)

end PatternTrail
end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyQuant
