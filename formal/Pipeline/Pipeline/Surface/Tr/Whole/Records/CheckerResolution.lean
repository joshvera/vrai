import Pipeline.Surface.Tr.Whole.Records.CheckerSchedule

/-! F0019, #440. The ordinary and instance tables choose different
winners on a collision. A clean final history proves agreement with
every committed write, regardless of which winner was stored. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.Pass
open _root_.Surface
open _root_.Surface.Check (St M Res)

abbrev NameSite := Nat × Nat × Nat

def resolution (s : St) (o : Option String) (p : NameSite) : Option Res :=
  match o with
  | none => s.resAt.get? p
  | some key => s.monoRes.get? (key,p)

/-- A missing entry also needs protection. Otherwise a specialized
write could disappear and enable the ordinary fallback. -/
def Uncontested (s : St) (o : Option String) (p : NameSite) :=
  s.resClash.contains (o,p) = false ∨ resolution s o p = none

def ResFrame (s t : St) : Prop :=
  ∀ o p, Uncontested t o p →
    Uncontested s o p ∧
    ∀ r, resolution s o p = some r → resolution t o p = some r

namespace ResFrame
variable {s t z : St}

theorem same (ordinary : t.resAt = s.resAt) (mono : t.monoRes = s.monoRes)
    (flags : t.resClash = s.resClash) : ResFrame s t := by
  intro o p clean
  simp only [Uncontested,resolution,flags,mono,ordinary] at clean
  unfold Uncontested resolution
  exact ⟨clean,by simp only [ordinary,mono]; exact fun _ => id⟩

theorem refl (s : St) : ResFrame s s := .same rfl rfl rfl

theorem trans (left : ResFrame s t) (right : ResFrame t z) : ResFrame s z := by
  intro o p clean
  obtain ⟨mid,post⟩ := right o p clean
  obtain ⟨prior,pre⟩ := left o p mid
  exact ⟨prior,fun r => post r ∘ pre r⟩

private theorem equal {a b : Res} (h : (a != b) = false) : a = b := by
  cases a <;> cases b <;> simp_all [bne,BEq.beq,Check.instBEqRes.beq]
  rename_i h
  exact (Check.Ty.beq_iff_eq _ _).mp h.1

def Wrote (s t : St) (o : Option String) (p : NameSite) (r : Res) :=
  ResFrame s t ∧ (Uncontested t o p → resolution t o p = some r)

private theorem change {o : Option String} {p : NameSite} {r : Res}
    (flags : t.resClash = if (resolution s o p).any (· != r) then
      s.resClash.insert (o,p) else s.resClash)
    (present : resolution t o p ≠ none)
    (write : resolution s o p = none ∨ resolution s o p = some r →
      resolution t o p = some r)
    (away : ∀ a q, (o,p) ≠ (a,q) → resolution t a q = resolution s a q) :
    Wrote s t o p r := by
  have atSite (free : Uncontested t o p) :
      (resolution s o p = none ∨ resolution s o p = some r) ∧
      s.resClash.contains (o,p) = false := by
    have clean := free.resolve_right present
    rw [flags] at clean
    split at clean
    · simp at clean
    rename_i good
    refine ⟨?_,clean⟩
    cases hit : resolution s o p with
    | none => exact .inl rfl
    | some v =>
      right
      rw [hit] at good
      exact congrArg some (equal (Bool.eq_false_iff.mpr good))
  refine ⟨?_,fun clean => write (atSite clean).1⟩
  intro a q clean
  by_cases h : (o,p) = (a,q)
  · cases h
    obtain ⟨ok,prior⟩ := atSite clean
    refine ⟨.inl prior,fun v hit => ?_⟩
    rw [write ok]
    rcases ok with miss | same
    · rw [miss] at hit; contradiction
    exact same.symm.trans hit
  rw [away a q h]
  refine ⟨?_,fun _ => id⟩
  rcases clean with clean | miss
  · left
    rw [flags] at clean
    split at clean
    · simpa [Std.HashSet.contains_insert,h] using clean
    exact clean
  exact .inr ((away a q h).symm.trans miss)

variable {sp : Span} {r : Res}

theorem ordinary (run : (Check.noteRes sp r).run s = .ok ((),t))
    (active : s.record = true) (plain : (s.inMono || s.synthetic) = false) :
    Wrote s t none (s.cur,sp.lo,sp.hi) r := by
  simp only [Check.noteRes,StateT.run_bind,StateT.run_get,pure_bind,active,plain,
    Bool.not_true,Bool.false_eq_true,↓reduceIte] at run
  cases run
  apply change rfl
  · simp [resolution]
  · intro _
    simp [resolution]
  intro a q apart
  cases a with
  | some => rfl
  | none =>
    have ne : (s.cur,sp.lo,sp.hi) ≠ q := fun h => apart (congrArg (none,·) h)
    simp [resolution,Std.HashMap.getElem?_insert,ne]

theorem specialized {key} (run : (Check.noteRes sp r).run s = .ok ((),t))
    (active : s.record = true) (mono : (s.inMono || s.synthetic) = true)
    (owner : s.within = some key) : Wrote s t (some key) (s.cur,sp.lo,sp.hi) r := by
  simp only [Check.noteRes,StateT.run_bind,StateT.run_get,pure_bind,active,mono,owner,
    Bool.not_true,Bool.false_eq_true,↓reduceIte] at run
  cases run
  apply change rfl
  · simp [resolution]
  · intro old
    simp only [resolution,Std.HashMap.get?_eq_getElem?,Std.HashMap.getElem?_insertIfNew] at *
    rcases old with h | h
    · simp [h,Std.HashMap.mem_iff_isSome_getElem?]
    · simp [h]
  intro a q apart
  cases a with
  | none => rfl
  | some b =>
    have ne : (key,s.cur,sp.lo,sp.hi) ≠ (b,q) :=
      fun h => apart (congrArg (fun p => (some p.1,p.2)) h)
    simp [resolution,Std.HashMap.get?_eq_getElem?,Std.HashMap.getElem?_insertIfNew,ne]

theorem note (run : (Check.noteRes sp r).run s = .ok ((),t)) : ResFrame s t := by
  cases active : s.record with
  | false =>
    simp only [Check.noteRes,StateT.run_bind,StateT.run_get,pure_bind,active,
      Bool.not_false,↓reduceIte] at run
    cases run; exact .refl _
  | true =>
    cases inst : (s.inMono || s.synthetic) with
    | false => exact (ordinary run active inst).1
    | true =>
      cases own : s.within with
      | some key => exact (specialized run active inst own).1
      | none =>
        simp only [Check.noteRes,StateT.run_bind,StateT.run_get,pure_bind,active,inst,own,
          Bool.not_true,Bool.false_eq_true,↓reduceIte] at run
        cases run; exact .refl _

theorem Wrote.later {owner p} (w : Wrote s t owner p r) (after : ResFrame t z) :
    Wrote s z owner p r :=
  ⟨w.1.trans after,fun clean => (after owner p clean).2 _ (w.2 (after owner p clean).1)⟩

end ResFrame

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyHistory.Pass
