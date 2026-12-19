import SubstringStep
import CertificatePaths

namespace F0029.Cohort.Substring.Booth
open Machine TypedTLA Pipeline Pipeline.SymEval
set_option maxRecDepth 32768
set_option maxHeartbeats 48000000

open F0029.Certificate

theorem path_sound {w : List Val} {n d : Nat} {m : Rows} {s : Reg}
    (len : w.length = n) (ds : Digits w) (le : n ≤ 8) (t : Table n m s.f)
    (chars : charCheck w = true) (p : path w n d s = true) :
    covers medium.model d (state w n m s) = true := by
  induction d generalizing m s with
  | zero => contradiction
  | succ d ih =>
    rw [path,Bool.and_eq_true,decide_eq_true_eq] at p
    obtain ⟨a,r⟩ := p
    have good := (medium.holds _).mpr (observes le len t a chars (fun h => by simpa only [h,↓reduceIte] using r))
    have moved := simulates len ds le t a
    rw [covers,medium.successors,moved]
    simp only [List.isEmpty_cons,Bool.not_false,Bool.or_true,Bool.true_and,List.all_cons,
      List.all_nil,Bool.and_true,Bool.and_eq_true,List.all_eq_true,isTrue_iff]
    refine ⟨good,?_⟩
    by_cases h : s.label = .done
    · have loop : nextTable m s = m ∧ step w n s = s := by simp [nextTable,step,h]
      rw [loop.1,loop.2]
      simp
    · rw [ite_eq_right h] at r
      rw [ih (writes t a) r,Bool.or_true]

theorem reduce_medium (all : ∀ n ≤ 8, batch n [] = true) :
    Safe medium.model ∧ medium.source.safe := by
  have h := paths_sound medium_global (by
    intro v hv
    rw [medium.starts] at hv
    obtain ⟨n,le,w,hw,rfl⟩ := (medium_initial.2 v).mp hv
    obtain ⟨len,ds⟩ := digits hw
    have checked : (words n).all (batch 0) = true := by rw [cover_words,Nat.zero_add,all n le]
    have ok : checkWord w = true := List.all_eq_true.mp checked _ hw
    rw [checkWord,len,Bool.and_eq_true] at ok
    exact ⟨132,path_sound len ds le (blank_ok n) ok.1 ok.2⟩)
  exact ⟨h,medium.safe_iff.mp h⟩

#print axioms path_sound
#print axioms reduce_medium
end F0029.Cohort.Substring.Booth
