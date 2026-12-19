import SubstringLabels

namespace F0029.Cohort.Substring.Booth
open Machine TypedTLA Pipeline Pipeline.SymEval
set_option maxRecDepth 32768
set_option maxHeartbeats 48000000

def Digits (w : List Val) := ∀ v ∈ w, ∃ i, v = Val.int i

theorem digits {n : Nat} {w : List Val} (h : w ∈ words n) :
    w.length = n ∧ Digits w := by
  induction n generalizing w with
  | zero =>
    simp [words] at h
    simp [h,Digits]
  | succ n ih =>
    obtain ⟨v,hv,hw⟩ := List.mem_flatMap.mp h
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hw
    obtain ⟨len,ds⟩ := ih hv
    refine ⟨by simp [len],fun x hx => ?_⟩
    rcases List.mem_append.mp hx with hx|hx
    · exact ds _ hx
    · obtain rfl := List.mem_singleton.mp hx
      simp only [alphabet,List.mem_cons,List.not_mem_nil,or_false] at hd
      rcases hd with rfl|rfl|rfl <;> exact ⟨_,rfl⟩

theorem modulo {w : List Val} {n : Nat} (len : w.length = n) (ds : Digits w)
    (le : n ≤ 8) (pos : 0 < n) (j : Nat) :
    lhs w n j = I (digit w (j % n)) := by
  have bound := Nat.mod_lt j pos
  have eq : rem (I j) (I n) = I (↑(j % n)) := by
    change (if (n : Int) = 0 then EvalRes.err else Raw.literal (Int.tmod j n)) = _
    rw [ite_eq_right (by omega),← Int.ofNat_tmod,literal (by omega) (by omega)]
  have h := List.getElem?_eq_getElem (l := w) (i := j%n) (by omega)
  obtain ⟨x,ex⟩ := ds _ (List.mem_of_getElem? h)
  rw [lhs,eq]
  simp only [access,I,ite_eq_right (show ¬ ((↑(j%n) : Int) < 0) by omega),
    Int.toNat_natCast,h,ex,digit,ofOpt]

theorem plus (x y : Int) (lo : -64 ≤ x+y) (hi : x+y ≤ 64) :
    add (I x) (I y) = I (x+y) := literal lo hi

theorem minus (x y : Int) (lo : -64 ≤ x-y) (hi : x-y ≤ 64) :
    sub (I x) (I y) = I (x-y) := literal lo hi

theorem offset {w : List Val} {n : Nat} (len : w.length = n) (ds : Digits w)
    (le : n ≤ 8) (pos : 0 < n) {k i : Nat} (hk : k ≤ 8) (hi : i ≤ 17) :
    rhs w n k i = I (digit w ((k+i)%n)) := by
  rw [rhs,literal (by unfold dec; omega) (by unfold dec; omega),
    plus _ _ (by unfold dec; omega) (by unfold dec; omega),
    show (k : Int) + dec i + 1 = ↑(k+i) by unfold dec; omega]
  exact modulo len ds le pos _

def nextTable (m : Rows) (s : Reg) :=
  match s.label with
  | .l13 => update m (s.j-s.k) 0
  | .l14 => update m (s.j-s.k) (s.i+1)
  | _ => m

def result (m : Rows) (s : Reg) : EvalRes :=
  .ok (.pair (.map m) (.pair (.int (dec s.i))
    (.pair (.int s.j) (.pair (.int s.k) (pc s.label)))))

theorem pick (h : Prop) [Decidable h] (a b : Label) :
    iteR (B (decide h)) (.ok (pc a)) (.ok (pc b)) =
      .ok (pc (if h then a else b)) := by
  by_cases e : h <;> simp [e,B,iteR]

theorem compare_nil (a b : Int) (i : Nat) :
    andR (notR (eqR (I a) (I b))) (notR (eqR (I (dec i)) (I (-1)))) =
      B (decide (a ≠ b ∧ i ≠ 0)) := by
  rw [eq,eq,inv,inv,ban]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp [dec]
  omega

theorem compare_zero (a b : Int) (i : Nat) :
    andR (notR (eqR (I a) (I b))) (eqR (I (dec i)) (I (-1))) =
      B (decide (a ≠ b ∧ i = 0)) := by
  rw [eq,eq,inv,ban]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp [dec]
  omega

variable {w : List Val} {n : Nat} {m : Rows} {s : Reg}

theorem moves (len : w.length = n) (ds : Digits w) (le : n ≤ 8)
    (t : Table n m s.f) (ok : allowed n s) :
    labels w n m s = result (nextTable m s) (step w n s) := by
  obtain ⟨l,i,j,k,f⟩ := s
  obtain ⟨hi,hj,hk,h⟩ := ok
  change i ≤ 2*n+1 at hi
  change j ≤ 2*n ∨ j = 1 at hj
  change k < n ∨ k = 0 at hk
  have chars := fun pos => offset len ds le pos (k := k) (i := i) (by omega) (by omega)
  have ch := fun pos => modulo len ds le pos j
  change Table n m f at t
  cases l <;> simp only [labels,nextTable,step] <;> dsimp only at h
  case l3 =>
    rw [literal (by omega) (by omega),low,pick]
    simp only [show ((j : Int) < 2 * (n : Int)) = (j < 2*n) by exact propext (by omega)]
    rfl
  case l5 =>
    rw [minus _ _ (by omega) (by omega),minus _ _ (by omega) (by omega),
      show (j : Int)-k-1 = ↑(j-k-1 : Nat) by omega]
    simp only [idxR,I,(t.read h.2).1]
    rfl
  case l6 => rw [ch h,chars h,compare_nil,pick]; rfl
  case l7 => rw [ch h,chars h,low,pick]; rfl
  case l8 =>
    unfold dec
    rw [minus _ _ (by omega) (by omega),minus _ _ (by omega) (by omega),
      show (j : Int)-(i-1)-1 = ↑(j-i : Nat) by omega]
    rfl
  case l9 =>
    rw [show dec i = ↑(i-1 : Nat) by unfold dec; omega]
    simp only [idxR,I,(t.read (i := i-1) (by omega)).1]
    rfl
  case l10 => rw [ch h,chars h,compare_zero,pick]; rfl
  case l11 => rw [ch h,chars h,low,pick]; rfl
  case l12 => rfl
  case l13 =>
    rw [minus _ _ (by omega) (by omega),show (j : Int)-k = ↑(j-k : Nat) by omega]
    rfl
  case l14 =>
    rw [minus _ _ (by omega) (by omega),show (j : Int)-k = ↑(j-k : Nat) by omega,
      plus _ _ (by unfold dec; omega) (by unfold dec; omega),
      show dec i + 1 = dec (i+1) by unfold dec; omega]
    rfl
  case lvr =>
    rw [plus _ _ (by omega) (by omega),show (j : Int)+1 = ↑(j+1 : Nat) by omega]
    rfl
  case done => rfl

theorem writes (t : Table n m s.f) (ok : allowed n s) :
    Table n (nextTable m s) (step w n s).f := by
  obtain ⟨l,i,j,k,f⟩ := s
  obtain ⟨_,_,_,h⟩ := ok
  cases l <;> try exact t
  case l13 => exact t.store h.2 (Nat.zero_le _)
  case l14 => exact t.store h.2.1 (Nat.succ_le_succ h.2.2)

theorem simulates (len : w.length = n) (ds : Digits w) (le : n ≤ 8)
    (t : Table n m s.f) (ok : allowed n s) :
    medium.source.successors (state w n m s) =
      ([state w n (nextTable m s) (step w n s)],false) := by
  rw [successors,moves len ds le t ok]
  rfl

#print axioms simulates
end F0029.Cohort.Substring.Booth
