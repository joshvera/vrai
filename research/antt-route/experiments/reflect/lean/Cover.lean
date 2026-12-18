/-! # Proof by reflection for every N: a coverability certificate for a Petri net

A net over places `0..d-1` (a counter abstraction: one counter per local state, so any number of
identical processes). A transition consumes `pre` and produces `post`. The initial marking is
`c + N • m` for every `N` (the parameter fills the places of the mask `m`). A certificate is a
finite basis `B` of an upward-closed set that holds the bad markings, is closed under predecessors,
and contains no initial marking for any `N`. `check` is evaluated; `check_sound` is proved once.
The claim it gives is for all `N` and for all reachable markings, an infinite family. -/

namespace Cover

abbrev Vec := List Nat

/-- Pointwise `≤`; vectors of different length are not related. -/
def le : Vec → Vec → Bool
  | [], [] => true
  | a :: as, b :: bs => decide (a ≤ b) && le as bs
  | _, _ => false

def vadd : Vec → Vec → Vec
  | a :: as, b :: bs => (a + b) :: vadd as bs
  | _, _ => []

def vsub : Vec → Vec → Vec
  | a :: as, b :: bs => (a - b) :: vsub as bs
  | _, _ => []

/-- `c + n • m`, with `m` a mask. -/
def initM (c : Vec) (m : List Bool) (n : Nat) : Vec :=
  match c, m with
  | a :: as, b :: bs => (if b then a + n else a) :: initM as bs n
  | _, _ => []

/-- `b ≤ c` at the places outside the mask. -/
def leOff : List Bool → Vec → Vec → Bool
  | [], [], [] => true
  | m :: ms, b :: bs, c :: cs => (m || decide (b ≤ c)) && leOff ms bs cs
  | _, _, _ => false

structure Tr where
  pre : Vec
  post : Vec

def fire (t : Tr) (s : Vec) : Vec := vadd (vsub s t.pre) t.post

def covers (B : List Vec) (x : Vec) : Bool := B.any (fun b => le b x)

structure Net where
  c : Vec
  m : List Bool
  ts : List Tr

def check (net : Net) (bad B : List Vec) : Bool :=
  (net.m.length == net.c.length && net.ts.all (fun t => t.post.length == net.c.length)) &&
  bad.all (covers B) &&
  B.all (fun b => net.ts.all (fun t => covers B (vadd t.pre (vsub b t.post)))) &&
  B.all (fun b => !(leOff net.m b net.c))

inductive Reach (net : Net) (n : Nat) : Vec → Prop
  | init : Reach net n (initM net.c net.m n)
  | step {s t} : Reach net n s → t ∈ net.ts → le t.pre s = true → Reach net n (fire t s)

theorem le_trans : ∀ {a b c : Vec}, le a b = true → le b c = true → le a c = true
  | [], [], [], _, _ => rfl
  | _ :: _, _ :: _, _ :: _, h₁, h₂ => by
    simp only [le, Bool.and_eq_true, decide_eq_true_eq] at *
    exact ⟨Nat.le_trans h₁.1 h₂.1, le_trans h₁.2 h₂.2⟩
  | [], _ :: _, _, h, _ | _ :: _, [], _, h, _ => by simp [le] at h
  | _, [], _ :: _, _, h | _, _ :: _, [], _, h => by simp [le] at h

theorem len_le : ∀ {a b : Vec}, le a b = true → a.length = b.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by
    simp only [le, Bool.and_eq_true] at h
    simp [len_le h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [le] at h

theorem len_vadd : ∀ {a b : Vec}, a.length = b.length → (vadd a b).length = a.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by simp at h; simp [vadd, len_vadd h]
  | [], _ :: _, h | _ :: _, [], h => by simp at h

theorem len_vsub : ∀ {a b : Vec}, a.length = b.length → (vsub a b).length = a.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by simp at h; simp [vsub, len_vsub h]
  | [], _ :: _, h | _ :: _, [], h => by simp at h

theorem len_initM : ∀ {c : Vec} {m : List Bool} {n : Nat}, m.length = c.length →
    (initM c m n).length = c.length
  | [], [], _, _ => rfl
  | _ :: _, _ :: _, _, h => by simp at h; simp [initM, len_initM h]
  | [], _ :: _, _, h | _ :: _, [], _, h => by simp at h

/-- The minimal predecessor: if `pre ≤ s` and `b ≤ s - pre + post`, then `pre + (b - post) ≤ s`. -/
theorem pre_min : ∀ {pre post b s : Vec}, post.length = s.length → le pre s = true →
    le b (vadd (vsub s pre) post) = true → le (vadd pre (vsub b post)) s = true
  | [], [], [], [], _, _, _ => rfl
  | _ :: _, _ :: _, _ :: _, _ :: _, hl, h₁, h₂ => by
    simp only [le, vadd, vsub, Bool.and_eq_true, decide_eq_true_eq, List.length_cons,
      Nat.add_right_cancel_iff] at *
    exact ⟨by omega, pre_min hl h₁.2 h₂.2⟩
  | [], _, _, _ :: _, _, h, _ | _ :: _, _, _, [], _, h, _ => by simp [le] at h
  | _, [], _, _ :: _, hl, _, _ | _, _ :: _, _, [], hl, _, _ => by simp at hl
  | [], [], _ :: _, [], _, _, h | _ :: _, _ :: _, [], _ :: _, _, _, h => by
    simp [le, vadd, vsub] at h

theorem init_off : ∀ {c : Vec} {m : List Bool} {b : Vec} {n : Nat}, m.length = c.length →
    le b (initM c m n) = true → leOff m b c = true
  | _ :: _, x :: _, _ :: _, _, hl, h => by
    simp only [le, initM, leOff, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true,
      List.length_cons, Nat.add_right_cancel_iff] at *
    refine ⟨?_, init_off hl h.2⟩
    cases x <;> simp_all
  | [], [], [], _, _, _ => rfl
  | [], _ :: _, _, _, hl, _ | _ :: _, [], _, _, hl, _ => by simp at hl
  | [], [], _ :: _, _, _, h => by simp [initM, le] at h
  | _ :: _, _ :: _, [], _, _, h => by simp [initM, le] at h

theorem covers_of {B : List Vec} {x : Vec} : covers B x = true ↔ ∃ b ∈ B, le b x = true := by
  simp [covers]

/-- **Soundness, proved once.** -/
theorem check_sound {net : Net} {bad B : List Vec} (h : check net bad B = true) (n : Nat) (s : Vec)
    (hs : Reach net n s) : ∀ x ∈ bad, le x s = false := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hm, hpost⟩, hbad⟩, hclosed⟩, hinit⟩ := h
  have len : ∀ s, Reach net n s → s.length = net.c.length := by
    intro s hs
    induction hs with
    | init => exact len_initM hm
    | step _ ht hpre ih =>
      have e1 := len_le hpre
      rw [fire, len_vadd, len_vsub e1.symm, ih]
      rw [len_vsub e1.symm, ih, hpost _ ht]
  -- the invariant: no basis element lies below a reachable marking
  have inv : ∀ s, Reach net n s → ∀ b ∈ B, le b s = false := by
    intro s hs
    induction hs with
    | init =>
      intro b hb
      cases e : le b (initM net.c net.m n)
      · rfl
      · have := hinit b hb
        rw [init_off hm e] at this
        simp at this
    | step hs' ht hpre ih =>
      intro b hb
      cases e : le b _
      · rfl
      · obtain ⟨b', hb', hle⟩ := covers_of.1 (hclosed b hb _ ht)
        have := ih b' hb'
        rw [le_trans hle (pre_min ((hpost _ ht).trans (len _ hs').symm) hpre e)] at this
        cases this
  intro x hx
  cases e : le x s
  · rfl
  · obtain ⟨b, hb, hle⟩ := covers_of.1 (hbad x hx)
    have := inv s hs b hb
    rw [le_trans hle e] at this
    cases this

end Cover
#print axioms Cover.check_sound
