import Composed.EffectReplay

/-!
# Per-key handler instances

One handler instance per key (one network per node): the handler state is `K → τ`, an operation
names its instance, and it runs on that instance only. This is the surface's instance rule ("an
op runs on `self.nets[k]` only, and its value goes back at the same key") as a construction:

* `Lens.key τ k` is the lawful lens from `K → τ` to the instance at `k`; `Keyed K E` is the
  signature `E` with a key on every operation; `Handler.keyed h` runs `(k, c)` as `h c` zoomed
  to `k` (`Handler.at`), so everything below is `run_zoom` at one more lens.
* Contracts lift pointwise: `refines_keyed`, `within_keyed`, `covers_keyed`, and simulation
  `hsim_keyed` (through `fun f g => ∀ k, R (f k) (g k)`).
* The frame, per key: `keyed_frame` (an operation at `k` leaves every other instance as it was)
  and `keyed_frame_prog` (so does every run, good or failed, of a program whose operations all
  name keys in `P`, for every key outside `P`). `runL_keeps` is the general statement behind it.
* `keyed_verdict_accepts`, `keyed_driver_accepted`: **the driver theorem per key.** A driver
  whose one instance simulates the model's one instance (`HSim R h₁ h₂`, the obligation of an
  unkeyed driver) writes, with one instance per key, only logs the keyed model accepts. This is
  the case of independent instances; a driver that shares state between keys needs its own
  `HSim` against `Handler.keyed h₂`.
* `Handler.keyedOn ks h` has instances at the keys of the list `ks` only: an operation at any
  other key cannot happen. `hsim_keyedOn`: simulation lifts through "related at every key of
  `ks`". With `R := Eq` this is the equivalence "the same instances at the keys in use", which
  the model respects, and which is decidable when `ks` is a list: the membership test that lets
  the hidden-step closure keep one state per class on a keyed world (`EffectHidden.lean`,
  `Member.ofRel`).
-/

namespace Composed

/-- The instance at key `k` of a keyed state. -/
def Lens.key {K : Type} [DecidableEq K] (τ : Type) (k : K) : Lens (K → τ) τ where
  get f := f k
  set f t := fun j => if j = k then t else f j
  get_set f t := by simp
  set_get f := by funext j; by_cases h : j = k <;> simp [h]
  set_set f t t' := by funext j; by_cases h : j = k <;> simp [h]

/-- The signature `E`, with the key of an instance on every operation. -/
def Keyed (K : Type) (E : Type → Type) : Type → Type := fun β => K × E β

section

variable {K : Type} [DecidableEq K] {E : Type → Type} {τ ε : Type}

/-- A specification of one instance, read at the operation's key. -/
def OpSpec.keyed (sp : OpSpec E τ ε) : OpSpec (Keyed K E) (K → τ) ε :=
  fun β c => OpSpec.at (Lens.key τ c.1) sp β c.2

/-- One instance of `h` per key: the operation `(k, c)` runs `h c` on the instance at `k`. -/
def Handler.keyed (h : Handler E τ ε) : Handler (Keyed K E) (K → τ) ε :=
  fun β c => Handler.at (Lens.key τ c.1) h β c.2

namespace Handler

/-- Refinement lifts pointwise. -/
theorem refines_keyed {h : Handler E τ ε} {sp : OpSpec E τ ε} (hr : Prog.Refines h sp) :
    Prog.Refines (keyed (K := K) h) (OpSpec.keyed sp) :=
  fun β c => refines_at (Lens.key τ c.1) hr β c.2

/-- Outcome inclusion lifts pointwise. -/
theorem within_keyed {h₁ h₂ : Handler E τ ε} (hw : Prog.Within h₁ h₂) :
    Prog.Within (keyed (K := K) h₁) (keyed h₂) :=
  fun β c => within_at (Lens.key τ c.1) hw β c.2

/-- So does coverage. -/
theorem covers_keyed {h₁ h₂ : Handler E τ ε} (hc : Prog.Covers h₁ h₂) :
    Prog.Covers (keyed (K := K) h₁) (keyed h₂) :=
  fun β c => covers_at (Lens.key τ c.1) hc β c.2

/-- **What a keyed operation is**: a run of the operation on its instance, put back at the same
key. -/
theorem run_keyed (h : Handler E τ ε) {β : Type} (k : K) (c : E β) (f : K → τ)
    (o : Out (K → τ) ε β) :
    (keyed h β (k, c)).Run f o ↔
      ∃ o', (h β c).Run (f k) o' ∧ o = o'.mapState ((Lens.key τ k).set f) :=
  Act.run_zoom (Lens.key τ k) (h β c) f o

/-- **Per-key opacity**: an operation at `k`, however it ends, leaves every other instance as it
was. -/
theorem keyed_frame {h : Handler E τ ε} {β : Type} {k : K} {c : E β} {f : K → τ}
    {o : Out (K → τ) ε β} (ho : (keyed h β (k, c)).Run f o) {j : K} (hj : j ≠ k) :
    o.state j = f j := by
  obtain ⟨o', -, rfl⟩ := (run_keyed h k c f o).1 ho
  rw [Prog.state_mapState]
  simp [Lens.key, hj]

end Handler

namespace Prog

/-- **Simulation lifts pointwise**: instances that simulate each other through `R` do so, one
per key, through "related at every key". -/
theorem hsim_keyed {τ₁ τ₂ : Type} {R : τ₁ → τ₂ → Prop} {h₁ : Handler E τ₁ ε}
    {h₂ : Handler E τ₂ ε} (hh : HSim R h₁ h₂) :
    HSim (fun (f : K → τ₁) (g : K → τ₂) => ∀ k, R (f k) (g k)) (Handler.keyed h₁)
      (Handler.keyed h₂) := by
  rintro β ⟨k, c⟩ f g b f' hR ho
  obtain ⟨o, ho', he⟩ := (Handler.run_keyed h₁ k c f _).1 ho
  cases o with
  | err _ _ => cases he
  | ok b' t =>
    cases he
    obtain ⟨t₂, ho₂, hR'⟩ := hh β c _ _ _ _ (hR k) ho'
    refine ⟨(Lens.key τ₂ k).set g t₂, (Handler.run_keyed h₂ k c g _).2 ⟨.ok b t₂, ho₂, rfl⟩,
      fun j => ?_⟩
    by_cases hj : j = k
    · simpa [Lens.key, hj] using hR'
    · simpa [Lens.key, hj] using hR j

/-- One instance of `h` per key of `ks`, and no other: an operation at a key outside `ks` has no
outcome. -/
def _root_.Composed.Handler.keyedOn (ks : List K) (h : Handler E τ ε) :
    Handler (Keyed K E) (K → τ) ε :=
  fun β c => if c.1 ∈ ks then Handler.keyed h β c else Act.pick (.list [])

/-- On its keys, `keyedOn` is `keyed`. -/
theorem within_keyedOn (ks : List K) (h : Handler E τ ε) :
    Within (Handler.keyedOn ks h) (Handler.keyed h) := by
  rintro β ⟨k, c⟩ f o ho
  unfold Handler.keyedOn at ho
  by_cases hk : k ∈ ks
  · simpa only [hk, ite_true] using ho
  · simp only [hk, ite_false] at ho
    obtain ⟨x, hx, -⟩ := Act.run_pick.1 ho
    cases hx

/-- **Simulation lifts to the keys in use**: instances that simulate each other through `R` do
so, one per key of `ks`, through "related at every key of `ks`". The other instances are not
compared: no operation reaches them. -/
theorem hsim_keyedOn {τ₁ τ₂ : Type} {R : τ₁ → τ₂ → Prop} {h₁ : Handler E τ₁ ε}
    {h₂ : Handler E τ₂ ε} (hh : HSim R h₁ h₂) (ks : List K) :
    HSim (fun (f : K → τ₁) (g : K → τ₂) => ∀ k ∈ ks, R (f k) (g k)) (Handler.keyedOn ks h₁)
      (Handler.keyedOn ks h₂) := by
  rintro β ⟨k, c⟩ f g b f' hR ho
  unfold Handler.keyedOn at ho ⊢
  by_cases hk : k ∈ ks
  · simp only [hk, ite_true] at ho ⊢
    obtain ⟨o, ho', he⟩ := (Handler.run_keyed h₁ k c f _).1 ho
    cases o with
    | err _ _ => cases he
    | ok b' t =>
      cases he
      obtain ⟨t₂, ho₂, hR'⟩ := hh β c _ _ _ _ (hR k hk) ho'
      refine ⟨(Lens.key τ₂ k).set g t₂, (Handler.run_keyed h₂ k c g _).2 ⟨.ok b t₂, ho₂, rfl⟩,
        fun j hj => ?_⟩
      by_cases hjk : j = k
      · simpa [Lens.key, hjk] using hR'
      · simpa [Lens.key, hjk] using hR j hj
  · simp only [hk, ite_false] at ho
    obtain ⟨x, hx, -⟩ := Act.run_pick.1 ho
    cases hx

/-! ## The frame for whole programs -/

variable {σ α : Type}

/-- Every step-layer part and every operation of the program keeps `I`, however it ends. -/
def Keeps (h : Handler E σ ε) (I : σ → Prop) : {α : Type} → Prog E σ ε α → Prop
  | _, .act x => ∀ s o, I s → x.Run s o → I o.state
  | _, .op c => ∀ s o, I s → (h _ c).Run s o → I o.state
  | _, .bind x f => Keeps h I x ∧ ∀ a, Keeps h I (f a)
  | _, .loop k _ => ∀ a, Keeps h I (k a)

/-- A program whose parts keep `I` keeps it on every logged run, good or failed. -/
theorem runL_keeps {h : Handler E σ ε} {I : σ → Prop} {x : Prog E σ ε α} {s : σ}
    {tr : List (Event E)} {o : Out σ ε α} (hr : RunL h x s tr o) :
    Keeps h I x → I s → I o.state := by
  induction hr with
  | act hx => intro hk hI; exact hk _ _ hI hx
  | op hc => intro hk hI; exact hk _ _ hI hc
  | bindOk _ _ ih₁ ih₂ => intro hk hI; exact ih₂ (hk.2 _) (ih₁ hk.1 hI)
  | bindErr _ ih => intro hk hI; exact ih hk.1 hI
  | loop _ ih =>
    intro hk hI
    refine ih ⟨hk _, fun r => ?_⟩ hI
    cases r with
    | inl a => exact hk
    | inr b =>
      intro s o hI' ho
      rw [Act.run_pure] at ho
      subst ho
      exact hI'

/-- Every operation of the program names a key in `P`. -/
def OpsIn {ρ : Type} (P : K → Prop) : {α : Type} → Prog (Keyed K E) ρ ε α → Prop
  | _, .act _ => True
  | _, .op c => P c.1
  | _, .bind x f => OpsIn P x ∧ ∀ a, OpsIn P (f a)
  | _, .loop k _ => ∀ a, OpsIn P (k a)

variable {ρ : Type}

/-- The keyed handler in the world of a workload over `ρ`. -/
abbrev keyedWorld (ρ : Type) (h : Handler E τ ε) : Handler (Keyed K E) (ρ × (K → τ)) ε :=
  Handler.at (Lens.snd ρ (K → τ)) (Handler.keyed h)

theorem keeps_keyed (h : Handler E τ ε) {P : K → Prop} {j : K} (hj : ¬ P j) (v : τ) :
    ∀ {α : Type} (x : Prog (Keyed K E) ρ ε α), OpsIn P x →
      Keeps (keyedWorld ρ h) (fun w => w.2 j = v) (inWorld (K → τ) x)
  | _, .act x, _ => by
    intro w o hI ho
    obtain ⟨o', -, rfl⟩ := (Act.run_zoom (Lens.fst ρ (K → τ)) x w o).1 ho
    rw [state_mapState]
    exact hI
  | _, .op c, hp => by
    intro w o hI ho
    obtain ⟨o', ho', rfl⟩ := (Act.run_zoom (Lens.snd ρ (K → τ)) _ w o).1 ho
    have hne : j ≠ c.1 := fun he => hj (he ▸ hp)
    have := Handler.keyed_frame (c := c.2) ho' hne
    rw [state_mapState]
    exact this.trans hI
  | _, .bind x f, hp => ⟨keeps_keyed h hj v x hp.1, fun a => keeps_keyed h hj v (f a) (hp.2 a)⟩
  | _, .loop k _, hp => fun a => keeps_keyed h hj v (k a) (hp a)

/-- **The frame for programs.** A workload whose operations all name keys in `P` leaves every
instance outside `P` as it was, on every logged run, good or failed. With `P := (· = k)`: a
program on the instance at `k` cannot change another instance. -/
theorem keyed_frame_prog {h : Handler E τ ε} {P : K → Prop} {x : Prog (Keyed K E) ρ ε α}
    (hp : OpsIn P x) {w : ρ × (K → τ)} {tr : List (Event (Keyed K E))}
    {o : Out (ρ × (K → τ)) ε α} (hr : RunL (keyedWorld ρ h) (inWorld (K → τ) x) w tr o) {j : K}
    (hj : ¬ P j) : o.state.2 j = w.2 j :=
  runL_keeps hr (keeps_keyed h hj (w.2 j) x hp) rfl

/-! ## The driver theorem, per key -/

/-- Keyed events go on the wire with their key. -/
def Matcher.keyed {W : Type} (M : Matcher E W) : Matcher (Keyed K E) (K × W) where
  enc ev := (ev.op.1, M.enc ⟨ev.op.2, ev.res⟩)
  enc_inj := by
    rintro ⟨⟨k, c⟩, b⟩ ⟨⟨k', c'⟩, b'⟩ he
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, he⟩ := he
    cases M.enc_inj _ _ he
    rfl

variable {τ₁ τ₂ : Type}

/-- The relation of two keyed worlds: the same workload state, related instances at every
key. -/
abbrev KWorld (R : τ₁ → τ₂ → Prop) : ρ × (K → τ₁) → ρ × (K → τ₂) → Prop :=
  World fun f g => ∀ k, R (f k) (g k)

/-- Instances that simulate each other do so, one per key, in any world. -/
theorem hsim_keyed_world {R : τ₁ → τ₂ → Prop} {h₁ : Handler E τ₁ ε} {h₂ : Handler E τ₂ ε}
    (hh : HSim R h₁ h₂) : HSim (KWorld (ρ := ρ) (K := K) R) (keyedWorld ρ h₁) (keyedWorld ρ h₂) :=
  hsim_world (hsim_keyed hh)

variable {W Lab Ob : Type} [DecidableEq W] [DecidableEq Ob]

/-- **The driver theorem, per key.** The obligation is the unkeyed driver's: one instance
simulates one model instance. Then a log written with one driver instance per key is never
rejected by the model with one instance per key. This is the case of independent instances: the
driver is `Handler.keyed h₁`. A driver with one shared medium behind all keys is not of that
form; it is covered by `verdict_accepts` with its own `HSim` against `Handler.keyed h₂`. -/
theorem keyed_verdict_accepts {R : τ₁ → τ₂ → Prop} {h₁ : Handler E τ₁ ε} {h₂ : Handler E τ₂ ε}
    (hh : HSim R h₁ h₂) (M : Matcher (Keyed K E) W) (acts : Lab → Prog (Keyed K E) ρ ε α)
    (view : ρ → Ob) {w w' : ρ × (K → τ₁)} {v : ρ × (K → τ₂)} (hR : KWorld R w v)
    {lines : List (Line Lab W Ob)}
    (hs : Steps (WStep (keyedWorld ρ h₁) M (fun l => inWorld (K → τ₁) (acts l))
      (fun w => view w.1)) w lines w') {n : Nat} {ends : List (ρ × (K → τ₂))}
    (hv : verdict n (keyedWorld ρ h₂) M (fun l => inWorld (K → τ₂) (acts l))
      (fun w => view w.1) [v] lines = some ends) :
    ∃ v' ∈ ends, KWorld R w' v' :=
  verdict_accepts (hsim_keyed_world hh) M (fun l => psim_world _ (acts l))
    (fun _ _ hR => congrArg view hR.1) hR hs hv

theorem listed_keyedWorld {h : Handler E τ ε} (hl : ∀ β (c : E β), (h β c).Listed) :
    ∀ β (c : Keyed K E β), (keyedWorld ρ h β c).Listed :=
  fun β c => Act.listed_zoom _ _ (Act.listed_zoom _ _ (hl β c.2))

/-- **The keyed driver's log is accepted**, for a listed model instance and listed actions, with
enough fuel. -/
theorem keyed_driver_accepted {R : τ₁ → τ₂ → Prop} {h₁ : Handler E τ₁ ε} {h₂ : Handler E τ₂ ε}
    (hh : HSim R h₁ h₂) (M : Matcher (Keyed K E) W) (acts : Lab → Prog (Keyed K E) ρ ε α)
    (view : ρ → Ob) (hl : ∀ β (c : E β), (h₂ β c).Listed) (hla : ∀ l, Listed (acts l))
    {w w' : ρ × (K → τ₁)} {v : ρ × (K → τ₂)} (hR : KWorld R w v)
    {lines : List (Line Lab W Ob)}
    (hs : Steps (WStep (keyedWorld ρ h₁) M (fun l => inWorld (K → τ₁) (acts l))
      (fun w => view w.1)) w lines w') :
    ∃ n, ∃ v' ∈ checkLines n (keyedWorld ρ h₂) M (fun l => inWorld (K → τ₂) (acts l))
      (fun w => view w.1) [v] lines, KWorld R w' v' :=
  driver_accepted (hsim_keyed_world hh) M (fun l => psim_world _ (acts l))
    (fun _ _ hR => congrArg view hR.1) (listed_keyedWorld hl)
    (fun l => listed_lift _ _ (hla l)) hR hs

end Prog

end

end Composed
