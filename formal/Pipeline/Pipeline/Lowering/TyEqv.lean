import Pipeline.Lowering.Back

/-!
# Equivalent IR types (F0020, L3)

Spock's IR writes one type several ways: an integer literal has type `int` where the field it
fills is a range, a parameter has the type of its argument expression where the body reads it
at the declared type. `VT` does not tell them apart (every integer type types every integer,
ranges being checked on states), so the lift may treat them as one.

`tyEqv p f a b`: `a` and `b` are equal, both integer types, or the same type constructor over
equivalent components (`f` bounds the recursion). `VT.eqv`: a value of type `a` has type `b`.
`Sim.retype` (`Pipeline/Lowering/Sim.lean`): a sound lift is sound at every equivalent type
annotation.
-/

namespace Pipeline.Lowering

open SpockIR (Program TyId Ty)

/-- The recursion bound of `tyEqv` in the lift. -/
def tyFuel : Nat := 64

/-- **`a` and `b` type the same IR values.** -/
def tyEqv (p : Program) : Nat → TyId → TyId → Bool
  | 0, a, b => a == b
  | f + 1, a, b => a == b || (isIntB p a && isIntB p b) ||
    match p.tys[a]?, p.tys[b]? with
    | some (.set e), some (.set e') => tyEqv p f e e'
    | some (.seq e), some (.seq e') => tyEqv p f e e'
    | some (.map k v), some (.map k' v') => tyEqv p f k k' && tyEqv p f v v'
    | some (.tuple ts), some (.tuple us) =>
      ts.length == us.length && (ts.zip us).all fun (x, y) => tyEqv p f x y
    | _, _ => false

/-- Pointwise `tyEqv`. -/
def tyEqvL (p : Program) (f : Nat) (ts us : List TyId) : Bool :=
  ts.length == us.length && (ts.zip us).all fun (x, y) => tyEqv p f x y

variable {p : Program}

theorem VTE.mono {e e' : TyId} (h : ∀ x, VT p e x → VT p e' x) :
    ∀ {xs : List IVal}, VTE p e xs → VTE p e' xs
  | [], _ => trivial
  | _ :: _, hx => ⟨h _ hx.1, VTE.mono h hx.2⟩

theorem VTM.mono {k v k' v' : TyId} (hk : ∀ x, VT p k x → VT p k' x)
    (hv : ∀ x, VT p v x → VT p v' x) : ∀ {es : List (IVal × IVal)}, VTM p k v es → VTM p k' v' es
  | [], _ => trivial
  | _ :: _, h => ⟨⟨hk _ h.1.1, hv _ h.1.2⟩, VTM.mono hk hv h.2⟩

theorem VTL.mono {r : TyId → TyId → Prop} (h : ∀ a b x, r a b → VT p a x → VT p b x) :
    ∀ {ts us : List TyId} {xs : List IVal}, ts.length = us.length →
      (∀ a b, (a, b) ∈ ts.zip us → r a b) → VTL p ts xs → VTL p us xs
  | [], [], [], _, _, _ => trivial
  | t :: ts, u :: us, x :: xs, hl, hr, hx =>
    ⟨h t u x (hr t u (by simp)) hx.1,
      VTL.mono h (by simpa using hl) (fun a b hm => hr a b (by simp [hm])) hx.2⟩
  | [], _ :: _, _, hl, _, _ | _ :: _, [], _, hl, _, _ => by simp at hl
  | [], [], _ :: _, _, _, hx | _ :: _, _ :: _, [], _, _, hx => hx.elim

/-- A value of an integer type is an integer. -/
theorem VT.int_of {t : TyId} {x : IVal} (ht : isIntB p t = true) (h : VT p t x) :
    ∃ n, x = .int n := by
  have hi := isInt_of ht
  cases x with
  | int n => exact ⟨n, rfl⟩
  | bool _ => rcases hi with h' | h' | ⟨_, _, h'⟩ <;> simp [VT, h'] at h
  | atom _ _ => rcases hi with h' | h' | ⟨_, _, h'⟩ <;> simp [VT, h'] at h
  | struct _ _ => rcases hi with h' | h' | ⟨_, _, h'⟩ <;> simp [VT, h'] at h
  | ctor _ _ _ => rcases hi with h' | h' | ⟨_, _, h'⟩ <;> simp [VT, h'] at h
  | tuple _ => rcases hi with h' | h' | ⟨_, _, h'⟩ <;> simp [VT, h'] at h
  | set _ => rcases hi with h' | h' | ⟨_, _, h'⟩ <;> simp [VT, h'] at h
  | seq _ => rcases hi with h' | h' | ⟨_, _, h'⟩ <;> simp [VT, h'] at h
  | map _ => rcases hi with h' | h' | ⟨_, _, h'⟩ <;> simp [VT, h'] at h

theorem vt_set {a e : TyId} {x : IVal} (h : p.tys[a]? = some (.set e)) :
    VT p a x ↔ ∃ es, x = .set es ∧ VTE p e es ∧ IInc es := by
  cases x <;> simp [VT, h, IsInt]

theorem vt_seq {a e : TyId} {x : IVal} (h : p.tys[a]? = some (.seq e)) :
    VT p a x ↔ ∃ es, x = .seq es ∧ VTE p e es := by
  cases x <;> simp [VT, h, IsInt]

theorem vt_map {a k v : TyId} {x : IVal} (h : p.tys[a]? = some (.map k v)) :
    VT p a x ↔ ∃ es, x = .map es ∧ VTM p k v es ∧ IIncK es := by
  cases x <;> simp [VT, h, IsInt]
  constructor
  · rintro ⟨_, _, ⟨rfl, rfl⟩, h1, h2⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨_, _, ⟨rfl, rfl⟩, h1, h2⟩

theorem vt_tuple {a : TyId} {ts : List TyId} {x : IVal} (h : p.tys[a]? = some (.tuple ts)) :
    VT p a x ↔ ∃ es, x = .tuple es ∧ VTL p ts es := by
  cases x <;> simp [VT, h, IsInt]

/-- **A value of type `a` has every equivalent type.** -/
theorem VT.eqv : ∀ (f : Nat) {a b : TyId} {x : IVal}, tyEqv p f a b = true → VT p a x → VT p b x
  | 0, a, b, x, h, hx => by simp only [tyEqv, beq_iff_eq] at h; exact h ▸ hx
  | f + 1, a, b, x, h, hx => by
    simp only [tyEqv, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with (rfl | ⟨ha, hb⟩) | h
    · exact hx
    · obtain ⟨n, rfl⟩ := VT.int_of ha hx
      exact isInt_of hb
    · split at h
      · next e e' h1 h2 =>
        obtain ⟨es, rfl, h3, h4⟩ := (vt_set h1).1 hx
        exact (vt_set h2).2 ⟨es, rfl, VTE.mono (fun y hy => VT.eqv f h hy) h3, h4⟩
      · next e e' h1 h2 =>
        obtain ⟨es, rfl, h3⟩ := (vt_seq h1).1 hx
        exact (vt_seq h2).2 ⟨es, rfl, VTE.mono (fun y hy => VT.eqv f h hy) h3⟩
      · next k v k' v' h1 h2 =>
        simp only [Bool.and_eq_true] at h
        obtain ⟨es, rfl, h3, h4⟩ := (vt_map h1).1 hx
        exact (vt_map h2).2 ⟨es, rfl, VTM.mono (fun y hy => VT.eqv f h.1 hy)
          (fun y hy => VT.eqv f h.2 hy) h3, h4⟩
      · next ts us h1 h2 =>
        simp only [Bool.and_eq_true] at h
        obtain ⟨es, rfl, h3⟩ := (vt_tuple h1).1 hx
        refine (vt_tuple h2).2 ⟨es, rfl, VTL.mono (r := fun a b => tyEqv p f a b = true)
          (fun a b y hr hy => VT.eqv f hr hy) ?_ (fun a b hm => ?_) h3⟩
        · simpa using h.1
        · exact (List.all_eq_true.1 h.2 (a, b) hm)
      · cases h

theorem VTL.eqv {f : Nat} {ts us : List TyId} {xs : List IVal} (h : tyEqvL p f ts us = true)
    (hx : VTL p ts xs) : VTL p us xs := by
  simp only [tyEqvL, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  exact VTL.mono (r := fun a b => tyEqv p f a b = true) (fun a b y hr hy => VT.eqv f hr hy) h.1
    (fun a b hm => h.2 (a, b) hm) hx

end Pipeline.Lowering
