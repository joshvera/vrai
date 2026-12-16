import Discipline.Clean

/-!
# The translator, as a relation

`trStep` (`Discipline.Translate`) runs in a state monad that numbers variables and collects the
functions that are passed a state. This file reads a successful run of it as a derivation of
`Tr`, an inductive relation between a step and its term that mentions no monad: the fresh
variables are any variables past a bound, and every expression the translator checked is
`Clean` in the final list of functions. `Discipline.Sound` proves the meaning of a term by
induction on `Tr`.
-/

namespace Discipline

open SpockIR
open Composed.Source (Var)

/-- The translator's monad. -/
abbrev X := StateT (List FnReq) TM

/-- A run of the translator's monad that succeeds with `r`. -/
def Ok {α : Type} (x : X α) (st : List FnReq) (k : Nat) (r : (α × List FnReq) × Nat) : Prop :=
  x st k = .ok r

/-- A bind of the translator's monad succeeds when both halves do. -/
theorem X.bind_ok {α β : Type} {x : X α} {f : α → X β} {st : List FnReq} {k : Nat}
    {r : (β × List FnReq) × Nat} :
    Ok (x >>= f) st k r ↔ ∃ a st1 k1, Ok x st k ((a, st1), k1) ∧ Ok (f a) st1 k1 r := by
  simp only [Ok, bind, StateT.bind, Except.bind]
  cases h : x st k with
  | error e => simp
  | ok v =>
    obtain ⟨⟨a, st1⟩, k1⟩ := v
    exact ⟨fun h => ⟨a, st1, k1, rfl, h⟩, fun ⟨_, _, _, h1, h2⟩ => by cases h1; exact h2⟩

/-- A refusal is no success. -/
@[simp] theorem X.throw_ok {α : Type} {s : String} {st : List FnReq} {k : Nat}
    {r : (α × List FnReq) × Nat} : Ok (throw s : X α) st k r ↔ False := by
  constructor
  · intro h; cases h
  · exact False.elim

/-- A pure step changes no state. -/
@[simp] theorem X.pure_ok {α : Type} {a : α} {st : List FnReq} {k : Nat}
    {r : (α × List FnReq) × Nat} : Ok (pure a : X α) st k r ↔ r = ((a, st), k) := by
  show Except.ok ((a, st), k) = _ ↔ _
  constructor
  · intro h; cases h; rfl
  · intro h; rw [h]

/-- A fresh variable is the counter, which goes up by one. -/
@[simp] theorem X.fresh_ok {st : List FnReq} {k : Nat} {r : (Var × List FnReq) × Nat} :
    Ok (_root_.liftM fresh : X Var) st k r ↔ r = ((k, st), k + 1) := by
  show Except.ok ((k, st), k + 1) = _ ↔ _
  constructor
  · intro h; cases h; rfl
  · intro h; rw [h]

/-- Recording requirements prepends them. -/
@[simp] theorem X.modify_ok {rs : List FnReq} {st : List FnReq} {k : Nat}
    {r : (Unit × List FnReq) × Nat} :
    Ok (modify (fun x => rs ++ x) : X Unit) st k r ↔ r = (((), rs ++ st), k) := by
  show Except.ok (((), rs ++ st), k) = _ ↔ _
  constructor
  · intro h; cases h; rfl
  · intro h; rw [h]

/-- Read a hypothesis about a run of the translator's monad one step at a time. -/
macro "xs" "at" h:ident : tactic => `(tactic|
  simp only [X.bind_ok, X.pure_ok, X.throw_ok, X.fresh_ok, X.modify_ok, false_and, and_false,
    exists_false, exists_const] at $h:ident)

variable {L : Layout} {F : Fr}

/-- A successful `needClean`: the expression is clean, its requirements are recorded. -/
theorem needClean_ok {e : Expr} {w : String} {st : List FnReq} {k : Nat}
    {r : (Unit × List FnReq) × Nat} (h : Ok (needClean L F e w) st k r) :
    ∃ rs, cleanE L.cf F.sh.view efuel e = some rs ∧ r = (((), rs ++ st), k) := by
  unfold needClean at h
  cases hc : cleanE L.cf F.sh.view efuel e with
  | none => simp [hc] at h
  | some rs => exact ⟨rs, rfl, by simpa [hc] using h⟩

/-- A successful `needCleanD`. -/
theorem needCleanD_ok {d : Domain} {w : String} {st : List FnReq} {k : Nat}
    {r : (Unit × List FnReq) × Nat} (h : Ok (needCleanD L F d w) st k r) :
    ∃ rs, cleanD L.cf F.sh.view efuel d = some rs ∧ r = (((), rs ++ st), k) := by
  unfold needCleanD at h
  cases hc : cleanD L.cf F.sh.view efuel d with
  | none => simp [hc] at h
  | some rs => exact ⟨rs, rfl, by simpa [hc] using h⟩

/-- A recorded clean expression is `Clean` in every list that holds the record. -/
theorem needClean_spec {e : Expr} {w : String} {st : List FnReq} {k : Nat}
    {r : (Unit × List FnReq) × Nat} (h : Ok (needClean L F e w) st k r) :
    ∃ st', r = (((), st'), k) ∧ st ⊆ st' ∧ ∀ S, st' ⊆ S → Clean L.cf S F.sh.view e := by
  obtain ⟨rs, hrs, rfl⟩ := needClean_ok h
  exact ⟨_, rfl, List.subset_append_right _ _, fun S hS =>
    ⟨efuel, rs, hrs, fun x hx => hS (List.mem_append_left _ hx)⟩⟩

/-- A recorded clean domain is `CleanD` in every list that holds the record. -/
theorem needCleanD_spec {d : Domain} {w : String} {st : List FnReq} {k : Nat}
    {r : (Unit × List FnReq) × Nat} (h : Ok (needCleanD L F d w) st k r) :
    ∃ st', r = (((), st'), k) ∧ st ⊆ st' ∧ ∀ S, st' ⊆ S → CleanD L.cf S F.sh.view d := by
  obtain ⟨rs, hrs, rfl⟩ := needCleanD_ok h
  exact ⟨_, rfl, List.subset_append_right _ _, fun S hS =>
    ⟨efuel, rs, hrs, fun x hx => hS (List.mem_append_left _ hx)⟩⟩

/-! ## Loops -/

/-- A left fold as a relation: `R a b b'` relates the accumulator before and after `a`. -/
def Fold {α β : Type} (R : α → β → β → Prop) : List α → β → β → Prop
  | [], b, b' => b' = b
  | a :: l, b, b' => ∃ b1, R a b b1 ∧ Fold R l b1 b'

/-- A successful `for` loop of the translator whose body always goes on: the counter is
unchanged, the requirements grow, and the accumulators are related step by step. -/
theorem X.forIn_spec {α β : Type} {f : α → β → X (ForInStep β)}
    {R : List FnReq → α → β → β → Prop}
    (hR : ∀ S S' a b b', S ⊆ S' → R S a b b' → R S' a b b')
    (hf : ∀ a b st k r, Ok (f a b) st k r →
      ∃ b' st', r = ((.yield b', st'), k) ∧ st ⊆ st' ∧ ∀ S, st' ⊆ S → R S a b b') :
    ∀ (l : List α) (b : β) (st : List FnReq) (k : Nat) (r : (β × List FnReq) × Nat),
      Ok (forIn l b f) st k r →
      ∃ b' st', r = ((b', st'), k) ∧ st ⊆ st' ∧ ∀ S, st' ⊆ S → Fold (R S) l b b'
  | [], b, st, k, r, h => by
    rw [List.forIn_nil, X.pure_ok] at h
    exact ⟨b, st, h, List.Subset.refl _, fun _ _ => rfl⟩
  | a :: l, b, st, k, r, h => by
    rw [List.forIn_cons, X.bind_ok] at h
    obtain ⟨x, st1, k1, h1, h2⟩ := h
    obtain ⟨b1, st1', hr1, hs1, hq1⟩ := hf a b st k _ h1
    cases hr1
    obtain ⟨b', st', hr, hs, hq⟩ := X.forIn_spec hR hf l b1 st1 k r h2
    exact ⟨b', st', hr, hs1.trans hs, fun S hS => ⟨b1, hq1 S (hs.trans hS), hq S hS⟩⟩

/-- A fold over no accumulator holds of every element. -/
theorem Fold.unit {α : Type} {R : α → Prop} :
    ∀ {l : List α}, Fold (fun a (_ _ : PUnit) => R a) l ⟨⟩ ⟨⟩ → ∀ a ∈ l, R a
  | [], _, _, ha => nomatch ha
  | a :: l, h, x, hx => by
    obtain ⟨_, h1, h2⟩ := h
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h1
    · exact Fold.unit h2 x hx

/-! ## The forms that pass a handler on -/

/-- `let l = v`: `v` is clean and `l` is data, or `v` is a local and `l` takes its shape, or `v`
is the handler half of an operation's result (at a key: the instance). -/
def LetOK (cf : List Nat) (S : List FnReq) (sh : Shapes) (v : Expr) (shp : Shape) : Prop :=
  (Clean cf S sh.view v ∧ shp = .data) ∨ (∃ b, exprKind v = .local_ b ∧ shp = sh.get b) ∨
    (∃ b ty h, exprKind v = .component (.mk (.local_ b) ty) 0 ∧ sh.get b = .pair h ∧
      shp = .hnd h) ∨
    ∃ b ty h hb c av, exprKind v = .component (.mk (.local_ b) ty) 0 ∧
      sh.get b = .pairAt h hb c av ∧ shp = .inst h hb c av

/-- What a successful `letShape` gives: the bound expression is as `LetOK` says. -/
theorem letShape_spec {v : Expr} {st : List FnReq} {k : Nat} {r : (Shape × List FnReq) × Nat}
    (h : Ok (letShape L F v) st k r) :
    ∃ shp st', r = ((shp, st'), k) ∧ st ⊆ st' ∧ ∀ S, st' ⊆ S → LetOK L.cf S F.sh v shp := by
  unfold letShape at h
  cases hc : cleanE L.cf F.sh.view efuel v with
  | some rs =>
    simp only [hc, X.bind_ok, X.modify_ok, X.pure_ok] at h
    obtain ⟨_, _, _, h1, rfl⟩ := h
    cases h1
    exact ⟨_, _, rfl, List.subset_append_right _ _, fun S hS =>
      Or.inl ⟨⟨efuel, rs, hc, fun x hx => hS (List.mem_append_left _ hx)⟩, rfl⟩⟩
  | none =>
    simp only [hc] at h
    split at h
    · next b hb =>
      rw [X.pure_ok] at h
      exact ⟨_, _, h, List.Subset.refl _, fun S _ => Or.inr (Or.inl ⟨b, hb, rfl⟩)⟩
    · next b ty hb =>
      split at h
      · next hh hp =>
        rw [X.pure_ok] at h
        exact ⟨_, _, h, List.Subset.refl _, fun S _ =>
          Or.inr (Or.inr (Or.inl ⟨b, ty, hh, hb, hp, rfl⟩))⟩
      · next hh hb' c av hp =>
        rw [X.pure_ok] at h
        exact ⟨_, _, h, List.Subset.refl _, fun S _ =>
          Or.inr (Or.inr (Or.inr ⟨b, ty, hh, hb', c, av, hb, hp, rfl⟩))⟩
      · xs at h
    · xs at h

/-- The receiver of an operation: the carrier field of a state, or a handler local. -/
def Recv (cf : Nat) (sh : Shapes) (e : Expr) (h : Var) : Prop :=
  (∃ s ty, exprKind e = .field (.mk (.local_ s) ty) cf ∧ sh.get s = .st h) ∨
    ∃ l, exprKind e = .local_ l ∧ sh.get l = .hnd h

/-- The receiver of an operation at a key: `s.cf[k]` for a state `s` and a local `k` that holds
data (or the key of an earlier operation). -/
def RecvK (cf : Nat) (sh : Shapes) (e : Expr) (h : Var) (kl : LocalId) (ke : Expr) : Prop :=
  ∃ s ty ty', exprKind e = .index (.mk (.field (.mk (.local_ s) ty) cf) ty') ke ∧
    exprKind ke = .local_ kl ∧ sh.get s = .st h ∧ (sh.get kl).view = .data

/-- The receiver of an operation on an instance: a local holding the instance an operation at
a key returned. -/
def RecvI (sh : Shapes) (e : Expr) (h h₀ av : Var) : Prop :=
  ∃ l c, exprKind e = .local_ l ∧ sh.get l = .inst h h₀ c (some av)

theorem instRecv_spec {F : Fr} {e : Expr} {h h₀ av : Var} (hr : instRecv F e = some (h, h₀, av)) :
    RecvI F.sh e h h₀ av := by
  unfold instRecv at hr
  split at hr
  · next l he =>
    split at hr
    · next h1 h01 c av1 hs =>
      cases hr
      exact ⟨l, c, he, hs⟩
    · cases hr
  · cases hr

/-- What a successful `receiver` gives: the expression is a receiver with the handle variable
returned, at the key it returns if any. -/
theorem receiver_spec {e : Expr} {st : List FnReq} {k : Nat}
    {r : ((Var × Option (LocalId × Expr)) × List FnReq) × Nat}
    (h : Ok (receiver L F e) st k r) : ∃ hv key, r = (((hv, key), st), k) ∧
      (key = none → Recv L.cf0 F.sh e hv) ∧
      ∀ kl ke, key = some (kl, ke) → RecvK L.cf0 F.sh e hv kl ke := by
  unfold receiver at h
  dsimp only at h
  split at h
  · next s ty i he =>
    split at h
    · xs at h
    · split at h
      · next hv hs =>
        split at h
        · next hi =>
          split at h
          · xs at h
          · rw [X.pure_ok] at h
            have hi' : i = L.cf0 := by simpa using hi
            subst hi'
            exact ⟨hv, none, h, fun _ => Or.inl ⟨s, ty, he, hs⟩, fun _ _ hk => by cases hk⟩
        · xs at h
      · xs at h
  · next s ty i ty' ke he =>
    split at h
    · xs at h
    · split at h
      · next hv kl hs hk =>
        split at h
        · xs at h
        · next hi =>
          split at h
          · xs at h
          · next hd =>
            split at h
            · xs at h
            · rw [X.pure_ok] at h
              have hi' : i = L.cf0 := by simpa using hi
              subst hi'
              refine ⟨hv, some (kl, ke), h, fun hn => absurd hn (by simp), fun kl' ke' hk' => ?_⟩
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hk')
              exact ⟨s, ty, ty', he, hk, hs, by simpa using hd⟩
      · xs at h
  · next l he =>
    split at h
    · next hv hs =>
      split at h
      · xs at h
      · rw [X.pure_ok] at h
        exact ⟨hv, none, h, fun _ => Or.inr ⟨l, he, hs⟩, fun _ _ hk => by cases hk⟩
    · xs at h
  · xs at h

/-- An expression clean for a set of functions is clean for a larger one. -/
theorem Clean.mono {cf : List Nat} {S S' : List FnReq} {sh : Shapes} {e : Expr} (hS : S ⊆ S')
    (h : Clean cf S sh e) : Clean cf S' sh e :=
  let ⟨m, rs, h1, h2⟩ := h
  ⟨m, rs, h1, fun r hr => hS (h2 r hr)⟩

/-- One update of a yielded state: it puts a handler local in the carrier field, which is then
the handle, or it is clean and off the carrier field. -/
def UpStep (cf : Nat) (cs : List Nat) (S : List FnReq) (sh : Shapes) (u : List PathStep × Expr)
    (h h1 : Var) : Prop :=
  (u.1 = [.field cf] ∧ ∃ hl, exprKind u.2 = .local_ hl ∧ sh.get hl = .hnd h1) ∨
    ∃ i rest, u.1 = .field i :: rest ∧ i ≠ cf ∧ h1 = h ∧ Clean cs S sh.view u.2 ∧
      ∀ ix, PathStep.index ix ∈ rest → Clean cs S sh.view ix

/-- The forms of a yielded value, with the handle each carries. -/
inductive YForm (cf : Nat) (cs : List Nat) (S : List FnReq) (sh : Shapes) : Expr → Var → Prop
  | loc {e : Expr} {s : LocalId} {h : Var} : exprKind e = .local_ s → sh.get s = .st h →
      YForm cf cs S sh e h
  | upd {e : Expr} {s : LocalId} {ty : TyId} {ups : List (List PathStep × Expr)} {h0 : Var}
      {b : Var × Bool} : exprKind e = .update (.mk (.local_ s) ty) ups → sh.get s = .st h0 →
      Fold (fun u (b b' : Var × Bool) => UpStep cf cs S sh u b.1 b'.1) ups (h0, false) b →
      YForm cf cs S sh e b.1
  | struct {e : Expr} {t : TypeId} {fs : List Expr} {c : Expr} {hl : LocalId} {h : Var} :
      exprKind e = .struct t fs → fs[cf]? = some c → exprKind c = .local_ hl →
      sh.get hl = .hnd h → (∀ f i, (f, i) ∈ fs.zipIdx → i ≠ cf → Clean cs S sh.view f) →
      YForm cf cs S sh e h

/-- What a successful `yieldHandle` gives: the yielded expression has one of the forms of
`YForm`, with the handle variable returned. -/
theorem yieldHandle_spec {e : Expr} {st : List FnReq} {k : Nat} {r : (Var × List FnReq) × Nat}
    (h : Ok (yieldHandle L F e) st k r) :
    ∃ hv st', r = ((hv, st'), k) ∧ st ⊆ st' ∧ ∀ S, st' ⊆ S → YForm L.cf0 L.cf S F.sh e hv := by
  unfold yieldHandle at h
  split at h
  · next s he =>
    split at h
    · next hv hs =>
      rw [X.pure_ok] at h
      exact ⟨_, _, h, List.Subset.refl _, fun S _ => .loc he hs⟩
    · xs at h
  · next s ty ups he =>
    split at h
    · next h0 hs =>
      dsimp only at h
      rw [X.bind_ok] at h
      obtain ⟨b, st1, k1, h1, h2⟩ := h
      rw [X.pure_ok] at h2
      refine (X.forIn_spec
        (R := fun S u (b b' : Var × Bool) => UpStep L.cf0 L.cf S F.sh u b.1 b'.1)
        (fun S S' u b b' hS hu => by
          rcases hu with hu | ⟨i, rest, h1, h2, h3, h4, h5⟩
          · exact Or.inl hu
          · exact Or.inr ⟨i, rest, h1, h2, h3, h4.mono hS, fun ix hix => (h5 ix hix).mono hS⟩)
        ?_ _ _ _ _ _ h1).elim ?_
      rotate_left
      · rintro b' ⟨st', hr, hsub, hq⟩
        cases hr
        exact ⟨_, _, h2, hsub, fun S hS => .upd he hs (hq S hS)⟩
      · intro u b st k r h
        obtain ⟨path, v⟩ := u
        dsimp only at h
        split at h
        · next i =>
          split at h
          · next hi =>
            have hi' : i = L.cf0 := by simpa using hi
            subst hi'
            have key : ∀ x : Unit, Ok (match exprKind v with
                | ExprKind.local_ hl =>
                  match F.sh.get hl with
                  | Shape.hnd h' => (pure (ForInStep.yield (h', true)) : X _)
                  | _ => do
                    throw "a yield that puts a non-handler in the carrier field"
                    pure (ForInStep.yield (b.fst, true))
                | _ => do
                  throw "a yield that puts an expression in the carrier field"
                  pure (ForInStep.yield (b.fst, true))) st k r →
                ∃ b' st', r = ((ForInStep.yield b', st'), k) ∧ st ⊆ st' ∧
                  ∀ S, st' ⊆ S → UpStep L.cf0 L.cf S F.sh ([PathStep.field L.cf0], v) b.1 b'.1 := by
              intro _ h
              split at h
              · next hl hv =>
                split at h
                · next h' hh =>
                  rw [X.pure_ok] at h
                  exact ⟨_, _, h, List.Subset.refl _, fun S _ => Or.inl ⟨rfl, hl, hv, hh⟩⟩
                · xs at h
              · xs at h
            split at h
            · xs at h
            · exact key () h
          · next hi =>
            have hi' : i ≠ L.cf0 := by simpa using hi
            xs at h
            obtain ⟨_, st1, _, h1, rfl⟩ := h
            obtain ⟨st', hr, hs, hq⟩ := needClean_spec h1
            cases hr
            exact ⟨_, _, rfl, hs, fun S hS =>
              Or.inr ⟨i, [], rfl, hi', rfl, hq S hS, fun _ hx => nomatch hx⟩⟩
        · next _ i rest _ =>
          split at h
          · xs at h
          · next hi =>
            have hi' : i ≠ L.cf0 := by simpa using hi
            rw [X.bind_ok] at h
            obtain ⟨_, st1, k1, h1, h2⟩ := h
            refine (X.forIn_spec
              (R := fun S (p : PathStep) (_ _ : PUnit) =>
                ∀ ix, p = PathStep.index ix → Clean L.cf S F.sh.view ix)
              (fun S S' p _ _ hS hp ix hix => (hp ix hix).mono hS) ?_ _ _ _ _ _ h1).elim ?_
            rotate_left
            · rintro _ ⟨st1', hr1, hs1, hq1⟩
              cases hr1
              xs at h2
              obtain ⟨_, st2, _, h3, rfl⟩ := h2
              obtain ⟨st', hr, hs, hq⟩ := needClean_spec h3
              cases hr
              refine ⟨_, _, rfl, hs1.trans hs, fun S hS =>
                Or.inr ⟨i, rest, rfl, hi', rfl, hq S hS, fun ix hix => ?_⟩⟩
              exact Fold.unit (R := fun p => ∀ ix, p = PathStep.index ix → Clean L.cf S F.sh.view ix)
                (hq1 S (hs.trans hS)) _ hix ix rfl
            · intro p _ st k r h
              split at h
              · next ix =>
                xs at h
                obtain ⟨_, st1, _, h1, rfl⟩ := h
                obtain ⟨st', hr, hs, hq⟩ := needClean_spec h1
                cases hr
                exact ⟨_, _, rfl, hs, fun S hS ix' hix' => by cases hix'; exact hq S hS⟩
              · next hne =>
                rw [X.pure_ok] at h
                exact ⟨_, _, h, List.Subset.refl _, fun S _ ix hix => absurd hix (hne ix)⟩
        · xs at h
    · xs at h
  · next t fs he =>
    dsimp only at h
    split at h
    · xs at h
    · split at h
      · xs at h
      · next c hc =>
        split at h
        · next hl hcl =>
          split at h
          · next hv hh =>
            rw [X.bind_ok] at h
            obtain ⟨_, st1, k1, h1, h2⟩ := h
            rw [X.pure_ok] at h2
            refine (X.forIn_spec
              (R := fun S (x : Expr × Nat) (_ _ : PUnit) => x.2 ≠ L.cf0 → Clean L.cf S F.sh.view x.1)
              (fun S S' p _ _ hS hp hne => (hp hne).mono hS) ?_ _ _ _ _ _ h1).elim ?_
            rotate_left
            · rintro _ ⟨st1', hr1, hs1, hq1⟩
              cases hr1
              exact ⟨_, _, h2, hs1, fun S hS => .struct he hc hcl hh fun f i hfi hi =>
                Fold.unit (R := fun (x : Expr × Nat) => x.2 ≠ L.cf0 → Clean L.cf S F.sh.view x.1)
                  (hq1 S hS) _ hfi hi⟩
            · intro x _ st k r h
              obtain ⟨f, i⟩ := x
              dsimp only at h
              split at h
              · xs at h
                obtain ⟨_, st1, _, h1, rfl⟩ := h
                obtain ⟨st', hr, hs, hq⟩ := needClean_spec h1
                cases hr
                exact ⟨_, _, rfl, hs, fun S hS _ => hq S hS⟩
              · next hi =>
                rw [X.pure_ok] at h
                exact ⟨_, _, h, List.Subset.refl _, fun S _ hne => absurd hne (by simpa using hi)⟩
          · xs at h
        · xs at h
  · xs at h

/-- The shape of an operation's result at a key. -/
def instShape (res : Bool) (h h₀ av : Var) : Shape :=
  if res then .pairAt h h₀ 0 (some av) else .inst h h₀ 0 (some av)

/-- The shapes after an operation at the key in `kl` binds `l`. -/
def keyShapes (sh : Shapes) (kl : LocalId) (av : Var) (l : LocalId) (shp : Shape) : Shapes :=
  (sh.set kl (.key av)).set l shp

/-- The yields on a per-key carrier (`keyedYield`), with their terms, whose new variables are
`k` or later. -/
inductive KY (L : Layout) (S : List FnReq) (F : Fr) (k : Nat) : Expr → ITm → Prop
  /-- `{..s, …, cf[k]: h}`: the updates before the last carry `h₀`, and `h` is the instance an
  operation at `k` returned from `h₀`. -/
  | upd {e b ke v : Expr} {ups : List (List PathStep × Expr)} {kl hl : LocalId} {h1 h0 av x : Var}
      {c : Nat} :
      exprKind e = .update b (ups ++ [([.field L.cf0, .index ke], v)]) → exprKind ke = .local_ kl →
      exprKind v = .local_ hl → F.sh.get hl = .inst h1 h0 c (some av) → F.sh.get kl = .key av →
      YForm L.cf0 L.cf S F.sh (.mk (.update b ups) (exprTy e)) h0 → k ≤ x →
      KY L S F k e (.act x (.val (.mk (.update b ups) (exprTy e))) [F.fr] (.ret x h1))
  /-- `State { …, cf: { x -> h for x: D } }`: with `h` in the carrier field, a yield of
  `yieldHandle`. -/
  | fill {e c body : Expr} {t : TypeId} {fs : List Expr} {ml hl : LocalId} {d : Domain}
      {h m : Var} :
      exprKind e = .struct t fs → fs[L.cf0]? = some c → exprKind c = .mapOf ml d body →
      exprKind body = .local_ hl → ml ≠ hl → CleanD L.cf S F.sh.view d →
      YForm L.cf0 L.cf S F.sh (.mk (.struct t (fs.set L.cf0 body)) (exprTy e)) h → k ≤ m →
      KY L S F k e (.act m (.val c) [F.fr]
        (.fill (m + 1) (m + 2) [] h [m] (.act (m + 3) (.val e) [F.fr] (.ret (m + 3) (m + 1)))))

/-- A keyed yield's term has its variables past any earlier bound. -/
theorem KY.mono {S : List FnReq} {F : Fr} {k : Nat} {e : Expr} {t : ITm} (h : KY L S F k e t) :
    ∀ {k0 : Nat}, k0 ≤ k → KY L S F k0 e t := by
  intro k0 hk
  cases h with
  | upd h1 h2 h3 h4 h5 h6 h7 => exact .upd h1 h2 h3 h4 h5 h6 (Nat.le_trans hk h7)
  | fill h1 h2 h3 h4 h5 h6 h7 h8 => exact .fill h1 h2 h3 h4 h5 h6 h7 (Nat.le_trans hk h8)

/-- What a successful `keyedYield` gives: nothing, or a term of a yield of `KY`. -/
theorem keyedYield_spec {e : Expr} {st : List FnReq} {k : Nat}
    {r : (Option ITm × List FnReq) × Nat} (h : Ok (keyedYield L F e) st k r) :
    ∃ ot st' k', r = ((ot, st'), k') ∧ st ⊆ st' ∧ (ot = none → st' = st ∧ k' = k) ∧
      ∀ t, ot = some t → k ≤ k' ∧ ∀ S, st' ⊆ S → KY L S F k e t := by
  unfold keyedYield at h
  split at h
  · rw [X.pure_ok] at h
    exact ⟨_, _, _, h, List.Subset.refl _, fun _ => ⟨rfl, rfl⟩, fun _ ht => by cases ht⟩
  · split at h
    · next b ups he =>
      split at h
      · next i ke v hlast =>
        split at h
        · rw [X.pure_ok] at h
          exact ⟨_, _, _, h, List.Subset.refl _, fun _ => ⟨rfl, rfl⟩, fun _ ht => by cases ht⟩
        · next hi =>
          have hi' : i = L.cf0 := by simpa using hi
          subst hi'
          obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.mp hlast
          rw [List.dropLast_concat] at h
          split at h
          · next kl hl hke hv =>
            split at h
            · next h1 hb c av av' hsh hsk =>
              split at h
              · xs at h
              · next hav =>
                have hav' : av = av' := by simpa using hav
                subst hav'
                rw [X.bind_ok] at h
                obtain ⟨h0, st1, k1, h1', h⟩ := h
                obtain ⟨_, st2, hr1, hs1, hq1⟩ := yieldHandle_spec h1'
                cases hr1
                split at h
                · xs at h
                · next hh0 =>
                  have hh0' : h0 = hb := by simpa using hh0
                  subst hh0'
                  xs at h
                  obtain ⟨x, _, _, hf, hr⟩ := h
                  cases hf
                  cases hr
                  refine ⟨_, _, _, rfl, hs1, fun hn => absurd hn (by simp), fun t ht => ?_⟩
                  cases ht
                  exact ⟨Nat.le_succ _, fun S hS =>
                    .upd he hke hv hsh hsk (hq1 S hS) (Nat.le_refl _)⟩
            · xs at h
          · xs at h
      · rw [X.pure_ok] at h
        exact ⟨_, _, _, h, List.Subset.refl _, fun _ => ⟨rfl, rfl⟩, fun _ ht => by cases ht⟩
    · next t fs he =>
      split at h
      · next c hc =>
        split at h
        · next ml d body hcm =>
          split at h
          · next hl hb =>
            split at h
            · xs at h
            · next hml =>
              have hml' : ml ≠ hl := by simpa using hml
              rw [X.bind_ok] at h
              obtain ⟨_, st1, k1, h1, h⟩ := h
              obtain ⟨_, hr1, hs1, hq1⟩ := needCleanD_spec h1
              cases hr1
              rw [X.bind_ok] at h
              obtain ⟨hv, st2, k2, h2, h⟩ := h
              obtain ⟨_, _, hr2, hs2, hq2⟩ := yieldHandle_spec h2
              cases hr2
              xs at h
              obtain ⟨m, _, _, hf1, _, _, _, hf2, _, _, _, hf3, _, _, _, hf4, hr⟩ := h
              cases hf1
              cases hf2
              cases hf3
              cases hf4
              cases hr
              refine ⟨_, _, _, rfl, hs1.trans hs2, fun hn => absurd hn (by simp), fun t ht => ?_⟩
              cases ht
              exact ⟨by omega, fun S hS =>
                .fill he hc hcm hb hml' (hq1 S (hs2.trans hS)) (hq2 S hS) (Nat.le_refl _)⟩
          · xs at h
        · rw [X.pure_ok] at h
          exact ⟨_, _, _, h, List.Subset.refl _, fun _ => ⟨rfl, rfl⟩, fun _ ht => by cases ht⟩
      · rw [X.pure_ok] at h
        exact ⟨_, _, _, h, List.Subset.refl _, fun _ => ⟨rfl, rfl⟩, fun _ ht => by cases ht⟩
    · rw [X.pure_ok] at h
      exact ⟨_, _, _, h, List.Subset.refl _, fun _ => ⟨rfl, rfl⟩, fun _ ht => by cases ht⟩

/-! ## Several carrier fields -/

/-- A local holding the current instance of the carrier field `c` (`curInst`). -/
def CurI (F : Fr) (c : Nat) (v : Expr) : Prop :=
  ∃ l h h₀, exprKind v = .local_ l ∧ F.sh.get l = .inst h h₀ c none ∧ F.current h c = true

/-- One update of a yield `{..s, …}`, `s : st h₀`, after the updates that put back `done`
(`mUpd`). -/
inductive MUp (L : Layout) (S : List FnReq) (F : Fr) (h₀ : Var) :
    List Nat → List PathStep × Expr → List Nat → Prop
  | whole {done : List Nat} {i c : Nat} {v : Expr} : L.carOf i = some c → c ∉ done →
      L.keyed c = false → CurI F c v → MUp L S F h₀ done ([.field i], v) (c :: done)
  | key {done : List Nat} {i c : Nat} {ke v : Expr} {kl hl : LocalId} {h av : Var} :
      L.carOf i = some c → c ∉ done → L.keyed c = true → exprKind ke = .local_ kl →
      exprKind v = .local_ hl → F.sh.get hl = .inst h h₀ c (some av) → F.sh.get kl = .key av →
      F.current h c = true → MUp L S F h₀ done ([.field i, .index ke], v) (c :: done)
  | off {done : List Nat} {i : Nat} {rest : List PathStep} {v : Expr} : L.carOf i = none →
      (∀ ix, PathStep.index ix ∈ rest → Clean L.cf S F.sh.view ix) → Clean L.cf S F.sh.view v →
      MUp L S F h₀ done (.field i :: rest, v) done

/-- The updates of a yield `{..s, …}` (`mUpds`). -/
inductive MUps (L : Layout) (S : List FnReq) (F : Fr) (h₀ : Var) :
    List Nat → List (List PathStep × Expr) → List Nat → Prop
  | nil {d : List Nat} : MUps L S F h₀ d [] d
  | cons {d d' d'' : List Nat} {u : List PathStep × Expr} {us : List (List PathStep × Expr)} :
      MUp L S F h₀ d u d' → MUps L S F h₀ d' us d'' → MUps L S F h₀ d (u :: us) d''

/-- A field of a state literal (`mField`). -/
inductive MField (L : Layout) (S : List FnReq) (F : Fr) : Expr → Nat → Option (Nat × Expr) → Prop
  | off {f : Expr} {i : Nat} : L.carOf i = none → Clean L.cf S F.sh.view f → MField L S F f i none
  | whole {f : Expr} {i c : Nat} : L.carOf i = some c → L.keyed c = false → CurI F c f →
      MField L S F f i none
  | fill {f : Expr} {i c : Nat} {ml : LocalId} {d : Domain} {body : Expr} {hl : LocalId} :
      L.carOf i = some c → L.keyed c = true → exprKind f = .mapOf ml d body →
      exprKind body = .local_ hl → ml ≠ hl → CleanD L.cf S F.sh.view d → CurI F c body →
      MField L S F f i (some (c, f))

/-- The fields of a state literal (`mFields`). -/
inductive MFields (L : Layout) (S : List FnReq) (F : Fr) :
    List (Expr × Nat) → List (Nat × Expr) → Prop
  | nil : MFields L S F [] []
  | cons {f : Expr} {i : Nat} {r : Option (Nat × Expr)} {fs : List (Expr × Nat)}
      {rs : List (Nat × Expr)} : MField L S F f i r → MFields L S F fs rs →
      MFields L S F ((f, i) :: fs) (r.toList ++ rs)

/-- The fills of a state literal (`mFills`), from the counter `k` and the handle `h`. -/
inductive MFills (L : Layout) (F : Fr) (e : Expr) (x : Var) :
    Nat → Var → List (Nat × Expr) → ITm → Prop
  | nil {k : Nat} {h : Var} : MFills L F e x k h [] (.act x (.val e) [F.fr] (.ret x h))
  | cons {k : Nat} {h : Var} {c : Nat} {cx : Expr} {more : List (Nat × Expr)} {t : ITm} :
      MFills L F e x (k + 3) (k + 1) more t →
      MFills L F e x k h ((c, cx) :: more)
        (.act k (.val cx) [F.fr] (.fill (k + 1) (k + 2) (L.pre c) h [k] t))

/-- The receiver of an operation on a model with several carrier fields (`multiRecv`). -/
inductive MRecv (L : Layout) (F : Fr) : Expr → Nat → Var → MHow → Prop
  | st {e : Expr} {s : LocalId} {ty : TyId} {i c : Nat} {h : Var} :
      exprKind e = .field (.mk (.local_ s) ty) i → L.carOf i = some c → L.keyed c = false →
      F.sh.get s = .st h → F.current h c = true → MRecv L F e c h (.inl none)
  | stK {e : Expr} {s : LocalId} {ty ty' : TyId} {i c : Nat} {ke : Expr} {kl : LocalId} {h : Var} :
      exprKind e = .index (.mk (.field (.mk (.local_ s) ty) i) ty') ke → L.carOf i = some c →
      L.keyed c = true → F.sh.get s = .st h → exprKind ke = .local_ kl →
      (F.sh.get kl).view = .data → F.current h c = true → MRecv L F e c h (.inl (some (kl, ke)))
  | inst {e : Expr} {l : LocalId} {h h₀ : Var} {c : Nat} {av : Option Var} :
      exprKind e = .local_ l → F.sh.get l = .inst h h₀ c av → c < L.cf.length →
      F.current h c = true → MRecv L F e c h (.inr (h₀, av))

/-! ## The relation -/

/-- The receiver of a read, the handle it runs on and the path of its part (`readRecv`). -/
inductive RdAt (L : Layout) (F : Fr) : Expr → Var → List PathV → Prop
  | one {e : Expr} {hv : Var} : L.multi = false → Recv L.cf0 F.sh e hv → RdAt L F e hv []
  | many {e : Expr} {c : Nat} {h : Var} : L.multi = true → MRecv L F e c h (.inl none) →
      RdAt L F e F.live (L.pre c)

/-- `Tr L S F k s t`: in the frame `F`, the step `s` translates to the term `t`, whose new
variables are `k` or later, with every expression that must be clean `Clean` in `S`. -/
inductive Tr (L : Layout) (S : List FnReq) : Fr → Nat → Step → ITm → Prop
  | yield {F : Fr} {k : Nat} {e : Expr} {h x : Var} : L.multi = false →
      YForm L.cf0 L.cf S F.sh e h → k ≤ x →
      Tr L S F k (.yield e) (.act x (.val e) [F.fr] (.ret x h))
  /-- A yield on a per-key carrier (`keyedYield`). -/
  | keyed {F : Fr} {k : Nat} {e : Expr} {t : ITm} : L.multi = false → KY L S F k e t →
      Tr L S F k (.yield e) t
  | stop {F : Fr} {k : Nat} {x : Var} : Tr L S F k .stop (.act x (.choice 0) [] (.ret x F.live))
  | anyNil {F : Fr} {k : Nat} {x : Var} :
      Tr L S F k (.any []) (.act x (.choice 0) [] (.ret x F.live))
  | let_ {F : Fr} {k : Nat} {l : LocalId} {v : Expr} {ks : Step} {shp : Shape} {t : ITm} :
      LetOK L.cf S F.sh v shp → Tr L S { F with sh := F.sh.set l shp } k ks t →
      Tr L S F k (.let_ l v ks) (.act F.fr (.letE l v) [F.fr] t)
  | oneOf {F : Fr} {k : Nat} {l : LocalId} {d : Domain} {ks : Step} {t : ITm} :
      CleanD L.cf S F.sh.view d → Tr L S { F with sh := F.sh.set l .data } k ks t →
      Tr L S F k (.oneOf l d ks) (.act F.fr (.oneOf l d) [F.fr] t)
  | any {F : Fr} {k : Nat} {c : Var} {bs : List Step} {ts : List ITm} : bs ≠ [] → k ≤ c →
      ts.length = bs.length →
      (∀ (i : Nat) (b : Step) (t : ITm), bs[i]? = some b → ts[i]? = some t → Tr L S F (c + 1) b t) →
      Tr L S F k (.any bs) (.act c (.choice bs.length) [] (chain c 0 ts))
  | ite {F : Fr} {k : Nat} {c : Expr} {b : Var} {st se : Step} {t e : ITm} :
      Clean L.cf S F.sh.view c → k ≤ b → Tr L S F (b + 1) st t → Tr L S F (b + 1) se e →
      Tr L S F k (.ite c st se) (.act b (.cond c) [F.fr] (.ite .isTrue b t e))
  | match_ {F : Fr} {k : Nat} {sc : Expr} {arms : List (Pattern × Step)} {m : Var}
      {ts : List ITm} : Clean L.cf S F.sh.view sc → k ≤ m → ts.length = arms.length →
      (∀ (p : Pattern) (b : Step), (p, b) ∈ arms → ∀ l ∈ patBinds p, F.sh.get l = .data) →
      (∀ (i : Nat) (p : Pattern) (b : Step) (t : ITm), arms[i]? = some (p, b) → ts[i]? = some t →
        Tr L S F (m + 1) b t) →
      Tr L S F k (.match_ sc arms)
        (.act m (.arms sc (arms.map (·.1))) [F.fr]
          (chain m 0 (ts.map fun t => .act F.fr .second [m] t)))
  | op {F : Fr} {k : Nat} {l : LocalId} {a : ActionId} {recv : Expr} {rest : List Expr}
      {ks : Step} {mk : OpMark} {h av h' x : Var} {kk : Nat} {t : ITm} : L.multi = false → L.mark a = some mk →
      L.impl (mk.iface, mk.op) = some a →
      Recv L.cf0 F.sh recv h → (∀ e ∈ rest, Clean L.cf S F.sh.view e) → k ≤ av → k ≤ h' → k ≤ x →
      h' ≠ x → h' < kk → x < kk →
      Tr L S { F with sh := F.sh.set l (if mk.res then .pair h' else .hnd h'), live := h' } kk ks
        t →
      Tr L S F k (.bind l a (recv :: rest) ks)
        (.act av (.args rest) [F.fr]
          (.op h' x (mk.iface, mk.op) {} h [av]
            (.act F.fr (.put l (if mk.res then .pair else .hnd)) [F.fr, x] t)))
  /-- An operation at a key of a per-key carrier. -/
  | opK {F : Fr} {k : Nat} {l : LocalId} {a : ActionId} {recv : Expr} {rest : List Expr}
      {ks : Step} {mk : OpMark} {h av h' x : Var} {kl : LocalId} {ke : Expr} {kk : Nat} {t : ITm} :
      L.multi = false → L.mark a = some mk → L.impl (mk.iface, mk.op) = some a →
      RecvK L.cf0 F.sh recv h kl ke → (∀ e ∈ rest, Clean L.cf S F.sh.view e) →
      k ≤ av → av < h' → h' < x → x < kk →
      Tr L S { F with sh := keyShapes F.sh kl av l (instShape mk.res h' h av), live := h' } kk ks t →
      Tr L S F k (.bind l a (recv :: rest) ks)
        (.act av (.args (ke :: rest)) [F.fr]
          (.op h' x (mk.iface, mk.op) { keyed := true } h [av]
            (.act F.fr (.put l (if mk.res then .pair else .hnd)) [F.fr, x] t)))
  /-- An operation on the instance an operation at a key returned: one more operation at that
  key, whose result is related to the same handle and key. -/
  | opI {F : Fr} {k : Nat} {l : LocalId} {a : ActionId} {recv : Expr} {rest : List Expr}
      {ks : Step} {mk : OpMark} {h h₀ av₀ av h' x : Var} {kk : Nat} {t : ITm} :
      L.multi = false → L.mark a = some mk → L.impl (mk.iface, mk.op) = some a →
      RecvI F.sh recv h h₀ av₀ → (∀ e ∈ rest, Clean L.cf S F.sh.view e) →
      k ≤ av → av < h' → h' < x → x < kk →
      Tr L S { F with sh := F.sh.set l (instShape mk.res h' h₀ av₀), live := h' } kk ks t →
      Tr L S F k (.bind l a (recv :: rest) ks)
        (.act av (.argsK rest) [F.fr, av₀]
          (.op h' x (mk.iface, mk.op) { keyed := true } h [av]
            (.act F.fr (.put l (if mk.res then .pair else .hnd)) [F.fr, x] t)))
  | call {F : Fr} {k : Nat} {l : LocalId} {a : ActionId} {args : List Expr} {s : LocalId}
      {ks : Step} {callee : Action} {h av fr' h' x : Var} {kb kk : Nat} {body t : ITm} :
      (∃ ty rest, args = .mk (.local_ s) ty :: rest) → F.sh.get s = .st h → h = F.live →
      (∀ e ∈ args.drop 1, Clean L.cf S F.sh.view e) → L.prog.actions[a]? = some callee →
      F.ctor = none →
      k ≤ av → av < fr' → fr' < kb →
      Tr L S { fr := fr', sh := [(0, .st h)], live := h } kb callee.body body →
      k ≤ h' → k ≤ x → h' ≠ x → h' < kk → x < kk →
      Tr L S { F with sh := F.sh.set l (.st h'), live := h', steps := [] } kk ks t →
      Tr L S F k (.bind l a args ks)
        (.act av (.args args) [F.fr]
          (.bnd h' x (.act fr' (.frame a) [av] body) (.act F.fr (.put l .data) [F.fr, x] t)))
  | ctor {F : Fr} {k : Nat} {l : LocalId} {a : ActionId} {ks : Step} {h : Var} {t : ITm} :
      L.multi = false → F.ctor = some h → a = L.ctor0 →
      Tr L S { F with sh := F.sh.set l (.hnd h), ctor := none } k ks t →
      Tr L S F k (.bind l a [] ks) (.act F.fr (.put l .hnd) [F.fr, F.fr] t)
  /-- A yield of a state on a model with several carrier fields (`multiYield`). -/
  | myLoc {F : Fr} {k : Nat} {e : Expr} {s : LocalId} {h x : Var} : L.multi = true →
      exprKind e = .local_ s → F.sh.get s = .st h → h = F.live → k ≤ x →
      Tr L S F k (.yield e) (.act x (.val e) [F.fr] (.ret x h))
  | myUpd {F : Fr} {k : Nat} {e : Expr} {s : LocalId} {ty : TyId}
      {ups : List (List PathStep × Expr)} {h₀ x : Var} {cs done : List Nat} : L.multi = true →
      exprKind e = .update (.mk (.local_ s) ty) ups → F.sh.get s = .st h₀ →
      F.since h₀ = some cs → MUps L S F h₀ [] ups done → (∀ c ∈ cs, c ∈ done) → k ≤ x →
      Tr L S F k (.yield e)
        (.act x (.val (.mk (.update (.mk (.local_ s) ty) (offUps L ups)) (exprTy e))) [F.fr]
          (.ret x F.live))
  | myStruct {F : Fr} {k : Nat} {e : Expr} {T : TypeId} {fs : List Expr}
      {fills : List (Nat × Expr)} {x : Var} {t : ITm} : L.multi = true →
      exprKind e = .struct T fs → T = L.prog.state → F.ctor = none →
      MFields L S F fs.zipIdx fills → (∀ i ∈ L.cf, i < fs.length) → k ≤ x →
      MFills L F e x (x + 1) F.live fills t → Tr L S F k (.yield e) t
  /-- An operation on a model with several carrier fields. -/
  | mop {F : Fr} {k : Nat} {l : LocalId} {a : ActionId} {recv : Expr} {rest : List Expr}
      {ks : Step} {mk : OpMark} {c : Nat} {h : Var} {how : MHow} {av h' x : Var} {kk : Nat}
      {t : ITm} : L.multi = true → L.mark a = some mk → mk.ctor = false →
      L.impl (mk.iface, mk.op) = some a → MRecv L F recv c h how →
      (∀ e ∈ rest, Clean L.cf S F.sh.view e) → k ≤ av → av < h' → h' < x → x < kk →
      Tr L S { F with sh := mShapes F l mk.res h' c h av how, live := h',
                      steps := F.steps ++ [(F.live, h', c)] } kk ks t →
      Tr L S F k (.bind l a (recv :: rest) ks)
        (.act av (mDesc rest how) (F.fr :: mExtra how)
          (.op h' x (mk.iface, mk.op) { pre := L.pre c, keyed := mKeyed how } F.live [av]
            (.act F.fr (.put l (if mk.res then .pair else .hnd)) [F.fr, x] t)))
  /-- The row of constructors that starts `init` on a model with several carrier fields. -/
  | mctor {F : Fr} {k : Nat} {l : LocalId} {a : ActionId} {args : List Expr} {ks : Step}
      {mk : OpMark} {h : Var} {cs : List (LocalId × Nat)} {rest : Step} {t : ITm} :
      L.multi = true → L.mark a = some mk → mk.ctor = true → F.ctor = some h →
      ctorBlock L L.cf.length [] (.bind l a args ks) = (cs, rest) → cs.length = L.cf.length →
      (cs.map (·.2)).Nodup →
      Tr L S { F with sh := ctorShapes h F.sh cs, ctor := none } k rest t →
      Tr L S F k (.bind l a args ks) (ctorTerm F.fr cs t)
  /-- `if r(recv, rest..) { .. } else { .. }` with `r` a read: the read's arguments, the read,
  then the branch on its value. -/
  | rdIte {F : Fr} {k : Nat} {cnd : Expr} {nm : OpName} {recv : Expr} {rest : List Expr}
      {hv : Var} {pre : List PathV} {av x b : Var} {st se : Step} {t e : ITm} :
      L.readCall cnd = some (nm, recv, rest) → RdAt L F recv hv pre →
      (∀ e ∈ rest, Clean L.cf S F.sh.view e) → k ≤ av → av < x → x < b →
      Tr L S F (b + 1) st t → Tr L S F (b + 1) se e →
      Tr L S F k (.ite cnd st se)
        (.act av (.rargs rest) [F.fr]
          (.rd x nm pre hv [av] (.act b .asBool [x] (.ite .isTrue b t e))))
  /-- `let l = r(recv, rest..)` with `r` a read: `l` is data. -/
  | rdLet {F : Fr} {k : Nat} {l : LocalId} {v : Expr} {nm : OpName} {recv : Expr}
      {rest : List Expr} {hv : Var} {pre : List PathV} {av x : Var} {ks : Step} {t : ITm} :
      L.readCall v = some (nm, recv, rest) → RdAt L F recv hv pre →
      (∀ e ∈ rest, Clean L.cf S F.sh.view e) → k ≤ av → av < x →
      Tr L S { F with sh := F.sh.set l .data } (x + 1) ks t →
      Tr L S F k (.let_ l v ks)
        (.act av (.rargs rest) [F.fr]
          (.rd x nm pre hv [av] (.act F.fr (.put l .data) [F.fr, x] t)))

/-- A translation with variables past `k` is one with variables past any earlier bound. -/
theorem Tr.mono {S : List FnReq} {F : Fr} {k : Nat} {s : Step} {t : ITm} (h : Tr L S F k s t) :
    ∀ {k0 : Nat}, k0 ≤ k → Tr L S F k0 s t := by
  induction h with
  | yield hm hy hx => intro k0 hk; exact .yield hm hy (Nat.le_trans hk hx)
  | keyed hm hy => intro k0 hk; exact .keyed hm (hy.mono hk)
  | stop => intro k0 _; exact .stop
  | anyNil => intro k0 _; exact .anyNil
  | let_ hl _ ih => intro k0 hk; exact .let_ hl (ih hk)
  | oneOf hd _ ih => intro k0 hk; exact .oneOf hd (ih hk)
  | any hne hc hlen hts _ => intro k0 hk; exact .any hne (Nat.le_trans hk hc) hlen hts
  | ite hc hb h1 h2 _ _ => intro k0 hk; exact .ite hc (Nat.le_trans hk hb) h1 h2
  | match_ hc hm hlen hb hts _ => intro k0 hk; exact .match_ hc (Nat.le_trans hk hm) hlen hb hts
  | op hs hm hi hr hc h1 h2 h3 h4 h5 h6 hk' _ =>
    intro k0 hk
    exact .op hs hm hi hr hc (Nat.le_trans hk h1) (Nat.le_trans hk h2) (Nat.le_trans hk h3) h4 h5
      h6 hk'
  | opK hs hm hi hr hc h1 h2 h3 h4 hk' _ =>
    intro k0 hk
    exact .opK hs hm hi hr hc (Nat.le_trans hk h1) h2 h3 h4 hk'
  | opI hs hm hi hr hc h1 h2 h3 h4 hk' _ =>
    intro k0 hk
    exact .opI hs hm hi hr hc (Nat.le_trans hk h1) h2 h3 h4 hk'
  | call ha hs hl hc hcal hct h1 h2 h3 hb h4 h5 h6 h7 h8 hk' _ _ =>
    intro k0 hk
    exact .call ha hs hl hc hcal hct (Nat.le_trans hk h1) h2 h3 hb (Nat.le_trans hk h4)
      (Nat.le_trans hk h5) h6 h7 h8 hk'
  | ctor hs hc ha _ ih => intro k0 hk; exact .ctor hs hc ha (ih hk)
  | myLoc hm he hs hl hx => intro k0 hk; exact .myLoc hm he hs hl (Nat.le_trans hk hx)
  | myUpd hm he hs hc hu hd hx => intro k0 hk; exact .myUpd hm he hs hc hu hd (Nat.le_trans hk hx)
  | myStruct hm he hT hct hf hl hx hfl =>
    intro k0 hk; exact .myStruct hm he hT hct hf hl (Nat.le_trans hk hx) hfl
  | mop hm hmk hn hi hr hc h1 h2 h3 h4 hk' _ =>
    intro k0 hk; exact .mop hm hmk hn hi hr hc (Nat.le_trans hk h1) h2 h3 h4 hk'
  | mctor hm hmk hn hct hb hl hnd _ ih => intro k0 hk; exact .mctor hm hmk hn hct hb hl hnd (ih hk)
  | rdIte hc hr hcl hav hx hb h1 h2 _ _ =>
    intro k0 hk; exact .rdIte hc hr hcl (Nat.le_trans hk hav) hx hb h1 h2
  | rdLet hc hr hcl hav hx h1 _ =>
    intro k0 hk; exact .rdLet hc hr hcl (Nat.le_trans hk hav) hx h1

/-! ## Several carrier fields: the translator's helpers -/

/-- The branches of a decided `if`. -/
theorem X.ite_t {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : c) : ite c a b = a := by
  simp [h]
theorem X.ite_f {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) : ite c a b = b := by
  simp [h]

theorem curInst_spec {c : Nat} {v : Expr} {st : List FnReq} {k : Nat}
    {r : (Unit × List FnReq) × Nat} (h : Ok (curInst F c v) st k r) :
    r = (((), st), k) ∧ CurI F c v := by
  unfold curInst at h
  split at h
  · next l hk =>
    split at h
    · next hh h₀ c' hs =>
      by_cases h1 : c' = c
      · subst h1
        by_cases h2 : F.current hh c' = true
        · simp [h2] at h
          exact ⟨h, l, hh, h₀, hk, hs, h2⟩
        · simp [h2] at h <;> xs at h
      · simp [h1] at h <;> xs at h
    · xs at h
  · xs at h

theorem needPath_spec : ∀ {rest : List PathStep} {st : List FnReq} {k : Nat}
    {r : (Unit × List FnReq) × Nat}, Ok (mUpd.needPath L F rest) st k r →
    ∃ st', r = (((), st'), k) ∧ st ⊆ st' ∧
      ∀ S, st' ⊆ S → ∀ ix, PathStep.index ix ∈ rest → Clean L.cf S F.sh.view ix
  | [], st, k, r, h => by
    simp only [mUpd.needPath] at h; rw [X.pure_ok] at h
    exact ⟨st, h, List.Subset.refl _, fun _ _ _ hix => nomatch hix⟩
  | p :: rest, st, k, r, h => by
    cases p with
    | index ix =>
      simp only [mUpd.needPath] at h
      rw [X.bind_ok] at h
      obtain ⟨_, st1, k1, h1, h2⟩ := h
      obtain ⟨st1', hr1, hs1, hq1⟩ := needClean_spec h1
      cases hr1
      obtain ⟨st', hr, hs, hq⟩ := needPath_spec h2
      refine ⟨st', hr, hs1.trans hs, fun S hS ix' hix' => ?_⟩
      rcases List.mem_cons.1 hix' with he | hm
      · cases he; exact hq1 S (hs.trans hS)
      · exact hq S hS ix' hm
    | field i =>
      simp only [mUpd.needPath] at h
      obtain ⟨st', hr, hs, hq⟩ := needPath_spec h
      exact ⟨st', hr, hs, fun S hS ix hix => hq S hS ix (by simpa using hix)⟩
    | component i =>
      simp only [mUpd.needPath] at h
      obtain ⟨st', hr, hs, hq⟩ := needPath_spec h
      exact ⟨st', hr, hs, fun S hS ix hix => hq S hS ix (by simpa using hix)⟩

theorem mUpd_spec {h₀ : Var} {done : List Nat} {u : List PathStep × Expr} {st : List FnReq}
    {k : Nat} {r : (List Nat × List FnReq) × Nat} (h : Ok (mUpd L F h₀ done u) st k r) :
    ∃ done' st', r = ((done', st'), k) ∧ st ⊆ st' ∧ ∀ S, st' ⊆ S → MUp L S F h₀ done u done' := by
  obtain ⟨path, v⟩ := u
  unfold mUpd at h
  dsimp only at h
  split at h
  · next i =>
    cases hc : L.carOf i with
    | none =>
      simp only [hc] at h
      rw [X.bind_ok] at h
      obtain ⟨_, st1, k1, h1, h2⟩ := h
      obtain ⟨st', hr, hs, hq⟩ := needClean_spec h1
      cases hr; rw [X.pure_ok] at h2
      exact ⟨_, _, h2, hs, fun S hS => .off hc (fun ix hix => nomatch hix) (hq S hS)⟩
    | some c =>
      simp only [hc] at h
      by_cases hd : done.contains c = true
      · rw [X.ite_t hd] at h; xs at h
      by_cases hk : L.keyed c = true
      · rw [X.ite_f hd, X.ite_t hk] at h; xs at h
      rw [X.ite_f hd, X.ite_f hk] at h
      xs at h
      obtain ⟨_, _, _, h1, h2⟩ := h
      obtain ⟨hr1, hcur⟩ := curInst_spec h1
      cases hr1
      exact ⟨_, _, h2, List.Subset.refl _, fun S _ =>
        .whole hc (by simpa using hd) (by simpa using hk) hcur⟩
  · next i ke =>
    cases hc : L.carOf i with
    | none =>
      simp only [hc] at h
      rw [X.bind_ok] at h
      obtain ⟨_, st1, k1, h1, h2⟩ := h
      obtain ⟨st1', hr1, hs1, hq1⟩ := needClean_spec h1
      cases hr1
      rw [X.bind_ok] at h2
      obtain ⟨_, st2, k2, h3, h4⟩ := h2
      obtain ⟨st2', hr2, hs2, hq2⟩ := needClean_spec h3
      cases hr2; rw [X.pure_ok] at h4
      refine ⟨_, _, h4, hs1.trans hs2, fun S hS => .off hc (fun ix hix => ?_) (hq2 S hS)⟩
      simp only [List.mem_singleton, PathStep.index.injEq] at hix
      subst hix; exact hq1 S (hs2.trans hS)
    | some c =>
      simp only [hc] at h
      by_cases hd : done.contains c = true
      · rw [X.ite_t hd] at h; xs at h
      by_cases hk : L.keyed c = true
      rotate_left
      · rw [X.ite_f hd, X.ite_t (by simpa using hk)] at h; xs at h
      rw [X.ite_f hd, X.ite_f (by simp [hk])] at h
      split at h
      · next kl hl hke hv =>
        split at h
        · next hh hb c' av av' hsl hsk =>
          by_cases h1 : c' = c
          rotate_left
          · simp [h1] at h <;> xs at h
          subst h1
          by_cases h2 : av = av'
          rotate_left
          · simp [h2] at h <;> xs at h
          subst h2
          by_cases h3 : hb = h₀
          rotate_left
          · simp [h3] at h <;> xs at h
          subst h3
          simp only [bne_self_eq_false, Bool.false_eq_true, ite_false] at h
          by_cases h4 : F.current hh c' = true
          rotate_left
          · rw [X.ite_t (c := (!F.current hh c') = true) (by simpa using h4)] at h; xs at h
          rw [X.ite_f (c := (!F.current hh c') = true) (by simp [h4])] at h; xs at h
          exact ⟨_, _, h, List.Subset.refl _, fun S _ =>
            .key hc (by simpa using hd) hk hke hv hsl hsk h4⟩
        · xs at h
      · xs at h
  · next i rest hne1 hne2 =>
    cases hc : L.carOf i with
    | some c => rw [hc, X.ite_t (by rfl : (some c).isSome = true)] at h; xs at h
    | none =>
      rw [hc, X.ite_f (by simp : ¬ (none : Option Nat).isSome = true)] at h
      rw [X.bind_ok] at h
      obtain ⟨_, st1, k1, h1, h2⟩ := h
      obtain ⟨st1', hr1, hs1, hq1⟩ := needPath_spec h1
      cases hr1
      rw [X.bind_ok] at h2
      obtain ⟨_, st2, k2, h3, h4⟩ := h2
      obtain ⟨st2', hr2, hs2, hq2⟩ := needClean_spec h3
      cases hr2; rw [X.pure_ok] at h4
      exact ⟨_, _, h4, hs1.trans hs2, fun S hS => .off hc (hq1 S (hs2.trans hS)) (hq2 S hS)⟩
  · xs at h

theorem mUpds_spec {h₀ : Var} : ∀ {done : List Nat} {ups : List (List PathStep × Expr)}
    {st : List FnReq} {k : Nat} {r : (List Nat × List FnReq) × Nat},
    Ok (mUpds L F h₀ done ups) st k r →
    ∃ done' st', r = ((done', st'), k) ∧ st ⊆ st' ∧ ∀ S, st' ⊆ S → MUps L S F h₀ done ups done'
  | done, [], st, k, r, h => by
    simp only [mUpds] at h; rw [X.pure_ok] at h
    exact ⟨done, st, h, List.Subset.refl _, fun _ _ => .nil⟩
  | done, u :: us, st, k, r, h => by
    simp only [mUpds] at h
    rw [X.bind_ok] at h
    obtain ⟨d1, st1, k1, h1, h2⟩ := h
    obtain ⟨d1', st1', hr1, hs1, hq1⟩ := mUpd_spec h1
    cases hr1
    obtain ⟨d', st', hr, hs, hq⟩ := mUpds_spec h2
    exact ⟨d', st', hr, hs1.trans hs, fun S hS => .cons (hq1 S (hs.trans hS)) (hq S hS)⟩

theorem mField_spec {f : Expr} {i : Nat} {st : List FnReq} {k : Nat}
    {r : (Option (Nat × Expr) × List FnReq) × Nat} (h : Ok (mField L F f i) st k r) :
    ∃ o st', r = ((o, st'), k) ∧ st ⊆ st' ∧ ∀ S, st' ⊆ S → MField L S F f i o := by
  unfold mField at h
  cases hc : L.carOf i with
  | none =>
    simp only [hc] at h
    rw [X.bind_ok] at h
    obtain ⟨_, st1, k1, h1, h2⟩ := h
    obtain ⟨st', hr, hs, hq⟩ := needClean_spec h1
    cases hr; rw [X.pure_ok] at h2
    exact ⟨_, _, h2, hs, fun S hS => .off hc (hq S hS)⟩
  | some c =>
    simp only [hc] at h
    cases hk : L.keyed c with
    | false =>
      simp only [hk, Bool.false_eq_true, ite_false] at h
      rw [X.bind_ok] at h
      obtain ⟨_, st1, k1, h1, h2⟩ := h
      obtain ⟨hr, hcur⟩ := curInst_spec h1
      cases hr; rw [X.pure_ok] at h2
      exact ⟨_, _, h2, List.Subset.refl _, fun S _ => .whole hc hk hcur⟩
    | true =>
      simp only [hk, ite_true] at h
      split at h
      · next ml d body hf =>
        split at h
        · next hl hb =>
          by_cases hml : ml = hl
          · subst hml; simp at h <;> xs at h
          rw [X.ite_f (c := (ml == hl) = true) (by simpa using hml)] at h
          rw [X.bind_ok] at h
          obtain ⟨_, st1, k1, h1, h2⟩ := h
          obtain ⟨st1', hr1, hs1, hq1⟩ := needCleanD_spec h1
          cases hr1
          rw [X.bind_ok] at h2
          obtain ⟨_, st2, k2, h3, h4⟩ := h2
          obtain ⟨hr2, hcur⟩ := curInst_spec h3
          cases hr2; rw [X.pure_ok] at h4
          exact ⟨_, _, h4, hs1, fun S hS => .fill hc hk hf hb hml (hq1 S hS) hcur⟩
        · xs at h
      · xs at h

theorem mFields_spec : ∀ {fs : List (Expr × Nat)} {st : List FnReq} {k : Nat}
    {r : (List (Nat × Expr) × List FnReq) × Nat}, Ok (mFields L F fs) st k r →
    ∃ rs st', r = ((rs, st'), k) ∧ st ⊆ st' ∧ ∀ S, st' ⊆ S → MFields L S F fs rs
  | [], st, k, r, h => by
    simp only [mFields] at h; rw [X.pure_ok] at h
    exact ⟨[], st, h, List.Subset.refl _, fun _ _ => .nil⟩
  | (f, i) :: fs, st, k, r, h => by
    simp only [mFields] at h
    rw [X.bind_ok] at h
    obtain ⟨o, st1, k1, h1, h2⟩ := h
    obtain ⟨o', st1', hr1, hs1, hq1⟩ := mField_spec h1
    cases hr1
    rw [X.bind_ok] at h2
    obtain ⟨rs, st2, k2, h3, h4⟩ := h2
    obtain ⟨rs', st2', hr2, hs2, hq2⟩ := mFields_spec h3
    cases hr2; rw [X.pure_ok] at h4
    exact ⟨_, _, h4, hs1.trans hs2, fun S hS => .cons (hq1 S (hs2.trans hS)) (hq2 S hS)⟩

theorem mFills_spec {e : Expr} {x : Var} : ∀ {h : Var} {fills : List (Nat × Expr)} {k : Nat}
    {r : ITm × Nat}, mFills L F e x h fills k = .ok r → k ≤ r.2 ∧ MFills L F e x k h fills r.1
  | h, [], k, r, hr => by
    simp only [mFills, pure, StateT.pure, Except.pure] at hr
    cases hr; exact ⟨Nat.le_refl _, .nil⟩
  | h, (c, cx) :: more, k, r, hr => by
    simp only [mFills, bind, StateT.bind, fresh, modifyGet, MonadStateOf.modifyGet,
      StateT.modifyGet, Except.bind, pure, Except.pure] at hr
    cases hk : mFills L F e x (k + 1) more (k + 3) with
    | error _ => rw [hk] at hr; cases hr
    | ok v =>
      rw [hk] at hr
      cases hr
      obtain ⟨h1, h2⟩ := mFills_spec hk
      exact ⟨by simp at h1 ⊢; omega, .cons h2⟩

theorem multiRecv_spec {e : Expr} {st : List FnReq} {k : Nat}
    {r : ((Nat × Var × MHow) × List FnReq) × Nat} (h : Ok (multiRecv L F e) st k r) :
    ∃ c hh how, r = (((c, hh, how), st), k) ∧ MRecv L F e c hh how := by
  unfold multiRecv at h
  split at h
  · next s ty i hk =>
    cases hc : L.carOf i with
    | none => simp only [hc] at h; xs at h
    | some c =>
      simp only [hc] at h
      cases hkd : L.keyed c with
      | true => simp only [hkd, ite_true] at h; xs at h
      | false =>
        simp only [hkd, Bool.false_eq_true, ite_false] at h
        split at h
        · next hh hs =>
          cases hcur : F.current hh c with
          | false => simp only [hcur, Bool.false_eq_true, ite_false] at h; xs at h
          | true =>
            simp only [hcur, ite_true] at h; xs at h
            obtain ⟨_, _, _, he, rfl⟩ := h
            cases he
            exact ⟨_, _, _, rfl, .st hk hc hkd hs hcur⟩
        · xs at h
  · next s ty i ty' ke hk =>
    cases hc : L.carOf i with
    | none => simp only [hc] at h; xs at h
    | some c =>
      simp only [hc] at h
      cases hkd : L.keyed c with
      | false => simp only [hkd, Bool.not_false, ite_true] at h; xs at h
      | true =>
        simp only [hkd, Bool.not_true, Bool.false_eq_true, ite_false] at h
        split at h
        · next hh kl hs hke =>
          by_cases hv : (F.sh.get kl).view = .data
          · rw [X.ite_f (c := ((F.sh.get kl).view != Shape.data) = true) (by simp [hv])] at h
            cases hcur : F.current hh c with
            | false => simp only [hcur, Bool.false_eq_true, ite_false] at h; xs at h
            | true =>
              simp only [hcur, ite_true] at h; xs at h
              obtain ⟨_, _, _, he, rfl⟩ := h
              cases he
              exact ⟨_, _, _, rfl, .stK hk hc hkd hs hke hv hcur⟩
          · rw [X.ite_t (c := ((F.sh.get kl).view != Shape.data) = true) (by simpa using hv)] at h
            xs at h
        · xs at h
  · next l hk =>
    split at h
    · next hh h₀ c av hs =>
      by_cases hlt : L.cf.length ≤ c
      · rw [X.ite_t (c := L.cf.length ≤ c) hlt] at h; xs at h
      rw [X.ite_f (c := L.cf.length ≤ c) hlt] at h
      cases hcur : F.current hh c with
      | false => simp only [hcur, Bool.false_eq_true, ite_false] at h; xs at h
      | true =>
        simp only [hcur, ite_true] at h; xs at h
        obtain ⟨_, _, _, he, rfl⟩ := h
        cases he
        exact ⟨_, _, _, rfl, .inst hk hs (Nat.lt_of_not_le hlt) hcur⟩
    · xs at h
  · xs at h

theorem readRecv_spec {e : Expr} {st : List FnReq} {k : Nat}
    {r : ((Var × List PathV) × List FnReq) × Nat} (h : Ok (readRecv L F e) st k r) :
    ∃ hv pre, r = (((hv, pre), st), k) ∧ RdAt L F e hv pre := by
  unfold readRecv at h
  cases hm : L.multi with
  | true =>
    simp only [hm, ite_true] at h
    rw [X.bind_ok] at h
    obtain ⟨⟨c, hh, how⟩, st1, k1, h1, h⟩ := h
    obtain ⟨c', hh', how', hr1, hrecv⟩ := multiRecv_spec h1
    cases hr1
    cases how with
    | inl key =>
      cases key with
      | none =>
        simp only [X.pure_ok] at h
        exact ⟨_, _, h, .many hm hrecv⟩
      | some _ => simp only [X.throw_ok] at h
    | inr _ => simp only [X.throw_ok] at h
  | false =>
    simp only [hm, Bool.false_eq_true, ite_false] at h
    rw [X.bind_ok] at h
    obtain ⟨⟨hv, key⟩, st1, k1, h1, h⟩ := h
    obtain ⟨hv', key', hr1, hn, _⟩ := receiver_spec h1
    cases hr1
    cases key with
    | none =>
      simp only [X.pure_ok] at h
      exact ⟨_, _, h, .one hm (hn rfl)⟩
    | some _ => simp only [X.throw_ok] at h

theorem readPre_spec {recv : Expr} {rest : List Expr} {st : List FnReq} {k : Nat}
    {r : ((Var × List PathV) × List FnReq) × Nat} (h : Ok (readPre L F recv rest) st k r) :
    ∃ hv pre st', r = (((hv, pre), st'), k) ∧ st ⊆ st' ∧ RdAt L F recv hv pre ∧
      ∀ S, st' ⊆ S → ∀ e ∈ rest, Clean L.cf S F.sh.view e := by
  unfold readPre at h
  rw [X.bind_ok] at h
  obtain ⟨⟨hv, pre⟩, st1, k1, h1, h⟩ := h
  obtain ⟨hv', pre', hr1, hrd⟩ := readRecv_spec h1
  cases hr1
  rw [X.bind_ok] at h
  obtain ⟨_, st2, k2, h2, h⟩ := h
  refine (X.forIn_spec
    (R := fun S (e : Expr) (_ _ : PUnit) => Clean L.cf S F.sh.view e)
    (fun S S' p _ _ hS hp => hp.mono hS) ?_ _ _ _ _ _ h2).elim ?_
  rotate_left
  · rintro _ ⟨st2', hr2, hs2, hq2⟩
    cases hr2
    rw [X.pure_ok] at h
    exact ⟨_, _, _, h, hs2, hrd, fun S hS =>
      Fold.unit (R := fun e => Clean L.cf S F.sh.view e) (hq2 S hS)⟩
  · intro e _ st k r h
    xs at h
    obtain ⟨_, st1, _, h1, rfl⟩ := h
    obtain ⟨st', hr, hs, hq⟩ := needClean_spec h1
    cases hr
    exact ⟨_, _, rfl, hs, fun S hS => hq S hS⟩

theorem X.lift_ok {α : Type} {m : TM α} {st : List FnReq} {k : Nat} {r : (α × List FnReq) × Nat} :
    Ok (_root_.liftM m : X α) st k r ↔ ∃ a k', m k = .ok (a, k') ∧ r = ((a, st), k') := by
  show (do let (a, k') ← m k; pure ((a, st), k')) = Except.ok r ↔ _
  cases h : m k with
  | error e => simp [bind, Except.bind]
  | ok v =>
    obtain ⟨a, k'⟩ := v
    simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq]
    exact ⟨fun h => ⟨a, k', rfl, h.symm⟩, fun ⟨_, _, h1, h3⟩ => by cases h1; exact h3.symm⟩

theorem multiYield_spec (hm : L.multi = true) {e : Expr} {st : List FnReq} {k : Nat} {t : ITm}
    {st' : List FnReq} {k' : Nat} (h : Ok (multiYield L F e) st k ((t, st'), k')) :
    st ⊆ st' ∧ k ≤ k' ∧ ∀ S, st' ⊆ S → Tr L S F k (.yield e) t := by
  unfold multiYield at h
  split at h
  · next s hk =>
    split at h
    · next hh hs =>
      by_cases hl : hh = F.live
      · rw [X.ite_f (c := (hh != F.live) = true) (by simp [hl])] at h
        xs at h
        obtain ⟨x, st1, k1, he, hr⟩ := h
        cases he; cases hr
        exact ⟨List.Subset.refl _, Nat.le_succ _, fun S _ => .myLoc hm hk hs hl (Nat.le_refl _)⟩
      · rw [X.ite_t (c := (hh != F.live) = true) (by simpa using hl)] at h; xs at h
    · xs at h
  · next s ty ups hk =>
    split at h
    · next h₀ hs =>
      cases hsi : F.since h₀ with
      | none => simp only [hsi] at h; xs at h
      | some cs =>
        simp only [hsi] at h
        rw [X.bind_ok] at h
        obtain ⟨done, st1, k1, h1, h2⟩ := h
        obtain ⟨done', st1', hr1, hs1, hq1⟩ := mUpds_spec h1
        cases hr1
        by_cases hall : cs.all done.contains = true
        · rw [X.ite_f (c := (!cs.all done.contains) = true) (by simp [hall])] at h2
          xs at h2
          obtain ⟨x, st2, k2, he, hr⟩ := h2
          cases he; cases hr
          refine ⟨hs1, Nat.le_succ _, fun S hS => .myUpd hm hk hs hsi (hq1 S hS) ?_ (Nat.le_refl _)⟩
          intro c hc
          simpa using (List.all_eq_true.1 hall) c hc
        · rw [X.ite_t (c := (!cs.all done.contains) = true) (by simpa using hall)] at h2
          xs at h2
    · xs at h
  · next T fs hk =>
    by_cases hT : T = L.prog.state
    · subst hT
      rw [X.ite_f (c := (L.prog.state != L.prog.state) = true) (by simp)] at h
      cases hct : F.ctor with
      | some _ => rw [hct, X.ite_t (by rfl : (some _).isSome = true)] at h; xs at h
      | none =>
        rw [hct, X.ite_f (by simp : ¬ (none : Option Var).isSome = true)] at h
        rw [X.bind_ok] at h
        obtain ⟨fills, st1, k1, h1, h2⟩ := h
        obtain ⟨fills', st1', hr1, hs1, hq1⟩ := mFields_spec h1
        cases hr1
        by_cases hany : L.cf.any (fs.length ≤ ·) = true
        · rw [X.ite_t hany] at h2; xs at h2
        rw [X.ite_f hany] at h2
        rw [X.bind_ok] at h2
        obtain ⟨x, st2, k2, h3, h4⟩ := h2
        rw [X.fresh_ok] at h3
        cases h3
        rw [X.lift_ok] at h4
        obtain ⟨t', k3, h5, he⟩ := h4
        cases he
        obtain ⟨hk3, hf⟩ := mFills_spec h5
        refine ⟨hs1, by simp at hk3; omega, fun S hS =>
          .myStruct hm hk rfl hct (hq1 S hS) (fun i hi => ?_) (Nat.le_refl _) hf⟩
        have := hany
        simp only [List.any_eq_true, decide_eq_true_eq, not_exists, not_and, Nat.not_le] at this
        exact this i hi
    · rw [X.ite_t (c := (T != L.prog.state) = true) (by simpa using hT)] at h; xs at h
  · xs at h


/-- What a successful run of `trStep` at fuel `n` gives. -/
def TrOK (L : Layout) (n : Nat) : Prop :=
  ∀ (F : Fr) (s : Step) (st : List FnReq) (k : Nat) (t : ITm) (st' : List FnReq) (k' : Nat),
    Ok (trStep L n F s) st k ((t, st'), k') →
    st ⊆ st' ∧ k ≤ k' ∧ ∀ S, st' ⊆ S → Tr L S F k s t

/-- The branches of an `any`, one by one. -/
theorem trAny_spec {n : Nat} (ih : TrOK L n) (F : Fr) :
    ∀ (bs : List Step) (st : List FnReq) (k : Nat) (ts : List ITm) (st' : List FnReq) (k' : Nat),
      Ok (trAny L n F bs) st k ((ts, st'), k') →
      st ⊆ st' ∧ k ≤ k' ∧ ts.length = bs.length ∧
        ∀ S, st' ⊆ S → ∀ (i : Nat) (b : Step) (t : ITm), bs[i]? = some b → ts[i]? = some t →
          Tr L S F k b t
  | [], st, k, ts, st', k', h => by
    rw [trAny, trAnyWith, X.pure_ok] at h
    cases h
    exact ⟨List.Subset.refl _, Nat.le_refl _, rfl, fun S _ i b t hb => by simp at hb⟩
  | b :: bs, st, k, ts, st', k', h => by
    rw [trAny, trAnyWith] at h
    xs at h
    obtain ⟨t, st1, k1, h1, ts', st2, k2, h2, hr⟩ := h
    cases hr
    obtain ⟨hs1, hk1, hq1⟩ := ih _ _ _ _ _ _ _ h1
    obtain ⟨hs2, hk2, hlen, hq2⟩ := trAny_spec ih F bs _ _ _ _ _ h2
    refine ⟨hs1.trans hs2, Nat.le_trans hk1 hk2, by simp [hlen], fun S hS i b' t' hb ht => ?_⟩
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hb ht
      subst hb ht
      exact hq1 S (hs2.trans hS)
    | succ i =>
      simp only [List.getElem?_cons_succ] at hb ht
      exact (hq2 S hS i b' t' hb ht).mono hk1

/-- The arms of a `match`, one by one. -/
theorem trArms_spec {n : Nat} (ih : TrOK L n) (F : Fr) (m : Var) :
    ∀ (arms : List (Pattern × Step)) (st : List FnReq) (k : Nat) (ts : List ITm)
      (st' : List FnReq) (k' : Nat),
      Ok (trArms L n F m arms) st k ((ts, st'), k') →
      st ⊆ st' ∧ k ≤ k' ∧ ∃ ts' : List ITm, ts = ts'.map (fun t => .act F.fr .second [m] t) ∧
        ts'.length = arms.length ∧
        ∀ S, st' ⊆ S → ∀ (i : Nat) (p : Pattern) (b : Step) (t : ITm), arms[i]? = some (p, b) →
          ts'[i]? = some t → (∀ l ∈ patBinds p, F.sh.get l = .data) ∧ Tr L S F k b t
  | [], st, k, ts, st', k', h => by
    rw [trArms, trArmsWith, X.pure_ok] at h
    cases h
    exact ⟨List.Subset.refl _, Nat.le_refl _, [], rfl, rfl, fun S _ i p b t hb => by simp at hb⟩
  | (p, b) :: arms, st, k, ts, st', k', h => by
    rw [trArms, trArmsWith] at h
    by_cases hp : (!(patBinds p).all fun l => F.sh.get l == Shape.data) = true
    · simp only [hp, ite_true] at h
      xs at h
    simp only [ite_eq_right hp] at h
    xs at h
    obtain ⟨t, st1, k1, h1, ts1, st2, k2, h2, hr⟩ := h
    cases hr
    obtain ⟨hs1, hk1, hq1⟩ := ih _ _ _ _ _ _ _ h1
    obtain ⟨hs2, hk2, ts', rfl, hlen, hq2⟩ := trArms_spec ih F m arms _ _ _ _ _ h2
    refine ⟨hs1.trans hs2, Nat.le_trans hk1 hk2, t :: ts', rfl, by simp [hlen],
      fun S hS i p' b' t' hb ht => ?_⟩
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb ht
      obtain ⟨rfl, rfl⟩ := hb
      subst ht
      refine ⟨fun l hl => ?_, hq1 S (hs2.trans hS)⟩
      simp only [Bool.not_eq_true', Bool.not_eq_false, List.all_eq_true, beq_iff_eq] at hp
      exact hp l hl
    | succ i =>
      simp only [List.getElem?_cons_succ] at hb ht
      exact ⟨(hq2 S hS i p' b' t' hb ht).1, (hq2 S hS i p' b' t' hb ht).2.mono hk1⟩

/-- **A successful translation is a derivation of `Tr`.** -/
theorem trStep_ok : ∀ n, TrOK L n
  | 0 => fun F s st k t st' k' h => by
    rw [trStep] at h
    xs at h
  | n + 1 => fun F s st k t st' k' h => by
    have ih : TrOK L n := trStep_ok n
    cases s with
    | yield e =>
      rw [trStep] at h
      cases hm : L.multi with
      | true =>
        simp only [hm, ite_true] at h
        exact multiYield_spec hm h
      | false =>
      simp only [hm, Bool.false_eq_true, ite_false] at h
      rw [X.bind_ok] at h
      obtain ⟨ot, st1, k1, h1, h⟩ := h
      obtain ⟨_, _, _, hr0, hs0, hnone, hsome⟩ := keyedYield_spec h1
      cases hr0
      cases ot with
      | some t0 =>
        simp only [X.pure_ok] at h
        cases h
        obtain ⟨hk, hq⟩ := hsome _ rfl
        exact ⟨hs0, hk, fun S hS => .keyed hm (hq S hS)⟩
      | none =>
        obtain ⟨rfl, rfl⟩ := hnone rfl
        simp only at h
        xs at h
        obtain ⟨hv, st1, k1, h1, x, st2, k2, hf, hr⟩ := h
        obtain ⟨_, _, hr1, hs, hq⟩ := yieldHandle_spec h1
        cases hr1
        cases hf
        cases hr
        exact ⟨hs, Nat.le_succ _, fun S hS => .yield hm (hq S hS) (Nat.le_refl _)⟩
    | stop =>
      rw [trStep] at h
      xs at h
      obtain ⟨x, st1, k1, hf, hr⟩ := h
      cases hf
      cases hr
      exact ⟨List.Subset.refl _, Nat.le_succ _, fun S _ => .stop⟩
    | let_ l v ks =>
      rw [trStep] at h
      cases hrc : L.readCall v with
      | some r =>
        obtain ⟨nm, recv, rest⟩ := r
        simp only [hrc] at h
        rw [X.bind_ok] at h
        obtain ⟨⟨hv, pre⟩, st1, k1, h1, h⟩ := h
        obtain ⟨_, _, _, hr1, hs1, hrd, hq1⟩ := readPre_spec h1
        cases hr1
        xs at h
        obtain ⟨av, _, _, hf1, x, _, _, hf2, t1, st2, k2, h2, hr⟩ := h
        cases hf1
        cases hf2
        cases hr
        obtain ⟨hs2, hk2, hq2⟩ := ih _ _ _ _ _ _ _ h2
        exact ⟨hs1.trans hs2, by omega, fun S hS =>
          .rdLet hrc hrd (hq1 S (hs2.trans hS)) (Nat.le_refl _) (Nat.lt_succ_self _) (hq2 S hS)⟩
      | none =>
      simp only [hrc] at h
      xs at h
      obtain ⟨shp, st1, k1, h1, t1, st2, k2, h2, hr⟩ := h
      cases hr
      obtain ⟨_, _, hr1, hs1, hq1⟩ := letShape_spec h1
      cases hr1
      obtain ⟨hs2, hk2, hq2⟩ := ih _ _ _ _ _ _ _ h2
      exact ⟨hs1.trans hs2, hk2, fun S hS => .let_ (hq1 S (hs2.trans hS)) (hq2 S hS)⟩
    | oneOf l d ks =>
      rw [trStep] at h
      xs at h
      obtain ⟨_, st1, k1, h1, t1, st2, k2, h2, hr⟩ := h
      cases hr
      obtain ⟨_, hr1, hs1, hq1⟩ := needCleanD_spec h1
      cases hr1
      obtain ⟨hs2, hk2, hq2⟩ := ih _ _ _ _ _ _ _ h2
      exact ⟨hs1.trans hs2, hk2, fun S hS => .oneOf (hq1 S (hs2.trans hS)) (hq2 S hS)⟩
    | any bs =>
      rw [trStep] at h
      split at h
      · next hbs =>
        xs at h
        obtain ⟨x, st1, k1, hf, hr⟩ := h
        cases hf
        cases hr
        have : bs = [] := by simpa using hbs
        subst this
        exact ⟨List.Subset.refl _, Nat.le_succ _, fun S _ => .anyNil⟩
      · next hbs =>
        xs at h
        obtain ⟨c, st0, k0, hf, ts, st1, k1, h1, hr⟩ := h
        cases hf
        cases hr
        obtain ⟨hs, hk, hlen, hq⟩ := trAny_spec ih F bs _ _ _ _ _ h1
        exact ⟨hs, Nat.le_trans (Nat.le_succ _) hk, fun S hS =>
          .any (by simpa using hbs) (Nat.le_refl _) hlen (hq S hS)⟩
    | ite c st se =>
      rw [trStep] at h
      cases hrc : L.readCall c with
      | some r =>
        obtain ⟨nm, recv, rest⟩ := r
        simp only [hrc] at h
        rw [X.bind_ok] at h
        obtain ⟨⟨hv, pre⟩, st1, k1, h1, h⟩ := h
        obtain ⟨_, _, _, hr1, hs1, hrd, hq1⟩ := readPre_spec h1
        cases hr1
        xs at h
        obtain ⟨av, _, _, hf1, x, _, _, hf2, b, _, _, hf3, t1, st2, k2, h2, t2, st3, k3, h3, hr⟩ := h
        cases hf1
        cases hf2
        cases hf3
        cases hr
        obtain ⟨hs2, hk2, hq2⟩ := ih _ _ _ _ _ _ _ h2
        obtain ⟨hs3, hk3, hq3⟩ := ih _ _ _ _ _ _ _ h3
        exact ⟨hs1.trans (hs2.trans hs3), by omega, fun S hS =>
          .rdIte hrc hrd (hq1 S (hs2.trans (hs3.trans hS))) (Nat.le_refl _) (Nat.lt_succ_self _)
            (Nat.lt_succ_self _) (hq2 S (hs3.trans hS)) ((hq3 S hS).mono hk2)⟩
      | none =>
      simp only [hrc] at h
      xs at h
      obtain ⟨_, st1, k1, h1, b, st1', k1', hf, t1, st2, k2, h2, t2, st3, k3, h3, hr⟩ := h
      obtain ⟨_, hr1, hs1, hq1⟩ := needClean_spec h1
      cases hr1
      cases hf
      cases hr
      obtain ⟨hs2, hk2, hq2⟩ := ih _ _ _ _ _ _ _ h2
      obtain ⟨hs3, hk3, hq3⟩ := ih _ _ _ _ _ _ _ h3
      exact ⟨hs1.trans (hs2.trans hs3), Nat.le_trans (Nat.le_succ _) (Nat.le_trans hk2 hk3),
        fun S hS => .ite (hq1 S (hs2.trans (hs3.trans hS))) (Nat.le_refl _) (hq2 S (hs3.trans hS))
          ((hq3 S hS).mono hk2)⟩
    | match_ sc arms =>
      rw [trStep] at h
      xs at h
      obtain ⟨_, st1, k1, h1, m, st1', k1', hf, ts, st2, k2, h2, hr⟩ := h
      obtain ⟨_, hr1, hs1, hq1⟩ := needClean_spec h1
      cases hr1
      cases hf
      cases hr
      obtain ⟨hs2, hk2, ts', rfl, hlen, hq2⟩ := trArms_spec ih F _ arms _ _ _ _ _ h2
      refine ⟨hs1.trans hs2, Nat.le_trans (Nat.le_succ _) hk2, fun S hS =>
        .match_ (hq1 S (hs2.trans hS)) (Nat.le_refl _) hlen (fun p b hpb => ?_)
          (fun i p b t hb ht => (hq2 S hS i p b t hb ht).2)⟩
      obtain ⟨i, hi, hib⟩ := List.getElem_of_mem hpb
      have hi' : i < ts'.length := hlen ▸ hi
      exact (hq2 S hS i p b ts'[i] (by rw [List.getElem?_eq_getElem hi, hib])
        (List.getElem?_eq_getElem hi')).1
    | random l d o => rw [trStep] at h; xs at h
    | bind l a args ks =>
      -- Keep the argument match intact until we know which kind of action this is.
      rw [trStep.eq_def] at h
      cases hmk : L.mark a with
      | some mk =>
        simp only [hmk] at h
        cases hm : L.multi with
        | true =>
        simp only [hm, ite_true] at h
        by_cases hnew : mk.ctor = true
        · rw [X.ite_t hnew] at h
          cases hct : F.ctor with
          | none => rw [hct] at h; xs at h
          | some hc =>
            rw [hct] at h
            cases hb : ctorBlock L L.cf.length [] (.bind l a args ks) with
            | mk cs rest =>
            simp only [hb] at h
            by_cases hbad : (cs.length != L.cf.length || !(cs.map (·.2)).Nodup) = true
            · rw [X.ite_t hbad] at h; xs at h
            rw [X.ite_f hbad] at h
            rw [X.bind_ok] at h
            obtain ⟨t1, st1, k1, h1, h2⟩ := h
            rw [X.pure_ok] at h2
            cases h2
            obtain ⟨hs1, hk1, hq1⟩ := ih _ _ _ _ _ _ _ h1
            simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_false_iff_not,
              not_or, Decidable.not_not] at hbad
            exact ⟨hs1, hk1, fun S hS => .mctor hm hmk hnew hct hb hbad.1 hbad.2 (hq1 S hS)⟩
        · rw [X.ite_f hnew] at h
          by_cases himpl : (L.impl (mk.iface, mk.op) != some a) = true
          · rw [X.ite_t himpl] at h; xs at h
          rw [X.ite_f himpl] at h
          have himpl' : L.impl (mk.iface, mk.op) = some a := by simpa using himpl
          cases args with
          | nil => xs at h
          | cons recv rest =>
            simp only [] at h
            rw [X.bind_ok] at h
            obtain ⟨x0, st0, k0, h0, h⟩ := h
            rw [X.pure_ok] at h0
            cases h0
            rw [X.bind_ok] at h
            obtain ⟨⟨c, hr, how⟩, st1, k1, h1, h⟩ := h
            obtain ⟨c', hr', how', hr1, hrecv⟩ := multiRecv_spec h1
            cases hr1
            rw [X.bind_ok] at h
            obtain ⟨_, st2, k2, h2, h⟩ := h
            refine (X.forIn_spec
              (R := fun S (e : Expr) (_ _ : PUnit) => Clean L.cf S F.sh.view e)
              (fun S S' p _ _ hS hp => hp.mono hS) ?_ _ _ _ _ _ h2).elim ?_
            rotate_left
            · rintro _ ⟨st2', hr2, hs2, hq2⟩
              cases hr2
              rw [X.bind_ok] at h
              obtain ⟨av, _, _, hf1, h⟩ := h
              rw [X.fresh_ok] at hf1
              cases hf1
              rw [X.bind_ok] at h
              obtain ⟨h', _, _, hf2, h⟩ := h
              rw [X.fresh_ok] at hf2
              cases hf2
              rw [X.bind_ok] at h
              obtain ⟨x, _, _, hf3, h⟩ := h
              rw [X.fresh_ok] at hf3
              cases hf3
              xs at h
              obtain ⟨t1, st3, k3, h3, hr⟩ := h
              cases hr
              obtain ⟨hs3, hk3, hq3⟩ := ih _ _ _ _ _ _ _ h3
              exact ⟨hs2.trans hs3, by omega, fun S hS =>
                .mop (kk := k + 1 + 1 + 1) hm hmk (by simpa using hnew) himpl' hrecv
                  (Fold.unit (R := fun e => Clean L.cf S F.sh.view e) (hq2 S (hs3.trans hS)))
                  (Nat.le_refl _) (Nat.lt_succ_self _) (Nat.lt_succ_self _)
                  (Nat.lt_succ_self _) (hq3 S hS)⟩
            · intro e _ st k r h
              xs at h
              obtain ⟨_, st1, _, h1, rfl⟩ := h
              obtain ⟨st', hr, hs, hq⟩ := needClean_spec h1
              cases hr
              exact ⟨_, _, rfl, hs, fun S hS => hq S hS⟩
        | false =>
        simp only [hm, Bool.false_eq_true, ite_false] at h
        by_cases hnew : mk.ctor = true
        · simp only [hnew, ite_true] at h
          by_cases hac : (a != L.ctor0) = true
          · simp only [hac, ite_true] at h
            xs at h
          · simp only [ite_eq_right hac] at h
            cases hct : F.ctor with
            | none => simp only [hct] at h; xs at h
            | some hv =>
              cases args with
              | cons r0 rest => simp only [hct] at h; xs at h
              | nil =>
                simp only [hct] at h
                xs at h
                obtain ⟨t1, st1, k1, h1, hr⟩ := h
                cases hr
                obtain ⟨hs1, hk1, hq1⟩ := ih _ _ _ _ _ _ _ h1
                exact ⟨hs1, hk1, fun S hS => .ctor hm hct (by simpa using hac) (hq1 S hS)⟩
        · simp only [ite_eq_right hnew] at h
          by_cases himpl : (L.impl (mk.iface, mk.op) != some a) = true
          · simp only [himpl, ite_true] at h
            xs at h
          simp only [ite_eq_right himpl] at h
          have himpl' : L.impl (mk.iface, mk.op) = some a := by simpa using himpl
          cases args with
          | nil => xs at h
          | cons recv rest =>
            simp only [] at h
            rw [X.bind_ok] at h
            obtain ⟨x0, st0, k0, h0, h⟩ := h
            rw [X.pure_ok] at h0
            cases h0
            cases hir : instRecv F recv with
            | some r =>
              obtain ⟨hv, h₀, av₀⟩ := r
              simp only [hir] at h
              by_cases hlive : (hv != F.live) = true
              · simp only [hlive, ite_true] at h
                xs at h
              simp only [ite_eq_right hlive] at h
              rw [X.bind_ok] at h
              obtain ⟨_, st2, k2, h2, h⟩ := h
              refine (X.forIn_spec
                (R := fun S (e : Expr) (_ _ : PUnit) => Clean L.cf S F.sh.view e)
                (fun S S' p _ _ hS hp => hp.mono hS) ?_ _ _ _ _ _ h2).elim ?_
              rotate_left
              · rintro _ ⟨st2', hr2, hs2, hq2⟩
                cases hr2
                rw [X.bind_ok] at h
                obtain ⟨av, _, _, hf1, h⟩ := h
                rw [X.fresh_ok] at hf1
                cases hf1
                rw [X.bind_ok] at h
                obtain ⟨h', _, _, hf2, h⟩ := h
                rw [X.fresh_ok] at hf2
                cases hf2
                rw [X.bind_ok] at h
                obtain ⟨x, _, _, hf3, h⟩ := h
                rw [X.fresh_ok] at hf3
                cases hf3
                try simp only at h
                xs at h
                obtain ⟨t1, st3, k3, h3, hr⟩ := h
                cases hr
                obtain ⟨hs3, hk3, hq3⟩ := ih _ _ _ _ _ _ _ h3
                refine ⟨hs2.trans hs3, by omega, fun S hS =>
                  .opI (kk := k + 1 + 1 + 1) hm hmk himpl' (instRecv_spec hir)
                    (Fold.unit (R := fun e => Clean L.cf S F.sh.view e) (hq2 S (hs3.trans hS)))
                    (Nat.le_refl _) (Nat.lt_succ_self _) (Nat.lt_succ_self _)
                    (Nat.lt_succ_self _) ?_⟩
                have := hq3 S hS
                cases hres : mk.res <;> simp only [hres, instShape] at this ⊢ <;> exact this
              · intro e _ st k r h
                xs at h
                obtain ⟨_, st1, _, h1, rfl⟩ := h
                obtain ⟨st', hr, hs, hq⟩ := needClean_spec h1
                cases hr
                exact ⟨_, _, rfl, hs, fun S hS => hq S hS⟩
            | none =>
            simp only [hir] at h
            rw [X.bind_ok] at h
            obtain ⟨⟨hv, key⟩, st1, k1, h1, h⟩ := h
            obtain ⟨_, _, hr1, hrecv, hrecvK⟩ := receiver_spec h1
            cases hr1
            rw [X.bind_ok] at h
            obtain ⟨_, st2, k2, h2, h⟩ := h
            refine (X.forIn_spec
              (R := fun S (e : Expr) (_ _ : PUnit) => Clean L.cf S F.sh.view e)
              (fun S S' p _ _ hS hp => hp.mono hS) ?_ _ _ _ _ _ h2).elim ?_
            rotate_left
            · rintro _ ⟨st2', hr2, hs2, hq2⟩
              cases hr2
              rw [X.bind_ok] at h
              obtain ⟨av, _, _, hf1, h⟩ := h
              rw [X.fresh_ok] at hf1
              cases hf1
              rw [X.bind_ok] at h
              obtain ⟨h', _, _, hf2, h⟩ := h
              rw [X.fresh_ok] at hf2
              cases hf2
              rw [X.bind_ok] at h
              obtain ⟨x, _, _, hf3, h⟩ := h
              rw [X.fresh_ok] at hf3
              cases hf3
              cases key with
              | none =>
                simp only at h
                xs at h
                obtain ⟨t1, st3, k3, h3, hr⟩ := h
                cases hr
                obtain ⟨hs3, hk3, hq3⟩ := ih _ _ _ _ _ _ _ h3
                refine ⟨hs2.trans hs3, by omega, fun S hS =>
                  .op (kk := k + 1 + 1 + 1) hm hmk himpl' (hrecv rfl)
                    (Fold.unit (R := fun e => Clean L.cf S F.sh.view e) (hq2 S (hs3.trans hS)))
                    (Nat.le_refl _) (by omega) (by omega) (Nat.ne_of_lt (Nat.lt_succ_self _))
                    (Nat.lt_succ_of_lt (Nat.lt_succ_self _)) (Nat.lt_succ_self _)
                    (hq3 S hS)⟩
              | some kk =>
                obtain ⟨kl, ke⟩ := kk
                simp only at h
                xs at h
                obtain ⟨t1, st3, k3, h3, hr⟩ := h
                cases hr
                obtain ⟨hs3, hk3, hq3⟩ := ih _ _ _ _ _ _ _ h3
                refine ⟨hs2.trans hs3, by omega, fun S hS =>
                  .opK (kk := k + 1 + 1 + 1) hm hmk himpl' (hrecvK kl ke rfl)
                    (Fold.unit (R := fun e => Clean L.cf S F.sh.view e) (hq2 S (hs3.trans hS)))
                    (Nat.le_refl _) (Nat.lt_succ_self _) (Nat.lt_succ_self _)
                    (Nat.lt_succ_self _) ?_⟩
                have := hq3 S hS
                cases hres : mk.res <;> simp only [hres] at this ⊢ <;> exact this
            · intro e _ st k r h
              xs at h
              obtain ⟨_, st1, _, h1, rfl⟩ := h
              obtain ⟨st', hr, hs, hq⟩ := needClean_spec h1
              cases hr
              exact ⟨_, _, rfl, hs, fun S hS => hq S hS⟩
      | none =>
        simp only [hmk] at h
        by_cases hin : L.inner.contains a = true
        · simp only [hin, ite_true] at h
          xs at h
        simp only [ite_eq_right hin] at h
        by_cases hma : (!isModelAction L a) = true
        · simp only [hma, ite_true] at h
          xs at h
        simp only [ite_eq_right hma] at h
        split at h
        · next s ty tail =>
          rw [X.bind_ok] at h
          obtain ⟨_, _, _, h0, h⟩ := h
          rw [X.pure_ok] at h0
          cases h0
          cases hsh : F.sh.get s with
          | data => simp only [hsh] at h; xs at h
          | hnd _ | pair _ | key _ | inst _ _ _ _ | pairAt _ _ _ _ => simp only [hsh] at h; xs at h
          | st hv =>
            simp only [hsh] at h
            rw [X.bind_ok] at h
            obtain ⟨_, _, _, h0, h⟩ := h
            rw [X.pure_ok] at h0
            cases h0
            by_cases hlive : (hv != F.live) = true
            · simp only [hlive, ite_true] at h
              xs at h
            simp only [ite_eq_right hlive] at h
            rw [X.bind_ok] at h
            obtain ⟨_, st2, k2, h2, h⟩ := h
            refine (X.forIn_spec
              (R := fun S (e : Expr) (_ _ : PUnit) => Clean L.cf S F.sh.view e)
              (fun S S' p _ _ hS hp => hp.mono hS) ?_ _ _ _ _ _ h2).elim ?_
            rotate_left
            · rintro _ ⟨st2', hr2, hs2, hq2⟩
              cases hr2
              cases hcal : L.prog.actions[a]? with
              | none => simp only [hcal] at h; xs at h
              | some callee =>
                simp only [hcal] at h
                rw [X.bind_ok] at h
                obtain ⟨av, _, _, hf1, h⟩ := h
                rw [X.fresh_ok] at hf1
                cases hf1
                rw [X.bind_ok] at h
                obtain ⟨fr', _, _, hf2, h⟩ := h
                rw [X.fresh_ok] at hf2
                cases hf2
                cases hct : F.ctor with
                | some _ => rw [hct] at h; simp only [Option.isSome_some, ite_true] at h; xs at h
                | none =>
                  rw [hct] at h
                  simp only [Option.isSome_none, Bool.false_eq_true, ite_false] at h
                  xs at h
                  obtain ⟨body, st3, k3, h3, h', _, _, hf3, x, _, _, hf4, t1, st4, k4, h4, hr⟩ := h
                  cases hf3
                  cases hf4
                  cases hr
                  obtain ⟨hs3, hk3, hq3⟩ := ih _ _ _ _ _ _ _ h3
                  obtain ⟨hs4, hk4, hq4⟩ := ih _ _ _ _ _ _ _ h4
                  refine ⟨hs2.trans (hs3.trans hs4), by omega, fun S hS =>
                    .call (kb := k + 1 + 1) (kk := k3 + 1 + 1) ⟨ty, tail, rfl⟩ hsh
                      (by simpa using hlive)
                      (Fold.unit (R := fun e => Clean L.cf S F.sh.view e)
                        (hq2 S (hs3.trans (hs4.trans hS))))
                      hcal hct (Nat.le_refl _) (Nat.lt_succ_self _) (Nat.lt_succ_self _)
                      (hq3 S (hs4.trans hS)) (by omega) (by omega)
                      (Nat.ne_of_lt (Nat.lt_succ_self _)) (Nat.lt_succ_of_lt (Nat.lt_succ_self _))
                      (Nat.lt_succ_self _) ?_⟩
                  rw [hct]
                  exact hq4 S hS
            · intro e _ st k r h
              xs at h
              obtain ⟨_, st1, _, h1, rfl⟩ := h
              obtain ⟨st', hr, hs, hq⟩ := needClean_spec h1
              cases hr
              exact ⟨_, _, rfl, hs, fun S hS => hq S hS⟩
        · xs at h

end Discipline
