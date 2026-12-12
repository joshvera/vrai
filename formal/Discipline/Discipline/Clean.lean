import Discipline.Translate

/-!
# Clean expressions read no handler

`cleanE` (`Discipline.Translate`) accepts an expression whose every local is data, except a field
other than the carrier of a state, the result half of an operation's pair, and a state passed
whole to a function whose body is clean with that parameter a state. This file proves what that
buys: a clean expression has the same value in two environments that agree up to handlers
(`AgE`), so the placeholder environment computes what the IR computes.

* `AgV cf sh v w`: `v` and `w` agree for a local of shape `sh`: equal for data; two structs of
  one type and length equal off the carrier field for a state; two pairs with one second half for
  an operation's result; anything for a handler.
* `FnsOK prog cf S`: every `(function, mask)` in `S` has a body that is clean with its masked
  parameters states, with requirements in `S` (what `fnsClean` returns).
* `evalF_clean`, `evalsF_clean`, `domainF_clean`: the evaluator agrees.

The proof is one induction on the evaluator's budget (`CleanAt`, `cleanAt_succ`), as in
`SpockIR.Mono`: `cleanE` is read one layer at a time (`all_clean`, `clean_call_inv`,
`binders_inv`), so its own fuel needs no induction. A call that passes a state evaluates its
arguments up to `AgArgs`, and the callee's frame then agrees under `maskShapes` (`ofArgs_ag`),
where `FnsOK` makes the body clean.
-/

namespace Discipline

open SpockIR

/-- Agreement of one local's two values, by its shape. -/
def AgV (cf : List Nat) : Shape → Val → Val → Prop
  | .data, v, w => v = w
  | .st _, v, w => ∃ t fs gs, v = .struct t fs ∧ w = .struct t gs ∧ fs.length = gs.length ∧
      ∀ i, i ∉ cf → fs[i]? = gs[i]?
  | .pair _, v, w => ∃ a b r, v = .tuple [a, r] ∧ w = .tuple [b, r]
  | .hnd _, _, _ => True
  | .key _, v, w => v = w
  | .inst .., _, _ => True
  | .pairAt .., v, w => ∃ a b r, v = .tuple [a, r] ∧ w = .tuple [b, r]

/-- Two environments that agree up to handlers: the same size, and each local agrees by its
shape. -/
def AgE (cf : List Nat) (sh : Shapes) (real ph : SpockIR.Env) : Prop :=
  real.size = ph.size ∧ ∀ l (h₁ : l < real.size) (h₂ : l < ph.size), AgV cf (sh.get l) real[l] ph[l]

/-- The shapes of a function's frame: its masked parameters are states. -/
def maskShapes (mask : List Bool) : Shapes :=
  (mask.zipIdx.filter (·.1)).map fun (_, i) => (i, .st 0)

/-- Every function in `S` is clean with its mask, and needs only functions in `S`. -/
def FnsOK (prog : Program) (cf : List Nat) (S : List FnReq) : Prop :=
  ∀ f mask, (f, mask) ∈ S → ∃ fn rs m, prog.fns[f]? = some fn ∧
    cleanE cf (maskShapes mask) m fn.body = some rs ∧ ∀ r ∈ rs, r ∈ S

/-- `e` is clean in `sh`, needing functions of `S` only. -/
def Clean (cf : List Nat) (S : List FnReq) (sh : Shapes) (e : Expr) : Prop :=
  ∃ m rs, cleanE cf sh m e = some rs ∧ ∀ r ∈ rs, r ∈ S

/-- `d` is clean in `sh`, needing functions of `S` only. -/
def CleanD (cf : List Nat) (S : List FnReq) (sh : Shapes) (d : Domain) : Prop :=
  ∃ m rs, cleanD cf sh m d = some rs ∧ ∀ r ∈ rs, r ∈ S

/-- The invariant of `fnsClean`: once every function done is clean with requirements done or
still to do, the result is closed and holds both lists. -/
theorem fnsClean_inv {L : Layout} {n : Nat} : ∀ (k : Nat) (todo done S : List FnReq),
    fnsClean L n k todo done = .ok S →
    (∀ f mask, (f, mask) ∈ done → ∃ fn rs, L.prog.fns[f]? = some fn ∧
      cleanE L.cf (maskShapes mask) n fn.body = some rs ∧ ∀ r ∈ rs, r ∈ done ∨ r ∈ todo) →
    FnsOK L.prog L.cf S ∧ (∀ r ∈ todo, r ∈ S) ∧ ∀ r ∈ done, r ∈ S
  | 0, _, _, _, h, _ => by rw [fnsClean] at h; cases h
  | k + 1, [], done, S, h, inv => by
    rw [fnsClean] at h
    cases h
    refine ⟨fun f mask hm => ?_, fun r hr => absurd hr List.not_mem_nil, fun r hr => hr⟩
    obtain ⟨fn, rs, h₁, h₂, h₃⟩ := inv f mask hm
    exact ⟨fn, rs, n, h₁, h₂, fun r hr => (h₃ r hr).elim id fun h => absurd h List.not_mem_nil⟩
  | k + 1, (f, mask) :: todo, done, S, h, inv => by
    rw [fnsClean] at h
    split at h
    · rename_i hmem
      have hmem : (f, mask) ∈ done := by simpa using hmem
      obtain ⟨h₁, h₂, h₃⟩ := fnsClean_inv k todo done S h fun f' mask' hm => by
        obtain ⟨fn, rs, a, b, d⟩ := inv f' mask' hm
        refine ⟨fn, rs, a, b, fun r hr => (d r hr).elim Or.inl fun hr => ?_⟩
        rcases List.mem_cons.1 hr with rfl | hr
        · exact Or.inl hmem
        · exact Or.inr hr
      refine ⟨h₁, fun r hr => ?_, h₃⟩
      rcases List.mem_cons.1 hr with rfl | hr
      · exact h₃ _ hmem
      · exact h₂ r hr
    · split at h
      · cases h
      · rename_i fn hfn
        dsimp only at h
        split at h
        · rename_i rs hrs
          obtain ⟨h₁, h₂, h₃⟩ := fnsClean_inv k (rs ++ todo) ((f, mask) :: done) S h
            fun f' mask' hm => by
              rcases List.mem_cons.1 hm with e | hm
              · cases e
                exact ⟨fn, rs, hfn, hrs, fun r hr => Or.inr (List.mem_append_left _ hr)⟩
              · obtain ⟨fn', rs', a, b, d⟩ := inv f' mask' hm
                refine ⟨fn', rs', a, b, fun r hr => ?_⟩
                rcases d r hr with hr | hr
                · exact Or.inl (List.mem_cons_of_mem _ hr)
                · rcases List.mem_cons.1 hr with rfl | hr
                  · exact Or.inl List.mem_cons_self
                  · exact Or.inr (List.mem_append_right _ hr)
          refine ⟨h₁, fun r hr => ?_, fun r hr => h₃ r (List.mem_cons_of_mem _ hr)⟩
          rcases List.mem_cons.1 hr with rfl | hr
          · exact h₃ _ List.mem_cons_self
          · exact h₂ r (List.mem_append_right _ hr)
        · cases h

/-- What `fnsClean` returns is closed. -/
theorem fnsClean_ok {L : Layout} {n k : Nat} {todo S : List FnReq}
    (h : fnsClean L n k todo [] = .ok S) : FnsOK L.prog L.cf S ∧ ∀ r ∈ todo, r ∈ S :=
  let ⟨h₁, h₂, _⟩ := fnsClean_inv k todo [] S h (fun _ _ hm => absurd hm List.not_mem_nil)
  ⟨h₁, h₂⟩

variable {cf : List Nat} {S : List FnReq} {sh : Shapes}

/-- `Shapes.get` tested against `data`, as a proposition. -/
theorem get_data_iff {l : LocalId} : (sh.get l == Shape.data) = true ↔ sh.get l = .data := by
  simp

/-- Every expression `cleanE.all` accepts is clean. -/
theorem all_clean {m : Nat} : ∀ {es : List Expr} {rs : List FnReq},
    cleanE.all cf sh m es = some rs → (∀ r ∈ rs, r ∈ S) → ∀ e ∈ es, Clean cf S sh e
  | [], _, _, _, _, he => by cases he
  | e :: es, rs, h, hrs, e', he => by
    rw [cleanE.all_cons] at h
    simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨r1, h1, r2, h2, rfl⟩ := h
    rcases List.mem_cons.1 he with rfl | he
    · exact ⟨m, r1, h1, fun r hr => hrs r (List.mem_append_left _ hr)⟩
    · exact all_clean h2 (fun r hr => hrs r (List.mem_append_right _ hr)) e' he

/-- Binding a data local to one value keeps the agreement. -/
theorem AgE.put {real ph : SpockIR.Env} (h : AgE cf sh real ph) {l : LocalId}
    (hl : sh.get l = .data) (v : Val) : AgE cf sh (real.put l v) (ph.put l v) := by
  refine ⟨by simp [Env.put, h.1], fun i h₁ h₂ => ?_⟩
  have hr : i < real.size := by simpa [Env.put] using h₁
  have hp : i < ph.size := by simpa [Env.put] using h₂
  have e₁ : (real.put l v)[i] = if l = i then v else real[i] :=
    Array.getElem_setIfInBounds hr
  have e₂ : (ph.put l v)[i] = if l = i then v else ph[i] :=
    Array.getElem_setIfInBounds hp
  rw [e₁, e₂]
  split
  · subst_vars; rw [hl]; rfl
  · exact h.2 i hr hp

/-- A data local reads the same in both environments. -/
theorem AgE.get_data {real ph : SpockIR.Env} (h : AgE cf sh real ph) {l : LocalId}
    (hl : sh.get l = .data) : real[l]? = ph[l]? := by
  by_cases hlt : l < real.size
  · have hlt' : l < ph.size := h.1 ▸ hlt
    have := h.2 l hlt hlt'
    rw [hl] at this
    simp [hlt, hlt', show real[l] = ph[l] from this]
  · have hlt' : ¬ l < ph.size := h.1 ▸ hlt
    simp [hlt, hlt']

/-- Two optional environments agree: both absent, or both present and agreeing. -/
def AgO (cf : List Nat) (sh : Shapes) : Option SpockIR.Env → Option SpockIR.Env → Prop
  | some a, some b => AgE cf sh a b
  | none, none => True
  | _, _ => False

mutual
/-- A pattern that binds data locals only matches in both environments or in neither, and
keeps the agreement. -/
theorem matchPat_ag : ∀ (p : Pattern) (v : Val) {real ph : SpockIR.Env},
    (∀ l ∈ patBinds p, sh.get l = .data) → AgE cf sh real ph →
    AgO cf sh (matchPat p v real) (matchPat p v ph)
  | .wild, _, _, _, _, hag => by simp only [matchPat]; exact hag
  | .bind l, v, _, _, hf, hag => by
    simp only [matchPat]; exact hag.put (hf l (by simp [patBinds])) v
  | .bool b, v, _, _, _, hag => by
    cases v <;> simp only [matchPat] <;> first | trivial | (split <;> first | exact hag | trivial)
  | .int b, v, _, _, _, hag => by
    cases v <;> simp only [matchPat] <;> first | trivial | (split <;> first | exact hag | trivial)
  | .atom _ b, v, _, _, _, hag => by
    cases v <;> simp only [matchPat] <;> first | trivial | (split <;> first | exact hag | trivial)
  | .ctor _ i ps, v, _, _, hf, hag => by
    cases v <;> simp only [matchPat] <;> first
      | trivial
      | (split <;> first | exact matchAll_ag ps _ (by simpa [patBinds] using hf) hag | trivial)
  | .tuple ps, v, _, _, hf, hag => by
    cases v <;> simp only [matchPat] <;> first
      | trivial
      | (split <;> first | exact matchAll_ag ps _ (by simpa [patBinds] using hf) hag | trivial)
  | .or ps, v, _, _, hf, hag => by
    simpa only [matchPat] using matchAny_ag ps v (by simpa [patBinds] using hf) hag
  | .bitvec _, v, _, _, _, hag => by
    cases v <;> simp only [matchPat] <;> first | trivial | (split <;> first | exact hag | trivial)

/-- `matchPat_ag` for a list of patterns against a list of values. -/
theorem matchAll_ag : ∀ (ps : List Pattern) (vs : List Val) {real ph : SpockIR.Env},
    (∀ l ∈ patBinds.patsBinds ps, sh.get l = .data) → AgE cf sh real ph →
    AgO cf sh (matchAll ps vs real) (matchAll ps vs ph)
  | [], [], _, _, _, hag => by simp only [matchAll]; exact hag
  | [], _ :: _, _, _, _, _ => by simp only [matchAll]; trivial
  | _ :: _, [], _, _, _, _ => by simp only [matchAll]; trivial
  | p :: ps, v :: vs, real, ph, hf, hag => by
    have h1 := matchPat_ag p v (real := real) (ph := ph)
      (fun l hl => hf l (by simp [patBinds.patsBinds, hl])) hag
    simp only [matchAll]
    cases hr : matchPat p v real <;> cases hp : matchPat p v ph <;> rw [hr, hp] at h1 <;>
      first
      | trivial
      | exact h1.elim
      | exact matchAll_ag ps vs (fun l hl => hf l (by simp [patBinds.patsBinds, hl])) h1

/-- `matchPat_ag` for the alternatives of an or-pattern. -/
theorem matchAny_ag : ∀ (ps : List Pattern) (v : Val) {real ph : SpockIR.Env},
    (∀ l ∈ patBinds.patsBinds ps, sh.get l = .data) → AgE cf sh real ph →
    AgO cf sh (matchAny ps v real) (matchAny ps v ph)
  | [], _, _, _, _, _ => by simp only [matchAny]; trivial
  | p :: ps, v, real, ph, hf, hag => by
    have h1 := matchPat_ag p v (real := real) (ph := ph)
      (fun l hl => hf l (by simp [patBinds.patsBinds, hl])) hag
    simp only [matchAny]
    cases hr : matchPat p v real <;> cases hp : matchPat p v ph <;> rw [hr, hp] at h1 <;>
      first
      | exact h1.elim
      | exact h1
      | exact matchAny_ag ps v (fun l hl => hf l (by simp [patBinds.patsBinds, hl])) hag
end

/-- The first matching arm is the same arm in both environments, and its bindings agree. -/
theorem findArm_ag {β : Type} (v : Val) : ∀ (arms : List (Pattern × β)) {real ph : SpockIR.Env},
    (∀ a ∈ arms, ∀ l ∈ patBinds a.1, sh.get l = .data) → AgE cf sh real ph →
    (findArm v real arms = none ∧ findArm v ph arms = none) ∨
      ∃ r p b, findArm v real arms = some (r, b) ∧ findArm v ph arms = some (p, b) ∧
        AgE cf sh r p ∧ b ∈ arms.map (·.2)
  | [], _, _, _, _ => Or.inl ⟨rfl, rfl⟩
  | (p, b) :: arms, real, ph, hf, hag => by
    have h1 := matchPat_ag p v (real := real) (ph := ph) (hf (p, b) (by simp)) hag
    simp only [findArm]
    cases hr : matchPat p v real <;> cases hp : matchPat p v ph <;> rw [hr, hp] at h1
    · rcases findArm_ag v arms (fun a ha => hf a (List.mem_cons_of_mem _ ha)) hag with h | h
      · exact Or.inl h
      · obtain ⟨r, p', b', h2, h3, h4, h5⟩ := h
        exact Or.inr ⟨r, p', b', h2, h3, h4, by simp only [List.map_cons, List.mem_cons]; exact Or.inr h5⟩
    · exact h1.elim
    · exact h1.elim
    · exact Or.inr ⟨_, _, b, rfl, rfl, h1, by simp⟩

/-- A loop whose bodies agree on the list's elements. -/
theorem forIn_congr_mem {α β : Type} {f g : α → β → M (ForInStep β)} :
    ∀ (l : List α), (∀ a ∈ l, ∀ b, f a b = g a b) → ∀ b : β, forIn l b f = forIn l b g
  | [], _, _ => rfl
  | a :: l, h, b => by
    rw [List.forIn_cons, List.forIn_cons, h a (by simp)]
    congr 1
    funext r
    cases r with
    | done b => rfl
    | yield b => exact forIn_congr_mem l (fun a ha => h a (List.mem_cons_of_mem _ ha)) b

/-- A `mapM` whose functions agree on the list's elements. -/
theorem mapM_congr_mem {α β : Type} {f g : α → M β} :
    ∀ (l : List α), (∀ a ∈ l, f a = g a) → l.mapM f = l.mapM g
  | [], _ => rfl
  | a :: l, h => by
    rw [List.mapM_cons, List.mapM_cons, h a (by simp),
      mapM_congr_mem l fun a ha => h a (List.mem_cons_of_mem _ ha)]

/-! ### Function frames -/

/-- A frame of arguments has the size asked for. -/
theorem ofArgs_size (vals : List Val) (n : Nat) : (Env.ofArgs vals n).size = n := by
  have key : ∀ (vs : List Val) (k : Nat) (en : SpockIR.Env),
      ((vs.zipIdx k).foldl (fun en (x : Val × Nat) => en.put x.2 x.1) en).size = en.size := by
    intro vs
    induction vs with
    | nil => intro k en; rfl
    | cons v vs ih =>
      intro k en
      simp only [List.zipIdx_cons, List.foldl_cons]
      rw [ih]; simp [Env.put]
  exact (key vals 0 (Env.new n)).trans (by simp [Env.new])

/-- A frame of arguments: within its size, a parameter holds its argument and any other local
the default value. -/
theorem ofArgs_get (vals : List Val) (n l : Nat) (h : l < n) :
    (Env.ofArgs vals n)[l]? = some (vals[l]?.getD default) := by
  have key : ∀ (vs : List Val) (k : Nat) (en : SpockIR.Env), l < en.size →
      ((vs.zipIdx k).foldl (fun en (x : Val × Nat) => en.put x.2 x.1) en)[l]? =
        if k ≤ l ∧ l - k < vs.length then vs[l - k]? else en[l]? := by
    intro vs
    induction vs with
    | nil => intro k en _; simp
    | cons v vs ih =>
      intro k en hl
      have hl' : l < (en.put k v).size := by simpa [Env.put] using hl
      have h2 := ih (k + 1) (en.put k v) hl'
      simp only [List.zipIdx_cons, List.foldl_cons]
      rw [h2]
      simp only [Env.put, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds,
        List.length_cons, List.getElem?_cons]
      by_cases hkl : k = l
      · subst hkl; simp [hl]; intro h; omega
      · by_cases hlt : k < l
        · have e : l - k - 1 = l - (k + 1) := by omega
          simp only [hkl, ite_false, e, show l - k ≠ 0 by omega]
          by_cases hb : l - (k + 1) < vs.length
          · simp [hb, show k + 1 ≤ l by omega, show k ≤ l by omega, show l - k < vs.length + 1 by omega]
          · simp [hb, show ¬ (l - k < vs.length + 1) by omega]
        · simp [hkl, show ¬ (k + 1 ≤ l) by omega, show ¬ (k ≤ l) by omega]
  have h2 := key vals 0 (Env.new n) (by simpa [Env.new] using h)
  simp only [Nat.zero_le, true_and, Nat.sub_zero] at h2
  show ((vals.zipIdx 0).foldl (fun en (x : Val × Nat) => en.put x.2 x.1) (Env.new n))[l]? = _
  rw [h2]
  by_cases hv : l < vals.length
  · simp [hv]
  · simp [hv, Env.new, h]

/-- The shape `maskShapes` gives a local: a state at a masked parameter, data elsewhere. -/
theorem maskShapes_get (mask : List Bool) (l : Nat) :
    (maskShapes mask).get l = if mask[l]? = some true then .st 0 else .data := by
  have key : ∀ (mask : List Bool) (k : Nat),
      (((mask.zipIdx k).filter (·.1)).map fun (x : Bool × Nat) => (x.2, Shape.st 0)).lookup l =
        if k ≤ l ∧ mask[l - k]? = some true then some (.st 0) else none := by
    intro mask
    induction mask with
    | nil => intro k; simp
    | cons b bs ih =>
      intro k
      have ih' := ih (k + 1)
      by_cases hkl : k = l
      · subst hkl
        cases b <;> simp [List.zipIdx_cons, ih'] <;> intro h <;> omega
      · have hne : (l == k) = false := by simp; omega
        cases b <;> simp only [List.zipIdx_cons, List.filter_cons, List.map_cons, List.lookup_cons,
          hne, ih', ite_true, List.getElem?_cons, Bool.false_eq_true, ite_false]
        all_goals
          by_cases hlt : k < l
          · have e : l - k - 1 = l - (k + 1) := by omega
            simp [e, show l - k ≠ 0 by omega, show k + 1 ≤ l by omega, show k ≤ l by omega]
          · simp [show ¬ (k + 1 ≤ l) by omega, show ¬ (k ≤ l) by omega]
  have := key mask 0
  simp only [Nat.zero_le, true_and, Nat.sub_zero] at this
  unfold Shapes.get maskShapes
  show ((((mask.zipIdx 0).filter (·.1)).map fun (x : Bool × Nat) => (x.2, Shape.st 0)).lookup l).getD _ = _
  rw [this]
  split <;> rfl

/-! ### Reading `cleanE` -/

/-- A guarded option that is present: the guard holds. -/
theorem of_ite_none {α : Type} {p : Prop} [Decidable p] {x : Option α} {r : α}
    (h : (if p then x else none) = some r) : p ∧ x = some r := by
  split at h
  · exact ⟨‹p›, h⟩
  · cases h

/-- Whether an argument is a state local, passed whole. -/
def argSt (sh : Shapes) : Expr → Bool
  | .mk (.local_ l) _ => (sh.get l).isSt
  | _ => false

/-- A clean call: each argument is a state local or clean, and a call that passes a state is
required with its mask. -/
theorem clean_call_inv {m : Nat} {f : FnId} {args : List Expr} {info : TyId} {rs : List FnReq}
    (h : cleanE cf sh (m + 1) (.mk (.call f args) info) = some rs) (hrs : ∀ r ∈ rs, r ∈ S) :
    (∀ a ∈ args, argSt sh a = true ∨ Clean cf S sh a) ∧
      ((args.map (argSt sh)).any id = true → (f, args.map (argSt sh)) ∈ S) := by
  have key : ∀ (g g' : Expr → Bool), g = argSt sh → (g' = fun e => !argSt sh e) →
      (do let rs ← cleanE.all cf sh m (args.filter g')
          pure (if (args.map g).any id then (f, args.map g) :: rs else rs)) = some rs →
      (∀ a ∈ args, argSt sh a = true ∨ Clean cf S sh a) ∧
        ((args.map (argSt sh)).any id = true → (f, args.map (argSt sh)) ∈ S) := by
    rintro _ _ rfl rfl h
    simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨rs', h1, rfl⟩ := h
    refine ⟨fun a ha => ?_, fun hany => hrs _ (by simp [hany])⟩
    cases hst : argSt sh a
    · refine Or.inr (all_clean h1 (fun r hr => hrs r ?_) a (by simp [ha, hst]))
      split
      · exact List.mem_cons_of_mem _ hr
      · exact hr
    · exact Or.inl rfl
  simp only [cleanE] at h
  refine key _ _ ?_ ?_ h
  · funext e; obtain ⟨k, _⟩ := e; cases k <;> rfl
  · funext e; obtain ⟨k, _⟩ := e; cases k <;> rfl

/-- Binders a clean expression may have: each binds a data local over a clean domain. -/
def Binders (cf : List Nat) (S : List FnReq) (sh : Shapes) (bs : List (LocalId × Domain)) : Prop :=
  ∀ b ∈ bs, sh.get b.1 = .data ∧ CleanD cf S sh b.2

/-- The binders of a clean quantifier or comprehension, and what it leaves of its body. -/
theorem binders_inv {m : Nat} {bs : List (LocalId × Domain)} {X : Option (List FnReq)}
    {rs : List FnReq} (dom : LocalId × Domain → Option (List FnReq))
    (hdom : ∀ b, dom b = cleanD cf sh m b.2)
    (h : (if ((bs.map (·.1)).all fun l => sh.get l == Shape.data) = true then
        (do let ds ← bs.mapM dom
            let r ← X
            pure (ds.flatten ++ r)) else none) = some rs) (hrs : ∀ r ∈ rs, r ∈ S) :
    Binders cf S sh bs ∧ ∃ rs', X = some rs' ∧ ∀ r ∈ rs', r ∈ S := by
  have key : ∀ (bs : List (LocalId × Domain)) (ds : List (List FnReq)), bs.mapM dom = some ds →
      ∀ b ∈ bs, ∃ r, dom b = some r ∧ ∀ x ∈ r, x ∈ ds.flatten := by
    intro bs
    induction bs with
    | nil => intro _ _ b hb; cases hb
    | cons b bs ih =>
      intro ds h b' hb'
      simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
      obtain ⟨r, h1, ds', h2, rfl⟩ := h
      rcases List.mem_cons.1 hb' with rfl | hb'
      · exact ⟨r, h1, fun x hx => by simp [hx]⟩
      · obtain ⟨r', h3, h4⟩ := ih ds' h2 b' hb'
        exact ⟨r', h3, fun x hx => by simp [h4 x hx]⟩
  obtain ⟨hf, h⟩ := of_ite_none h
  simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
  obtain ⟨ds, h1, r, h2, rfl⟩ := h
  refine ⟨fun b hb => ⟨?_, ?_⟩, r, h2, fun x hx => hrs x (List.mem_append_right _ hx)⟩
  · simpa using List.all_eq_true.1 hf b.1 (List.mem_map.2 ⟨b, hb, rfl⟩)
  · obtain ⟨r', h3, h4⟩ := key bs ds h1 b hb
    exact ⟨m, r', (hdom b) ▸ h3, fun x hx => hrs x (List.mem_append_left _ (h4 x hx))⟩

/-- The binder of a clean `choose` or map comprehension, and its body. -/
theorem binder_inv {m : Nat} {l : LocalId} {d : Domain} {D X : Option (List FnReq)}
    {rs : List FnReq} (hD : D = cleanD cf sh m d)
    (h : (if ([l].all fun l => sh.get l == Shape.data) = true then
        (do let a ← D
            let b ← X
            pure (a ++ b)) else none) = some rs) (hrs : ∀ r ∈ rs, r ∈ S) :
    sh.get l = .data ∧ CleanD cf S sh d ∧ ∃ rs', X = some rs' ∧ ∀ r ∈ rs', r ∈ S := by
  obtain ⟨hf, h⟩ := of_ite_none h
  simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
  obtain ⟨a, h1, b, h2, rfl⟩ := h
  exact ⟨by simpa using hf, ⟨m, a, hD ▸ h1, fun x hx => hrs x (List.mem_append_left _ hx)⟩,
    b, h2, fun x hx => hrs x (List.mem_append_right _ hx)⟩

/-! ### Results that agree -/

/-- Two results agree up to `R`: the same error, or values `R` relates. -/
def RelM {α : Type} (R : α → α → Prop) : M α → M α → Prop
  | .ok a, .ok b => R a b
  | .error e, .error e' => e = e'
  | _, _ => False

/-- A local's two values agree by its shape, at any budget. -/
theorem evalF_local_rel (c : Ctx) {real ph : SpockIR.Env} (hag : AgE cf sh real ph) (n fuel : Nat)
    (l : LocalId) (ty : TyId) :
    RelM (AgV cf (sh.get l)) (evalF n c fuel real (.mk (.local_ l) ty))
      (evalF n c fuel ph (.mk (.local_ l) ty)) := by
  cases n with
  | zero => simp only [evalF]; exact rfl
  | succ n =>
    simp only [evalF]
    by_cases hlt : l < real.size
    · have hlt' : l < ph.size := hag.1 ▸ hlt
      simp only [Array.getElem?_eq_getElem hlt, Array.getElem?_eq_getElem hlt']
      exact hag.2 l hlt hlt'
    · have hlt' : ¬ l < ph.size := hag.1 ▸ hlt
      simp only [Array.getElem?_eq_none (Nat.le_of_not_lt hlt),
        Array.getElem?_eq_none (Nat.le_of_not_lt hlt')]
      exact rfl

/-- The values of a call's arguments agree: a state passed whole as states do, the rest as
data. -/
def AgArgs (cf : List Nat) (sh : Shapes) (args : List Expr) (vs ws : List Val) : Prop :=
  vs.length = args.length ∧ ws.length = args.length ∧
    ∀ (i : Nat) (a : Expr) (v w : Val), args[i]? = some a → vs[i]? = some v → ws[i]? = some w →
      AgV cf (if argSt sh a then .st 0 else .data) v w

/-- Arguments that agree one by one agree as a list. -/
theorem mapM_rel {f g : Expr → M Val} : ∀ (args : List Expr),
    (∀ a ∈ args, RelM (AgV cf (if argSt sh a then .st 0 else .data)) (f a) (g a)) →
    RelM (AgArgs cf sh args) (args.mapM f) (args.mapM g)
  | [], _ => by
    rw [List.mapM_nil, List.mapM_nil]
    exact ⟨rfl, rfl, fun i a v w ha => by simp at ha⟩
  | a :: args, h => by
    have h1 := h a (by simp)
    have h2 := mapM_rel args (fun a ha => h a (List.mem_cons_of_mem _ ha))
    rw [List.mapM_cons, List.mapM_cons]
    cases hf : f a <;> cases hg : g a <;> rw [hf, hg] at h1 <;> try exact h1.elim
    · exact h1
    · cases hfs : args.mapM f <;> cases hgs : args.mapM g <;> rw [hfs, hgs] at h2 <;>
        try exact h2.elim
      · exact h2
      · obtain ⟨l1, l2, h3⟩ := h2
        refine ⟨by simp [l1], by simp [l2], fun i a' v w ha hv hw => ?_⟩
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at ha hv hw
          subst ha hv hw
          exact h1
        | succ i => exact h3 i a' v w (by simpa using ha) (by simpa using hv) (by simpa using hw)

/-- Agreeing arguments make agreeing frames, the masked parameters states. -/
theorem ofArgs_ag {args : List Expr} {vs ws : List Val} (h : AgArgs cf sh args vs ws) (n : Nat) :
    AgE cf (maskShapes (args.map (argSt sh))) (Env.ofArgs vs n) (Env.ofArgs ws n) := by
  obtain ⟨l1, l2, h3⟩ := h
  refine ⟨by rw [ofArgs_size, ofArgs_size], fun l hl₁ hl₂ => ?_⟩
  have hl : l < n := ofArgs_size vs n ▸ hl₁
  have e₁ := ofArgs_get vs n l hl
  have e₂ := ofArgs_get ws n l hl
  rw [Array.getElem?_eq_getElem hl₁, Option.some.injEq] at e₁
  rw [Array.getElem?_eq_getElem hl₂, Option.some.injEq] at e₂
  rw [e₁, e₂, maskShapes_get, List.getElem?_map]
  by_cases hla : l < args.length
  · have hv : vs[l]? = some vs[l] := List.getElem?_eq_getElem (l1 ▸ hla)
    have hw : ws[l]? = some ws[l] := List.getElem?_eq_getElem (l2 ▸ hla)
    have := h3 l args[l] _ _ (List.getElem?_eq_getElem hla) hv hw
    rw [hv, hw, List.getElem?_eq_getElem hla]
    simp only [Option.map_some, Option.some.injEq, Option.getD_some]
    exact this
  · have hn := Nat.le_of_not_lt hla
    rw [List.getElem?_eq_none hn, List.getElem?_eq_none (l1 ▸ hn),
      List.getElem?_eq_none (l2 ▸ hn)]
    exact rfl

/-- Arguments that pass no state are equal. -/
theorem AgArgs.eq {args : List Expr} {vs ws : List Val} (h : AgArgs cf sh args vs ws)
    (hno : ¬ (args.map (argSt sh)).any id = true) : vs = ws := by
  obtain ⟨l1, l2, h3⟩ := h
  refine List.ext_getElem (l1.trans l2.symm) fun i h₁ h₂ => ?_
  have hi : i < args.length := l1 ▸ h₁
  have := h3 i args[i] _ _ (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem h₁)
    (List.getElem?_eq_getElem h₂)
  have hst : argSt sh args[i] = false := by
    cases hst : argSt sh args[i]
    · rfl
    · exact (hno (List.any_eq_true.2 ⟨true, List.mem_map.2 ⟨_, List.getElem_mem hi, hst⟩, rfl⟩)).elim
  rw [hst] at this
  exact this

/-- A bind of equal results. -/
theorem bind_congr_left {α β : Type} {m m' : M α} (k : α → M β) (h : m = m') :
    m >>= k = m' >>= k := h ▸ rfl

/-- A bind of continuations that agree. -/
theorem bind_congr_right {α β : Type} (m : M α) {k k' : α → M β} (h : ∀ a, k a = k' a) :
    m >>= k = m >>= k' := by
  rw [funext h]

/-! ### One budget step -/

/-- Everything the evaluator computes at budget `n` agrees in environments that agree up to
handlers. -/
structure CleanAt (c : Ctx) (cf : List Nat) (S : List FnReq) (n : Nat) : Prop where
  eval : ∀ (fuel : Nat) {sh : Shapes} {real ph : SpockIR.Env} {e : Expr},
    Clean cf S sh e → AgE cf sh real ph → evalF n c fuel real e = evalF n c fuel ph e
  evals : ∀ (fuel : Nat) {sh : Shapes} {real ph : SpockIR.Env} {es : List Expr},
    (∀ e ∈ es, Clean cf S sh e) → AgE cf sh real ph →
    evalsF n c fuel real es = evalsF n c fuel ph es
  args : ∀ (fuel : Nat) {sh : Shapes} {real ph : SpockIR.Env} (as : List Expr),
    (∀ a ∈ as, argSt sh a = true ∨ Clean cf S sh a) → AgE cf sh real ph →
    RelM (AgArgs cf sh as) (evalsF n c fuel real as) (evalsF n c fuel ph as)
  domain : ∀ (fuel : Nat) {sh : Shapes} {real ph : SpockIR.Env} {d : Domain},
    CleanD cf S sh d → AgE cf sh real ph → domainF n c fuel real d = domainF n c fuel ph d
  quant : ∀ (fuel : Nat) {sh : Shapes} {real ph : SpockIR.Env} (ex : Bool)
    {bs : List (LocalId × Domain)} {body : Expr}, Binders cf S sh bs → Clean cf S sh body →
    AgE cf sh real ph → quantF n c fuel real ex bs body = quantF n c fuel ph ex bs body
  combos : ∀ (fuel : Nat) {sh : Shapes} {real ph : SpockIR.Env} {bs : List (LocalId × Domain)}
    {f f' : SpockIR.Env → M (List Val)}, Binders cf S sh bs →
    (∀ r p, AgE cf sh r p → f r = f' p) → AgE cf sh real ph →
    combosF n c fuel real bs f = combosF n c fuel ph bs f'

/-- At budget `0` every answer is the budget error. -/
theorem cleanAt_zero (c : Ctx) (cf : List Nat) (S : List FnReq) : CleanAt c cf S 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intros; rw [evalF, evalF]
  · intros; rw [evalsF, evalsF]
  · intros; rw [evalsF, evalsF]; exact rfl
  · intros; rw [domainF, domainF]
  · intros; rw [quantF, quantF]
  · intros; rw [combosF, combosF]

/-- One budget step: by cases on the expression, each subexpression one budget down. -/
theorem cleanAt_succ {c : Ctx} {cf : List Nat} {S : List FnReq} (hS : FnsOK c.prog cf S) {n : Nat}
    (ih : CleanAt c cf S n) : CleanAt c cf S (n + 1) := by
  have ihE := @ih.eval
  have ihEs := @ih.evals
  have ihA := @ih.args
  have ihD := @ih.domain
  have ihQ := @ih.quant
  have ihC := @ih.combos
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro fuel sh real ph e hc hag
    obtain ⟨m, rs, h, hrs⟩ := hc
    cases m with
    | zero => rw [cleanE] at h; cases h
    | succ m =>
    obtain ⟨kind, info⟩ := e
    -- The subexpressions `cleanE.all` checks have one value.
    have sub : ∀ {es : List Expr} {rs' : List FnReq}, cleanE.all cf sh m es = some rs' →
        (∀ r ∈ rs', r ∈ S) → ∀ e ∈ es, ∀ {real ph : SpockIR.Env}, AgE cf sh real ph →
        evalF n c fuel real e = evalF n c fuel ph e :=
      fun h hrs e he _ _ hag => ihE fuel (all_clean h hrs e he) hag
    have subs : ∀ {es : List Expr} {rs' : List FnReq}, cleanE.all cf sh m es = some rs' →
        (∀ r ∈ rs', r ∈ S) → evalsF n c fuel real es = evalsF n c fuel ph es :=
      fun h hrs => ihEs fuel (all_clean h hrs) hag
    cases kind with
    | bool b => simp only [evalF]
    | int k => simp only [evalF]
    | atom t i => simp only [evalF]
    | const k => simp only [evalF]
    | bitvec _ => simp only [evalF]
    | local_ l =>
      simp only [cleanE] at h
      simp only [evalF, hag.get_data (get_data_iff.1 (of_ite_none h).1)]
    | field e i =>
      by_cases hl : ∃ l ty, e = .mk (.local_ l) ty
      · obtain ⟨l, ty, rfl⟩ := hl
        simp only [cleanE] at h
        have hloc := evalF_local_rel c hag n fuel l ty
        simp only [evalF]
        cases hs : sh.get l with
        | data =>
          have : evalF n c fuel real (.mk (.local_ l) ty) = evalF n c fuel ph (.mk (.local_ l) ty) :=
            ihE fuel ⟨1, [], by simp [cleanE, hs], by simp⟩ hag
          rw [this]
        | st x =>
          rw [hs] at h hloc
          have hi : i ∉ cf := by simpa using (of_ite_none h).1
          cases hr : evalF n c fuel real (.mk (.local_ l) ty) <;>
            cases hp : evalF n c fuel ph (.mk (.local_ l) ty) <;> rw [hr, hp] at hloc
          · cases hloc; rfl
          · exact hloc.elim
          · exact hloc.elim
          · obtain ⟨t, fs, gs, rfl, rfl, _, hfg⟩ := hloc
            simp only [bind, Except.bind, hfg i hi]
        | _ => rw [hs] at h; cases h
      · rw [cleanE] at h
        · simp only [evalF, ihE fuel ⟨m, rs, h, hrs⟩ hag]
        · intro l ty he; exact hl ⟨l, ty, he⟩
    | component e i =>
      by_cases hl : ∃ l ty, e = .mk (.local_ l) ty
      · obtain ⟨l, ty, rfl⟩ := hl
        simp only [cleanE] at h
        have hloc := evalF_local_rel c hag n fuel l ty
        simp only [evalF]
        cases hs : sh.get l with
        | data =>
          have : evalF n c fuel real (.mk (.local_ l) ty) = evalF n c fuel ph (.mk (.local_ l) ty) :=
            ihE fuel ⟨1, [], by simp [cleanE, hs], by simp⟩ hag
          rw [this]
        | pair x =>
          rw [hs] at h hloc
          have hi : i = 1 := by simpa using (of_ite_none h).1
          cases hr : evalF n c fuel real (.mk (.local_ l) ty) <;>
            cases hp : evalF n c fuel ph (.mk (.local_ l) ty) <;> rw [hr, hp] at hloc
          · cases hloc; rfl
          · exact hloc.elim
          · exact hloc.elim
          · obtain ⟨a, b, r, rfl, rfl⟩ := hloc
            subst hi
            rfl
        | _ => rw [hs] at h; cases h
      · rw [cleanE] at h
        · simp only [evalF, ihE fuel ⟨m, rs, h, hrs⟩ hag]
        · intro l ty he; exact hl ⟨l, ty, he⟩
    | index a b =>
      simp only [cleanE] at h
      simp only [evalF, sub h hrs a (by simp) hag, sub h hrs b (by simp) hag]
    | unary op a =>
      simp only [cleanE] at h
      cases op <;> simp only [evalF, ihE fuel ⟨m, rs, h, hrs⟩ hag]
    | binary op a b =>
      simp only [cleanE] at h
      cases op <;> simp only [evalF, sub h hrs a (by simp) hag, sub h hrs b (by simp) hag]
    | builtin b args =>
      simp only [cleanE] at h
      have hs := subs h hrs
      cases b
      case defined =>
        match args, h with
        | [a], h => simp only [evalF, sub h hrs a (by simp) hag]
        | [], _ => simp only [evalF]
        | _ :: _ :: _, _ => simp only [evalF]
      all_goals simp only [evalF, hs]
    | call f args =>
      obtain ⟨hargs, hreq⟩ := clean_call_inv h hrs
      have hrel := ihA fuel args hargs hag
      simp only [evalF]
      cases hfn : c.prog.fns[f]? with
      | none => rfl
      | some fn =>
        simp only
        cases hr : evalsF n c fuel real args <;> cases hp : evalsF n c fuel ph args <;>
          rw [hr, hp] at hrel
        · cases hrel; rfl
        · exact hrel.elim
        · exact hrel.elim
        · rename_i vs ws
          have hbody : ∀ fuel', evalF n c fuel' (Env.ofArgs vs fn.locals.length) fn.body =
              evalF n c fuel' (Env.ofArgs ws fn.locals.length) fn.body := by
            intro fuel'
            by_cases hany : (args.map (argSt sh)).any id = true
            · obtain ⟨fn', rs₁, m₁, hf₁, hc₁, hs₁⟩ := hS f _ (hreq hany)
              rw [hfn] at hf₁
              cases hf₁
              exact ihE fuel' ⟨m₁, rs₁, hc₁, hs₁⟩ (ofArgs_ag hrel _)
            · rw [hrel.eq hany]
          simp only [bind, Except.bind, hbody, hrel.1, hrel.2.1]
    | ite a b d =>
      simp only [cleanE] at h
      simp only [evalF, sub h hrs a (by simp) hag, sub h hrs b (by simp) hag,
        sub h hrs d (by simp) hag]
    | match_ s arms =>
      simp only [cleanE] at h
      obtain ⟨hf, h⟩ := of_ite_none h
      have hfresh : ∀ a ∈ arms, ∀ l ∈ patBinds a.1, sh.get l = .data := fun a ha l hl => by
        simpa using List.all_eq_true.1 hf l (List.mem_flatMap.2 ⟨a, ha, hl⟩)
      simp only [evalF, sub h hrs s (by simp) hag]
      refine bind_congr_right _ fun v => ?_
      rcases findArm_ag v arms hfresh hag with ⟨h₁, h₂⟩ | ⟨r, p, b, h₁, h₂, h₃, h₄⟩
      · simp only [h₁, h₂]
      · simp only [h₁, h₂]
        exact sub h hrs b (List.mem_cons_of_mem _ h₄) h₃
    | let_ l v b =>
      simp only [cleanE] at h
      obtain ⟨hf, h⟩ := of_ite_none h
      have hl : sh.get l = .data := by simpa using hf
      simp only [evalF, sub h hrs v (by simp) hag]
      exact bind_congr_right _ fun x => sub h hrs b (by simp) (hag.put hl x)
    | struct t es => simp only [cleanE] at h; simp only [evalF, subs h hrs]
    | ctor t i es => simp only [cleanE] at h; simp only [evalF, subs h hrs]
    | tuple es => simp only [cleanE] at h; simp only [evalF, subs h hrs]
    | set es => simp only [cleanE] at h; simp only [evalF, subs h hrs]
    | seq es => simp only [cleanE] at h; simp only [evalF, subs h hrs]
    | enabled a es => simp only [cleanE] at h; simp only [evalF, subs h hrs]
    | map es =>
      simp only [cleanE] at h
      simp only [evalF]
      refine bind_congr_left _ (forIn_congr_mem _ (fun x hx out => ?_) _)
      have hk := sub h hrs x.1 (List.mem_flatMap.2 ⟨x, hx, by simp⟩) hag
      have hv := sub h hrs x.2 (List.mem_flatMap.2 ⟨x, hx, by simp⟩) hag
      simp only [hk, hv]
    | update b ups =>
      simp only [cleanE] at h
      simp only [evalF, sub h hrs b (by simp) hag]
      refine bind_congr_right _ fun cur => bind_congr_left _ (forIn_congr_mem _ (fun x hx s => ?_) _)
      have hv := sub h hrs x.2 (List.mem_cons_of_mem _
        (List.mem_append_right _ (List.mem_map.2 ⟨x, hx, rfl⟩))) hag
      rw [hv]
      refine bind_congr_left _ (mapM_congr_mem _ fun st hst => ?_)
      cases st with
      | field i => rfl
      | component i => rfl
      | index k =>
        have hk := sub h hrs k (List.mem_cons_of_mem _ (List.mem_append_left _
          (List.mem_flatMap.2 ⟨x, hx, List.mem_filterMap.2 ⟨.index k, hst, rfl⟩⟩))) hag
        simp only [hk]
    | quant ex bs body =>
      simp only [cleanE] at h
      obtain ⟨hB, rs', hb, hrs'⟩ :=
        binders_inv _ (fun b => by obtain ⟨_, d⟩ := b; cases d <;> rfl) h hrs
      simp only [evalF, ihQ fuel ex hB ⟨m, rs', hb, hrs'⟩ hag]
    | choose l d body =>
      simp only [cleanE] at h
      obtain ⟨hl, hd, rs', hb, hrs'⟩ := binder_inv (cf := cf) (m := m) (d :=
        d) (by cases d <;> rfl) h hrs
      have hbody : ∀ x, evalF n c fuel (real.put l x) body = evalF n c fuel (ph.put l x) body :=
        fun x => ihE fuel ⟨m, rs', hb, hrs'⟩ (hag.put hl x)
      simp only [evalF, ihD fuel hd hag, hbody]
    | mapOf l d body =>
      simp only [cleanE] at h
      obtain ⟨hl, hd, rs', hb, hrs'⟩ := binder_inv (cf := cf) (m := m) (d :=
        d) (by cases d <;> rfl) h hrs
      have hbody : ∀ x, evalF n c fuel (real.put l x) body = evalF n c fuel (ph.put l x) body :=
        fun x => ihE fuel ⟨m, rs', hb, hrs'⟩ (hag.put hl x)
      simp only [evalF, ihD fuel hd hag, hbody]
    | sumOf bs body =>
      simp only [cleanE] at h
      obtain ⟨hB, rs', hb, hrs'⟩ :=
        binders_inv _ (fun b => by obtain ⟨_, d⟩ := b; cases d <;> rfl) h hrs
      simp only [evalF]
      refine bind_congr_left _ (ihC fuel hB (fun r p hrp => ?_) hag)
      simp only [ihE fuel ⟨m, rs', hb, hrs'⟩ hrp]
    | setOf bs filter body =>
      cases filter with
      | none =>
        simp only [cleanE] at h
        obtain ⟨hB, rs', hb, hrs'⟩ :=
          binders_inv _ (fun b => by obtain ⟨_, d⟩ := b; cases d <;> rfl) h hrs
        simp only [evalF]
        refine bind_congr_left _ (ihC fuel hB (fun r p hrp => ?_) hag)
        simp only [ihE fuel ⟨m, rs', hb, hrs'⟩ hrp]
      | some f =>
        simp only [cleanE] at h
        obtain ⟨hB, rs', hb, hrs'⟩ :=
          binders_inv _ (fun b => by obtain ⟨_, d⟩ := b; cases d <;> rfl) h hrs
        simp only [evalF]
        refine bind_congr_left _ (ihC fuel hB (fun r p hrp => ?_) hag)
        simp only [sub hb hrs' f (by simp) hrp, sub hb hrs' body (by simp) hrp]
    | seqOf bs filter body =>
      cases filter with
      | none =>
        simp only [cleanE] at h
        obtain ⟨hB, rs', hb, hrs'⟩ :=
          binders_inv _ (fun b => by obtain ⟨_, d⟩ := b; cases d <;> rfl) h hrs
        simp only [evalF]
        refine bind_congr_left _ (ihC fuel hB (fun r p hrp => ?_) hag)
        simp only [ihE fuel ⟨m, rs', hb, hrs'⟩ hrp]
      | some f =>
        simp only [cleanE] at h
        obtain ⟨hB, rs', hb, hrs'⟩ :=
          binders_inv _ (fun b => by obtain ⟨_, d⟩ := b; cases d <;> rfl) h hrs
        simp only [evalF]
        refine bind_congr_left _ (ihC fuel hB (fun r p hrp => ?_) hag)
        simp only [sub hb hrs' f (by simp) hrp, sub hb hrs' body (by simp) hrp]
  · intro fuel sh real ph es hc hag
    rw [evalsF, evalsF]
    exact mapM_congr_mem _ fun e he => ihE fuel (hc e he) hag
  · intro fuel sh real ph as hc hag
    rw [evalsF, evalsF]
    refine mapM_rel as fun a ha => ?_
    cases hst : argSt sh a
    · have := ihE fuel ((hc a ha).resolve_left (by simp [hst])) hag
      rw [this]
      cases evalF n c fuel ph a <;> exact rfl
    · obtain ⟨k, ty⟩ := a
      cases k <;> try cases hst
      rename_i l
      have := evalF_local_rel c hag n fuel l ty
      have hs : (sh.get l).isSt = true := hst
      cases hsh : sh.get l with
      | st x => rw [hsh] at this; exact this
      | data => rw [hsh] at hs; cases hs
      | _ => rw [hsh] at hs; cases hs
  · intro fuel sh real ph d hc hag
    obtain ⟨m, rs, h, hrs⟩ := hc
    cases d with
    | type t => rw [domainF, domainF]
    | set e => rw [domainF, domainF, ihE fuel ⟨m, rs, h, hrs⟩ hag]
    | seq e => rw [domainF, domainF, ihE fuel ⟨m, rs, h, hrs⟩ hag]
  · intro fuel sh real ph ex bs body hB hc hag
    cases bs with
    | nil => rw [quantF, quantF, ihE fuel hc hag]
    | cons b rest =>
      obtain ⟨l, d⟩ := b
      obtain ⟨hl, hd⟩ := hB (l, d) (by simp)
      have hq : ∀ x, quantF n c fuel (real.put l x) ex rest body =
          quantF n c fuel (ph.put l x) ex rest body := fun x =>
        ihQ fuel ex (fun b hb => hB b (List.mem_cons_of_mem _ hb)) hc (hag.put hl x)
      rw [quantF, quantF, ihD fuel hd hag]
      simp only [hq]
  · intro fuel sh real ph bs f f' hB hf hag
    cases bs with
    | nil => rw [combosF, combosF]; exact hf _ _ hag
    | cons b rest =>
      obtain ⟨l, d⟩ := b
      obtain ⟨hl, hd⟩ := hB (l, d) (by simp)
      have hq : ∀ x, combosF n c fuel (real.put l x) rest f =
          combosF n c fuel (ph.put l x) rest f' := fun x =>
        ihC fuel (fun b hb => hB b (List.mem_cons_of_mem _ hb)) hf (hag.put hl x)
      rw [combosF, combosF, ihD fuel hd hag]
      simp only [hq]

/-- The agreement at every budget, by induction on it. -/
theorem cleanAt (c : Ctx) (cf : List Nat) (S : List FnReq) (hS : FnsOK c.prog cf S) :
    ∀ n, CleanAt c cf S n
  | 0 => cleanAt_zero c cf S
  | n + 1 => cleanAt_succ hS (cleanAt c cf S hS n)

/-- **A clean expression has one value in environments that agree up to handlers.** -/
theorem evalF_clean (c : Ctx) (cf : List Nat) (S : List FnReq) (hS : FnsOK c.prog cf S) :
    ∀ (n fuel : Nat) {sh : Shapes} {real ph : SpockIR.Env} {e : Expr},
      Clean cf S sh e → AgE cf sh real ph → evalF n c fuel real e = evalF n c fuel ph e :=
  fun n fuel => (cleanAt c cf S hS n).eval fuel

/-- Clean expressions have the same values, as a list. -/
theorem evalsF_clean (c : Ctx) (cf : List Nat) (S : List FnReq) (hS : FnsOK c.prog cf S) :
    ∀ (n fuel : Nat) {sh : Shapes} {real ph : SpockIR.Env} {es : List Expr},
      (∀ e ∈ es, Clean cf S sh e) → AgE cf sh real ph →
      evalsF n c fuel real es = evalsF n c fuel ph es :=
  fun n fuel => (cleanAt c cf S hS n).evals fuel

/-- A clean domain ranges over the same values. -/
theorem domainF_clean (c : Ctx) (cf : List Nat) (S : List FnReq) (hS : FnsOK c.prog cf S) :
    ∀ (n fuel : Nat) {sh : Shapes} {real ph : SpockIR.Env} {d : Domain},
      CleanD cf S sh d → AgE cf sh real ph → domainF n c fuel real d = domainF n c fuel ph d :=
  fun n fuel => (cleanAt c cf S hS n).domain fuel

end Discipline
