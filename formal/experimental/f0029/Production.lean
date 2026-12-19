import Producer

namespace F0029.Raw
open Surface Slice

theorem needs_iff : needs a = true ↔ Contextual a := by
  constructor
  · induction a using needs.induct with
    | case1 => exact fun _ => .nil
    | case2 _ _ _ ih => exact fun h => .block (ih h)
    | case3 _ _ _ _ _ ha hb =>
      intro h
      obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp h
      exact .both (ha l) (hb r)
    | case4 => intro h; simp [needs, *] at h
  · intro src
    induction src with
    | nil => rfl
    | block _ ih => exact ih
    | both _ _ ha hb => exact Bool.and_eq_true_iff.mpr ⟨ha, hb⟩

theorem delayed_iff : delayed w a = true ↔ Deferred w a := by
  simp [delayed, Deferred, needs_iff]

theorem Order.hints (o : Order w a u v wa wb) : Hints w a u v wa wb := by
  cases o with
  | first h => exact .first (fun src => by rw [delayed_iff.mpr src] at h; contradiction)
  | later h => exact .later (delayed_iff.mp h)

theorem Checked.origin (c : Checked Γ w e t) : Reads Γ w e t c.plan.source := by
  induction c with
  | int _ ok => exact .int ok
  | nat _ ok => exact .nat ok
  | neg _ ok lo hi => exact .neg ok lo hi
  | negZero => exact .negZero
  | bool _ ok => exact .bool ok
  | localVar _ _ hit ok => exact .localVar hit ok
  | narrow _ hit => exact .narrow hit
  | nil => exact .nil
  | one _ ok => exact .one ok
  | block _ ih => exact .block ih
  | bind _ _ _ ha hb => exact .bind ha hb
  | same _ _ _ o hg ha hb => exact .fork hg ha hb o.hints .same
  | left _ _ _ o hg ha hb => exact .fork hg ha hb o.hints .left
  | right _ _ _ o hg ha hb => exact .fork hg ha hb o.hints .right

theorem locals_put (Γ : Env) (x : String) (k : Scalar) :
    locals (put Γ x k) = put (locals Γ) x k.kind := by
  funext y
  by_cases same : y = x <;> simp [locals, put, same]

theorem Checked.scoped (c : Checked Γ w e t) : c.plan.Scoped (locals Γ) := by
  induction c with
  | int | nat | neg | negZero | bool | nil | one => trivial
  | localVar _ _ hit _ => simp [plan, Plan.Scoped, locals, hit]
  | narrow _ hit =>
    simp [plan, Plan.Scoped, locals, hit, Scalar.kind]
  | block _ ih => exact ih
  | bind _ _ _ ha hb =>
    rw [locals_put] at hb
    exact ⟨ha, hb⟩
  | same _ _ _ _ hg ha hb | left _ _ _ _ hg ha hb | right _ _ _ _ hg ha hb =>
    exact ⟨hg, ha, hb⟩

/-- The same independent source interpretation is obtained for all
sufficiently large counters. It is never supplied to the checker. -/
def Produced (n : Nat) (Γ : Env) (w : Option Ty) (e : Expr) (t : Ty) (i : Input t.shape) :=
  ∃ c : Checked Γ w e t, produce n Γ w e = some ⟨t, c⟩ ∧ c.plan.source = i

theorem arms_exact (c : Checked Γ (some (.scalar .bool)) g (.scalar .bool))
    (l : Checked Γ wa a u) (r : Checked Γ wb b v) (o : Order w a u v wa wb)
    (ha : produce n Γ wa a = some ⟨u,l⟩) (hb : produce n Γ wb b = some ⟨v,r⟩) :
    arms w a b p s c (produce n Γ) = combine p s c l r o := by
  cases o <;> rename_i h <;> unfold arms <;> split <;> rename_i hh
  all_goals first | exact absurd (h.symm.trans hh) (by decide) | simp [ha,hb]

/-- Reproduce every derivation exactly, including the check order. This
keeps checker success out of the model's expression evidence. -/
theorem Checked.reproduce (c : Checked Γ w e t) :
    ∀ n ≥ depth e, produce n Γ w e = some ⟨t,c⟩ := by
  induction c with
  | int _ ok | bool _ ok | one _ ok =>
    rintro (_|n) hn
    · cases hn
    rw [produce]; unfold step; simp [ok]
  | nat _ ok =>
    rintro (_|n) hn
    · cases hn
    rw [produce]; unfold step; simp [Fits, ok]
  | neg _ ok lo hi =>
    rintro (_|n) hn
    · cases hn
    rw [produce]; unfold step; dsimp only; rw [dite_eq_left (And.intro ok (And.intro lo hi))]
  | negZero | nil =>
    rintro (_|n) hn
    · cases hn
    rfl
  | localVar _ _ hit ok | narrow _ hit =>
    rintro (_|n) hn
    · cases hn
    rw [produce]
    unfold step path
    dsimp only
    rw [lookup]
    split
    · rename_i miss
      rw [hit] at miss
      contradiction
    · rename_i found
      cases Option.some.inj (found.symm.trans hit)
      first | rfl | rw [dite_eq_left ok]; rfl
  | block _ ih =>
    rintro (_|n) hn
    · cases hn
    rw [produce]; unfold step; simp [ih n (Nat.le_of_succ_le_succ hn)]
  | bind _ _ _ ia ib =>
    rintro (_|n) hn
    · cases hn
    have h := Nat.max_le.mp (Nat.le_of_succ_le_succ hn)
    rw [produce]; unfold step binding; simp [ia n h.1, ib n h.2]
  | same g a b o ig ia ib | left g a b o ig ia ib | right g a b o ig ia ib =>
    rintro (_|n) hn
    · cases hn
    have h := Nat.max_le.mp (Nat.le_of_succ_le_succ hn)
    have k := Nat.max_le.mp h.2
    rw [produce]
    unfold step branch
    simp [ig n h.1, arms_exact g a b o (ia n k.1) (ib n k.2), combine]
    rfl

theorem Hints.order (h : Hints w a u v wa wb) : Nonempty (Order w a u v wa wb) := by
  cases h with
  | first src => exact ⟨.first (Bool.eq_false_iff.mpr (mt delayed_iff.mp src))⟩
  | later src => exact ⟨.later (delayed_iff.mpr src)⟩

theorem Reads.witness (h : Reads Γ w e t i) :
    ∃ c : Checked Γ w e t, c.plan.source = i := by
  induction h with
  | int ok => exact ⟨.int _ ok,rfl⟩
  | nat ok => exact ⟨.nat _ ok,rfl⟩
  | neg ok lo hi => exact ⟨.neg _ ok lo hi,rfl⟩
  | negZero => exact ⟨.negZero,rfl⟩
  | bool ok => exact ⟨.bool _ ok,rfl⟩
  | localVar hit ok => exact ⟨.localVar _ _ hit ok,rfl⟩
  | narrow hit => exact ⟨.narrow _ hit,rfl⟩
  | nil => exact ⟨.nil,rfl⟩
  | one ok => exact ⟨.one _ ok,rfl⟩
  | block _ ih =>
    obtain ⟨a,rfl⟩ := ih
    exact ⟨.block a,rfl⟩
  | bind _ _ ia ib =>
    obtain ⟨a,rfl⟩ := ia
    obtain ⟨b,rfl⟩ := ib
    exact ⟨.bind _ a b,rfl⟩
  | fork _ _ _ hints z ig ia ib =>
    obtain ⟨c,rfl⟩ := ig
    obtain ⟨a,rfl⟩ := ia
    obtain ⟨b,rfl⟩ := ib
    obtain ⟨o⟩ := hints.order
    cases z with
    | same => exact ⟨.same c a b o,rfl⟩
    | left => exact ⟨.left c a b o,rfl⟩
    | right => exact ⟨.right c a b o,rfl⟩

theorem arms_complete (c : Checked Γ (some (.scalar .bool)) g (.scalar .bool))
    (ha : Produced n Γ wa a u i) (hb : Produced n Γ wb b v j)
    (o : Hints w a u v wa wb) (z : Join u v t i j l r) (p s : Span) :
    ∃ d : Checked Γ w (branch g a b p s) t,
      arms w a b p s c (produce n Γ) = some ⟨t, d⟩ ∧
      d.plan.source = .branch c.plan.source l r := by
  obtain ⟨ca, ea, rfl⟩ := ha
  obtain ⟨cb, eb, rfl⟩ := hb
  obtain ⟨order⟩ := o.order
  rw [arms_exact c ca cb order ea eb]
  cases z with
  | same => exact ⟨.same c ca cb order,by simp [combine],rfl⟩
  | left => exact ⟨.left c ca cb order,rfl,rfl⟩
  | right => exact ⟨.right c ca cb order,rfl,rfl⟩

theorem Reads.complete (h : Reads Γ w e t i) :
    ∀ n ≥ depth e, Produced n Γ w e t i := by
  obtain ⟨c,rfl⟩ := h.witness
  exact fun n hn => ⟨c,c.reproduce n hn,rfl⟩

/-- Success at the structural bound iff a source derivation exists, with
the same type and interpretation (including all narrowing sites). -/
theorem produce_iff : Produced (depth e) Γ w e t i ↔ Reads Γ w e t i := by
  constructor
  · rintro ⟨c, _, rfl⟩
    exact c.origin
  · exact fun h => h.complete _ (Nat.le_refl _)

theorem Reads.unique (a : Reads Γ w e t i) (b : Reads Γ w e u j) :
    (⟨t, i⟩ : Σ k : Ty, Input k.shape) = ⟨u, j⟩ := by
  obtain ⟨ca, ha, rfl⟩ := produce_iff.mpr a
  obtain ⟨cb, hb, rfl⟩ := produce_iff.mpr b
  cases Option.some.inj (ha.symm.trans hb)
  rfl

theorem compile_iff : (∃ code, compile Γ w e = some (t, code)) ↔ ∃ i, Reads Γ w e t i := by
  constructor
  · rintro ⟨code, ok⟩
    cases h : produce (depth e) Γ w e with
    | none => simp [compile, h] at ok
    | some checked =>
      obtain ⟨u, c⟩ := checked
      obtain ⟨rfl, rfl⟩ := (show u = t ∧ lower c = code by simpa [compile, h] using ok)
      exact ⟨_, c.origin⟩
  · rintro ⟨i, src⟩
    obtain ⟨c, run, _⟩ := produce_iff.mpr src
    exact ⟨lower c, by simp [compile, run]⟩

/-- Neither the client nor the lowering path checks source equality or
supplies lexical scope agreement. Includes an actual source witness and
both directions for observations, including a fault. -/
theorem compiled (ok : compile Γ w e = some (t, code)) :
    (∃ i, Reads Γ w e t i) ∧
    TypedTLA.HasType (liftScope layout (locals Γ)) code (coreType t.shape) ∧
    ∀ ρ result,
      TypedTLA.evalM cfg TypedTLA.FnEnv.empty (liftScope encode ρ) code = result ↔
      ∃ r, Observes Γ w e t ρ r ∧ outcome t.shape r = result := by
  cases h : produce (depth e) Γ w e with
  | none => simp [compile, h] at ok
  | some checked =>
    obtain ⟨u, c⟩ := checked
    obtain ⟨rfl, rfl⟩ := (show u = t ∧ lower c = code by simpa [compile, h] using ok)
    refine ⟨⟨_, c.origin⟩, c.plan.typed c.scoped, ?_⟩
    intro ρ result
    rw [lower, c.plan.preserves]
    constructor
    · exact fun eq => ⟨_, ⟨_, c.origin, rfl⟩, eq⟩
    · rintro ⟨_, ⟨i, src, rfl⟩, eq⟩
      have hi := (Sigma.mk.inj (src.unique c.origin)).2
      cases eq_of_heq hi
      exact eq

end F0029.Raw
