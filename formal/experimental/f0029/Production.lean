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

theorem arms_complete (c : Checked Γ (some (.scalar .bool)) g (.scalar .bool))
    (ha : Produced n Γ wa a u i) (hb : Produced n Γ wb b v j)
    (o : Hints w a u v wa wb) (z : Join u v t i j l r) (p s : Span) :
    ∃ d : Checked Γ w (branch g a b p s) t,
      arms w a b p s c (produce n Γ) = some ⟨t, d⟩ ∧
      d.plan.source = .branch c.plan.source l r := by
  obtain ⟨ca, ea, rfl⟩ := ha
  obtain ⟨cb, eb, rfl⟩ := hb
  cases o with
  | first src =>
    have h := Bool.eq_false_iff.mpr (mt delayed_iff.mp src)
    unfold arms
    split
    · cases z with
      | same => exact ⟨.same c ca cb (.first h), by simp [ea, eb, combine], rfl⟩
      | left => exact ⟨.left c ca cb (.first h), by simp [ea, eb, combine], rfl⟩
      | right => exact ⟨.right c ca cb (.first h), by simp [ea, eb, combine], rfl⟩
    · rename_i bad
      rw [h] at bad
      contradiction
  | later src =>
    have h := delayed_iff.mpr src
    unfold arms
    split
    · rename_i bad
      rw [h] at bad
      contradiction
    · cases z with
      | same => exact ⟨.same c ca cb (.later h), by simp [ea, eb, combine], rfl⟩
      | left => exact ⟨.left c ca cb (.later h), by simp [ea, eb, combine], rfl⟩
      | right => exact ⟨.right c ca cb (.later h), by simp [ea, eb, combine], rfl⟩

theorem Reads.complete (h : Reads Γ w e t i) :
    ∀ n ≥ depth e, Produced n Γ w e t i := by
  induction h with
  | int ok =>
    rintro (_|n) hn
    · cases hn
    exact ⟨.int _ ok, by rw [produce]; unfold step; simp [ok], rfl⟩
  | nat ok =>
    rintro (_|n) hn
    · cases hn
    exact ⟨.nat _ ok, by rw [produce]; unfold step; simp [Fits, ok], rfl⟩
  | neg ok lo hi =>
    rintro (_|n) hn
    · cases hn
    exact ⟨.neg _ ok lo hi, by rw [produce]; unfold step; dsimp only; rw [dite_eq_left (And.intro ok (And.intro lo hi))], rfl⟩
  | negZero =>
    rintro (_|n) hn
    · cases hn
    exact ⟨.negZero, rfl, rfl⟩
  | bool ok =>
    rintro (_|n) hn
    · cases hn
    exact ⟨.bool _ ok, by rw [produce]; unfold step; simp [ok], rfl⟩
  | localVar hit ok =>
    rintro (_|n) hn
    · cases hn
    refine ⟨.localVar _ _ hit ok, ?_, rfl⟩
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
      rw [dite_eq_left ok]
      rfl
  | narrow hit =>
    rintro (_|n) hn
    · cases hn
    refine ⟨.narrow _ hit, ?_, rfl⟩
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
      rfl
  | nil =>
    rintro (_|n) hn
    · cases hn
    exact ⟨.nil, rfl, rfl⟩
  | one ok =>
    rintro (_|n) hn
    · cases hn
    exact ⟨.one _ ok, by rw [produce]; unfold step; simp [ok], rfl⟩
  | block _ ih =>
    rintro (_|n) hn
    · cases hn
    obtain ⟨a, ha, rfl⟩ := ih n (Nat.le_of_succ_le_succ hn)
    exact ⟨.block a, by rw [produce]; unfold step; simp [ha], rfl⟩
  | bind _ _ ia ib =>
    rintro (_|n) hn
    · cases hn
    have bounds := Nat.max_le.mp (Nat.le_of_succ_le_succ hn)
    obtain ⟨a, ha, rfl⟩ := ia n bounds.1
    obtain ⟨b, hb, rfl⟩ := ib n bounds.2
    exact ⟨.bind _ a b, by rw [produce]; unfold step binding; simp [ha, hb], rfl⟩
  | fork hg hl hr o z ig ia ib =>
    rename_i p s
    rintro (_|n) hn
    · cases hn
    have bounds := Nat.max_le.mp (Nat.le_of_succ_le_succ hn)
    have children := Nat.max_le.mp bounds.2
    obtain ⟨c, hc, rfl⟩ := ig n bounds.1
    obtain ⟨d, hd, eq⟩ := arms_complete c (ia n children.1) (ib n children.2) o z p s
    exact ⟨d, by rw [produce]; unfold step branch; simp [hc, hd]; rfl, eq⟩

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
