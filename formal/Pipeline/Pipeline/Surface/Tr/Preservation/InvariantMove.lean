import Pipeline.Surface.Tr.Preservation.MethodMove

/-! # Experimental #249, relocating the named scalar comparison

The signature and block stay fixed. Replace the receiver, field token,
projection, right operand and comparison sites of `safe`. The input
validity supplies the rest of the file walk, including the step.
-/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Cases.ScalarDemo.Sites
open _root_.Surface
open BlockAt (Surround MethodSites Outer)

structure Comparison where
  base : Span
  field : Nat
  projection : Span
  two : Span
  root : Span

namespace Comparison

def put (c : Comparison) (p : Surround) : Surround :=
  {p with
    base := c.base, field := c.field, projection := c.projection,
    two := c.two, comparison := c.root}

/-- The inner siblings may touch. The block must extend past the tail. -/
def Fits (c : Comparison) (b : Span) : Prop :=
  b.lo ≤ c.root.lo ∧ c.root.lo ≤ c.projection.lo ∧ c.projection.lo ≤ c.base.lo ∧
  c.base.lo < c.base.hi ∧ c.base.hi ≤ c.field ∧ c.field + 1 ≤ c.projection.hi ∧
  c.projection.hi ≤ c.two.lo ∧ c.two.lo < c.two.hi ∧ c.two.hi ≤ c.root.hi ∧ c.root.hi < b.hi

-- Expose the private ordered walk in Syntax.Placed by reduction.
private abbrev Walk := Nat → List (Option Span) → Option Nat

private structure Laws (w : Walk) : Prop where
  stop : ∀ n, w n [] = some n
  fail : ∀ n xs, w n (none :: xs) = none
  next : ∀ n p xs, w n (some p :: xs) =
    (do guard (n ≤ p.lo && p.lo < p.hi); w p.hi xs)

private def within (w : Walk) (s : Span) (xs : List (Option Span)) : Option Span := do
  guard (s.lo < s.hi)
  let n ← w s.lo xs
  guard (n ≤ s.hi)
  return s

private def nameAt (x : Ident) : Option Span := do
  guard (identifier x.text && x.span.hi == x.span.lo + x.text.utf8ByteSize)
  return x.span

private def tailAt (w : Walk) (c : Comparison) (b : Span) : Option Span := do
  let proj := within w c.projection [some c.base, nameAt (Witness.ident "n" c.field)]
  let t ← within w c.root [proj, some c.two]
  guard (t.hi < b.hi)
  within w b [some t]

private theorem field_eq (n : Nat) : nameAt (Witness.ident "n" n) = some ⟨n,n+1⟩ := by
  have ok : identifier "n" := by decide
  simp [nameAt,Witness.ident,ok,guard]
  decide

private theorem tail_eq {w} (h : Laws w) (c : Comparison) (b t : Span) :
    tailAt w c b = some t ↔ c.Fits b ∧ t = b := by
  unfold tailAt
  rw [field_eq]
  cases hp : within w c.projection [some c.base, some ⟨c.field,c.field+1⟩] with
  | none =>
    simp [within,h.fail,guard,failure]
    simp [within,h.next,h.stop,guard,Option.bind_eq_some_iff,failure] at hp
    unfold Fits
    intro fit
    specialize hp (by omega) (c.field+1) (by omega) (by omega) (by omega) rfl
    omega
  | some z =>
    simp [within,h.next,h.stop,guard,Option.bind_eq_some_iff,failure] at hp
    obtain ⟨_,_,_,_,rfl⟩ := hp
    simp [within,h.next,h.stop,guard,Option.bind_eq_some_iff,failure,Fits,and_assoc]
    by_cases eq : t = b
    · subst t; simp only [and_true]; omega
    · simp [eq, Ne.symm eq]

private theorem missing {w} (h : Laws w) (xs : List (Option Span)) (n : Nat) :
    w n (xs ++ [none]) = none := by
  induction xs generalizing n with
  | nil => exact h.fail _ _
  | cons x xs ih =>
    cases x with
    | none => exact h.fail _ _
    | some s => simp [h.next,ih]

private theorem replace {w} (h : Laws w) (s b : Span) (xs : List (Option Span))
    (c old : Comparison)
    (ok : within w s (xs ++ [tailAt w old b]) = some s) :
    within w s (xs ++ [tailAt w c b]) = some s ↔ Fits c b := by
  have block : within w s (xs ++ [some b]) = some s := by
    cases ht : tailAt w old b with
    | none => simp [ht,within,missing h] at ok
    | some t =>
      obtain ⟨_,rfl⟩ := (tail_eq h _ _ _).mp ht
      rwa [ht] at ok
  constructor
  · intro run
    cases ht : tailAt w c b with
    | none => simp [ht,within,missing h] at run
    | some t => exact ((tail_eq h _ _ _).mp ht).1
  · intro fit
    rwa [(tail_eq h c b b).mpr ⟨fit,rfl⟩]

-- Keep the empty parameter list between the receiver and return type.
private def sigParts (p : Surround) (w : Walk) :=
  let x := Witness.ident "safe" p.invariant.name
  let t := Witness.ident "Bool" p.invariant.result
  [nameAt x] ++ (Witness.receiver p.invariant.receiver).toList.map (some ·.span) ++ [] ++
    [within w t.span [do
      guard (![t].isEmpty)
      within w t.span [nameAt t]]]

private theorem placed (p : Surround) (c : Comparison) (old : Syntax.Placed p.safe.2) :
    Syntax.Placed (c.put p).safe.2 ↔ c.Fits p.invariant.block := by
  let prev : Comparison := ⟨p.base,p.field,p.projection,p.two,p.comparison⟩
  unfold Syntax.Placed at *
  with_unfolding_all change (within _ p.invariant.extent
    (sigParts p _ ++ [tailAt _ prev p.invariant.block]) = some p.invariant.extent) at old
  with_unfolding_all change (within _ p.invariant.extent
    (sigParts p _ ++ [tailAt _ c p.invariant.block]) = some p.invariant.extent) ↔ _
  refine replace ?_ _ _ _ c prev old
  exact ⟨by intro; rfl',by intros; rfl',by intros; rfl'⟩

variable {a : Sites} {d : Outer} {o : Nat} {p : Surround} {m : MethodSites}
  {b : Span} {q : Int} {src : Source}

theorem placement (wf : wellFormed (a.atFile d o p m b q)) (c : Comparison) :
    wellFormed (a.atFile d o (c.put p) m b q) ↔ c.Fits p.invariant.block := by
  obtain ⟨i,s,l,r,f,order⟩ := MethodSites.file_checks.mp wf
  constructor
  · intro after
    exact (placed p c r).mp (MethodSites.file_checks.mp after).2.2.2.1
  · intro fit
    exact MethodSites.file_checks.mpr ⟨i,s,l,(placed p c r).mpr fit,f,order⟩

/-- No second selection, typing derivation or well-formedness premise. -/
theorem valid (v : Valid (a.atFile d o p m b q) d.selection.key src) (c : Comparison) :
    Valid (a.atFile d o (c.put p) m b q) d.selection.key (a.rebind (c.put p) m b q src) ↔
      c.Fits p.invariant.block :=
  (valid_rebind v _ _ _ _ _ _).trans (placement v.2.1 c)

/-- The same model, with the actual retained declarations at each site.
The reverse implication uses target validity. Raw checker refusal is separate. -/
theorem relocate (v : Valid (a.atFile d o p m b q) d.selection.key src) (c : Comparison) :
    let other := a.rebind (c.put p) m b q src
    (∃ u w, PreservedFile a d o p m b q src u ∧
      PreservedFile a d o (c.put p) m b q other w ∧ u.model.M = w.model.M ∧
      ∀ n, successors src (row "n" n) = successors other (row "n" n)) ↔
    c.Fits p.invariant.block := by
  constructor
  · rintro ⟨_,_,_,target,_⟩
    exact (valid v c).mp target.valid
  · intro fit
    exact relocate_rebind v ((placement v.2.1 c).mpr fit)

/-- Place self.n at x and its comparison literal at y. -/
def atBytes (x y : Nat) : Comparison :=
  ⟨⟨x,x+4⟩,x+5,⟨x,x+6⟩,⟨y,y+1⟩,⟨x,y+1⟩⟩

theorem window (x y : Nat) :
    (atBytes x y).Fits Surround.standard.invariant.block ↔
      298 ≤ x ∧ x + 6 ≤ y ∧ y ≤ 310 := by
  simp [Fits,atBytes,Surround.standard]
  omega

/-- The actual validity window, including both touching operands and
the one-byte gap required before the end of the block. -/
theorem atBytes_valid (x y : Nat) (q : Int) :
    (∃ s, Valid (original.atFile .standard 42 ((atBytes x y).put .standard)
      .standard ⟨112,233⟩ q) "demo" s) ↔
    (298 ≤ x ∧ x + 6 ≤ y ∧ y ≤ 310) ∧ i64 q = true := by
  have wf : wellFormed (original.atFile .standard 42 .standard .standard ⟨112,233⟩ q) :=
    (layouts q).2.2.1
  exact (valid_file _ _ _ _ _ _ _).trans (and_congr_left' ((placement wf _).trans (window x y)))

/-- One byte of overlap still permits the independent selection and
type walk. Only the structural test rules out this placement. -/
theorem overlap (q : Int) (fit : i64 q = true) :
    let g := original.atFile .standard 42 ((atBytes 301 306).put .standard) .standard ⟨112,233⟩ q
    (read g "demo").isSome ∧ bounded g "demo" = none := by
  obtain ⟨s,h⟩ := (valid_iff original q).mpr ⟨(layouts q).2.2.1,fit⟩
  have v : Valid (original.atFile .standard 42 .standard .standard ⟨112,233⟩ q) "demo" s := h
  intro g
  constructor
  · unfold g
    erw [read_methods original _ q .standard .standard 42 _ .standard _ .standard _ ⟨112,233⟩ _,v.1]
    rfl
  · cases hb : bounded g "demo" with
    | none => rfl
    | some t =>
      have bad := (atBytes_valid 301 306 q).mp ⟨t,bounded_iff.mp hb⟩
      exact absurd bad.1.2.1 (by decide)

def invariantSpan (s : Source) : Span :=
  match s.invariant.decl.body with
  | .mk _ (.mk _ r) _ => r

/-- Move the entire comparison one byte right, to the last possible
end. Observe the change on the selected source, before translation. -/
theorem shifted (q : Int) (fit : i64 q = true) :
    let p' := (atBytes 301 310).put .standard
    ∃ s u w, let other := original.rebind p' .standard ⟨112,233⟩ q s
             PreservedFile original .standard 42 .standard .standard ⟨112,233⟩ q s u ∧
             PreservedFile original .standard 42 p' .standard ⟨112,233⟩ q other w ∧
             invariantSpan s = ⟨300,310⟩ ∧ invariantSpan other = ⟨301,311⟩ ∧
             u.model.M = w.model.M ∧
             ∀ n, successors s (row "n" n) = successors other (row "n" n) := by
  obtain ⟨s,h⟩ := (valid_iff original q).mpr ⟨(layouts q).2.2.1,fit⟩
  have v : Valid (original.atFile .standard 42 .standard .standard ⟨112,233⟩ q) "demo" s := h
  obtain ⟨u,w,l,r,eq,raw⟩ := (relocate v (atBytes 301 310)).mpr ((window _ _).mpr (by decide))
  refine ⟨s,u,w,l,r,?_,rfl,eq,raw⟩
  unfold invariantSpan
  rw [(MethodSites.selection_file v).2.2.2.2.1]
  rfl

end Comparison
end Pipeline.Surface.Tr.Fragment.Preservation.Cases.ScalarDemo.Sites
