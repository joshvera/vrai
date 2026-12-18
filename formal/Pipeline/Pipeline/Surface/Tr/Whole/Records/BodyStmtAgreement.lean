import Pipeline.Surface.Tr.Whole.Records.BodyStmtPrefix

/-! F0019, #440. Derive the lookup equations used by the guard
induction from checker data at each visited constructor site. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Guard
open _root_.Surface TypedTLA
open _root_.Surface.Check (St M)
open Front (CTy)

variable {a : Cx} {b m : St} {n d : Nat} {q : Pattern} {t : CTy}
  {p : _root_.Surface.Path} {qs : List (Pattern × CTy)}

/-- The checker selects the payload before recursing. Use its fields
and the post-resolution state even if the owner is an alias. -/
def WithFields (d : Nat) (b : St) (p : _root_.Surface.Path) (t : CTy)
    (children : St → List Check.Field → Prop) : Prop :=
  ∀ {i m cs u}, (Check.resolveCtorAt d p (some t)).run b = .ok (some (t,i),m) →
    (Check.variantCtors t).run m = .ok (cs,u) → children u ((cs.getD [])[i]!).fields

/-- Only checker tables at actual probes. Tuple traversal and siblings
use the same states, types and source order as patternAt. -/
def Prefixes (a : Cx) : Nat → St → Pattern → CTy → Prop
  | 0, _, _, _ => True
  | d+1, b, .mk kind _, t =>
    match kind with
    | .path path => Prefix a d b path t
    | .tuple ps => ∀ cs, t = .tuple cs → Each d (Prefixes a d) b (ps.zip cs)
    | .positional path ps => Prefix a d b path t ∧ WithFields d b path t fun u fs =>
      Each d (Prefixes a d) u (ps.zip (fs.map (·.ty)))
    | .named path xs _ => variants a.st t ≠ none →
      (Check.structFields t).run b = .ok (none,b) ∧
      Prefix a d b path t ∧ WithFields d b path t fun u fs =>
      Each d (Prefixes a d) u (namedSites fs xs)
    | _ => True

theorem namedVariant {fs} (hit : BodyLimits.constructorFields a t p = some fs) :
    variants a.st t ≠ none := by
  intro empty
  unfold BodyLimits.constructorFields at hit
  cases h : a.lookupCtor t p with
  | none => rw [h] at hit; contradiction
  | some row =>
    obtain ⟨i,name,fields⟩ := row
    obtain ⟨_,ok,_⟩ := lookupIndex h
    rw [ctorInfo,empty] at ok
    contradiction

private theorem siblings
    (ih : ∀ {b n q t}, n < d → BodyLimits.pattern a false n t q = .ok () →
      Prefixes a d b q t → Lookups a d b q t)
    (room : n ≤ d) (scan : FieldBudget a n qs) (facts : Each d (Prefixes a d) b qs) :
    Each d (Lookups a d) b qs := by
  induction qs generalizing n b with
  | nil => trivial
  | cons q qs tail =>
    obtain ⟨p,t⟩ := q
    cases n with
    | zero => exact False.elim (Nat.not_lt_zero _ scan.1)
    | succ n =>
      rw [Each] at facts ⊢
      exact ⟨ih room scan.cons.1 facts.1,fun pat m run =>
        tail (by omega) scan.cons.2 (facts.2 pat m run)⟩

/-- At a missed bare name, the checker catches resolution errors.
The scan and the extra checker depth exclude a spurious miss from
exhausting the resolver at that site. -/
theorem Prefixes.lookups (unit : a.unit < a.st.units.size) (clear : a.st.opaqueTys = [])
    (room : n < d) (scan : BodyLimits.pattern a false n t q = .ok ())
    (facts : Prefixes a d b q t) : Lookups a d b q t := by
  induction d generalizing n b q t with
  | zero => omega
  | succ d ih =>
    obtain ⟨k,s⟩ := q
    cases n with
    | zero => rw [BodyLimits.pattern.eq_def] at scan; contradiction
    | succ n =>
      cases k <;> rw [Prefixes.eq_def] at facts
      all_goals try solve | rw [Lookups.eq_def]; exact True.intro
      case path path =>
        cases d with
        | zero => omega
        | succ d => exact Prefix.path facts unit clear
      case tuple ps =>
        rw [Lookups.eq_def]
        intro cs eq
        subst t
        rw [BodyLimits.pattern.eq_def] at scan
        have budget := fieldBudget (a := a) (s := s) (n := n) (cost := 1) (qs := ps.zip cs) scan
        exact siblings @ih (by omega) budget (facts cs rfl)
      case positional path ps =>
        rw [Lookups.eq_def]
        intro i m cs u hit rows
        obtain ⟨lex,table⟩ := facts.1.table unit clear hit rows
        refine ⟨lex,table,?_⟩
        rw [BodyLimits.pattern.eq_def] at scan
        simp only [table.1] at scan
        exact siblings @ih (n := n+1-2) (by omega)
          (fieldBudget (s := s) (n := n) (cost := 2) scan) (facts.2 hit rows)
      case named path xs other =>
        have tagged : variants a.st t ≠ none := by
          rw [BodyLimits.pattern.eq_def] at scan
          cases h : BodyLimits.constructorFields a t path with
          | some fs => exact namedVariant h
          | none => simp only [h,Bool.false_eq_true,↓reduceIte] at scan; contradiction
        obtain ⟨noStruct,facts⟩ := facts tagged
        rw [Lookups.eq_def]
        refine ⟨noStruct,?_⟩
        intro i m cs u hit rows
        obtain ⟨lex,table⟩ := facts.1.table unit clear hit rows
        refine ⟨lex,table,?_⟩
        rw [BodyLimits.pattern.eq_def] at scan
        simp only [table.1] at scan
        exact siblings @ih (n := n+1-2) (by omega)
          (fieldBudget (s := s) (n := n) (cost := 2) scan) (facts.2 hit rows)

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt.Guard
