import Pipeline.Surface.Tr.Whole.Records.BodyStmtInputs
import Pipeline.Surface.Tr.Whole.Records.BodyStmtNat
import Pipeline.Surface.Tr.Whole.Records.BodyExprProjection
import Pipeline.Surface.Tr.Whole.Records.BodyExprPairs

/-! F0019, #440. The RHS of a checked let needs a value visit.
A Nat destination spends two further units on trDest and trAt.
Derive their work from the scan and the site's recorded type. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V)
open Front (lay layDepth)
open BodyLimits (RequestRoots Scanned AtTypeScan RhsScan)
open BodyLimits.Failure (expected expectedSucc immediate destination destinationRun)

variable {st b z u : St} {rs : RequestRoots st} {Φ : FnTyEnv} {Γ : TyEnv} {c : Cx}
  {d j : Nat} {e : SExpr} {w : Option Check.Ty} {t raw : Check.Ty} {v : V} {σ : Ty}

namespace Destination

theorem requirements (nat : mentionsNat t = true) (scan : RhsScan c j e (some t)) :
    AtTypeScan 1000 c (j-1) e ∧
    (natNested t = true → c.wantAtRec c.unit e.sp = none →
      ∀ a, c.tyAtRec c.unit e.sp = some a → BodyLimits.conversion c e.sp 64 a t = .ok ()) := by
  unfold RhsScan at scan
  simp only [nat,↓reduceIte] at scan
  have aux (a : BodyLimits.ScanCx) (ok : destination 1000 a j t e = .ok ()) :
      expected 1000 a (j-1) e = .ok () ∧
      (natNested t = true → a.wantAtRec a.unit e.sp = none →
        ∀ src, a.tyAtRec a.unit e.sp = some src →
        BodyLimits.conversion a e.sp 64 src t = .ok ()) := by
    rw [destinationRun] at ok
    constructor
    · split at ok
      · split at ok
        · exact (BodyLimits.splitRun ok).choose_spec.2
        exact ok
      exact ok
    · intro nested plain src read
      simp only [nested,plain,Option.isNone_none,Bool.and_self,↓reduceIte,
        BodyLimits.typed,read] at ok
      obtain ⟨⟨⟩,hit,_⟩ := BodyLimits.splitRun ok
      exact hit
  exact aux _ scan

private theorem notBits {s width} (nat : mentionsNat t = true)
    (run : (Check.exprAt d e (some t)).run b = .ok (v,u))
    (comp : Check.compatible (.bv s width) v.ty = true) : False := by
  have eq : Check.Ty.bv s width = v.ty := by
    rw [Check.compatible.eq_def] at comp
    split at comp
    · exact eq_of_beq (by assumption)
    · cases v.ty <;> contradiction
  obtain ⟨_,_,_,_,trace⟩ := BodyExpr.traceExpr run
  have same := trace.scalarExpected
  rw [← eq] at same
  cases t <;> first | contradiction | cases same

theorem valueScan (nat : mentionsNat t = true)
    (run : (Check.exprAt d e (some t)).run b = .ok (v,u)) (flag : b.record = true)
    (slot : TypeWrite.Survives c u e.sp) (scan : AtTypeScan 1000 (scanCx c) (j-1) e) :
    ∃ k, j = k+2 ∧ Scanned 1000 (scanCx c) k (.value e) := by
  obtain ⟨a,read,comp,_⟩ := TypeWrite.agreement run flag slot
  have plain : immediate (scanCx c) e = false := by
    have hit : BodyLimits.typed (scanCx c) e.sp = some a := read
    unfold immediate
    rw [hit]
    split <;> first | rfl | rename_i h _; cases h; exact False.elim (notBits nat run comp)
  cases j with
  | zero => contradiction
  | succ j =>
    cases j with
    | zero => contradiction
    | succ k =>
      unfold AtTypeScan at scan
      have reduce (cx : BodyLimits.ScanCx) (eq : cx.toCx = scanCx c)
          (ok : expected 1000 cx (k+1) e = .ok ()) :
          BodyLimits.Failure.visit 1000 cx k (.value e) = .ok () := by
        rw [expectedSucc,eq,plain] at ok
        exact ok
      exact ⟨k,rfl,reduce _ rfl scan⟩

/-- A destination mentioning Nat cannot take the special bit-vector
set branch of trAt. A singleton tuple inherits its element's layout. -/
theorem natLayout {st : St} {n : Nat} (nat : mentionsNat t = true)
    (layout : lay st n t = some σ) (sign : Signedness) (width : IntWidth) :
    σ ≠ .bv sign width ∧ σ ≠ .set (.bv sign width) := by
  induction n using Nat.strongRecOn generalizing t σ with
  | ind n ih =>
    cases n with
    | zero => contradiction
    | succ n =>
      cases t <;> try contradiction
      case nat => cases layout; exact ⟨nofun,nofun⟩
      case set a =>
        rw [lay] at layout
        cases hit : lay st n a with
        | none => rw [hit] at layout; contradiction
        | some τ =>
          rw [hit] at layout
          cases layout
          exact ⟨nofun,fun h => (ih n (by omega) (t := a) nat hit).1 (Ty.set.inj h)⟩
      case tuple ts =>
        cases ts with
        | nil => contradiction
        | cons a as =>
          cases n with
          | zero => contradiction
          | succ n =>
            rw [lay,Front.layAll] at layout
            cases hit : lay st n a with
            | none => rw [hit] at layout; contradiction
            | some τ =>
              rw [hit] at layout
              cases as with
              | nil =>
                have ha : mentionsNat a = true := by
                  simpa [mentionsNat,mentionsNatAny] using nat
                cases n with
                | zero => contradiction
                | succ n =>
                  cases layout
                  exact ih (n+1) (by omega) ha hit
              | cons b bs =>
                cases n with
                | zero => contradiction
                | succ n =>
                  rw [Front.layAll] at layout
                  simp only [Bind.bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at layout
                  obtain ⟨_,⟨_,_,_,⟨_,_,_,_,rfl⟩,rfl⟩,rfl⟩ := layout
                  exact ⟨nofun,nofun⟩
      all_goals
        rw [lay] at layout
        simp only [Bind.bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at layout
        first | obtain ⟨_,_,rfl⟩ := layout | obtain ⟨_,_,_,_,rfl⟩ := layout
        exact ⟨nofun,nofun⟩

theorem natReady (nat : mentionsNat t = true) (layout : lay c.st layDepth t = some σ)
    (value : ∃ a, tr j Φ Γ c e = .ok ⟨σ,a⟩) :
    ∃ a, trAt (j+1) Φ Γ c σ e = .ok a := by
  obtain ⟨a,run⟩ := value
  simp only [trAt.eq_def]
  split
  · exact False.elim ((natLayout nat layout _ _).1 rfl)
  · exact False.elim ((natLayout nat layout _ _).1 rfl)
  · exact False.elim ((natLayout nat layout _ _).2 rfl)
  · simp [run,STm.at,Tm.at?,Tm.cast,Bind.bind,Except.bind,pure,Except.pure]

/-- The checker may have recorded the coercion at the expression.
Only a missing want slot asks the let wrapper to rebuild the check. -/
theorem finish (nat : mentionsNat t = true)
    (layout : lay c.st layDepth t = some σ) (read : c.tyAtRec c.unit e.sp = some raw)
    (conversion : natNested t = true → c.wantAtRec c.unit e.sp = none →
      BodyLimits.conversion (scanCx c) e.sp 64 raw t = .ok ())
    (ready : ∃ a, trAt (j+1) Φ Γ c σ e = .ok a) : RhsTerm Φ Γ c (j+2) e σ (some t) := by
  rw [RhsTerm]
  obtain ⟨a,term⟩ := ready
  by_cases nested : natNested t = true
  · rw [ite_eq_left nested]
    refine ⟨by rw [Cx.lay,layout]; rfl,?_⟩
    rw [trDest]
    cases want : c.wantAtRec c.unit e.sp with
    | some => simp only [term,Option.isSome_some,↓reduceIte]; exact ⟨_,rfl⟩
    | none =>
      obtain ⟨b,ok⟩ := natMeetTerm (cx := c) (conversion nested want) layout a
      simp only [Option.isSome_none,Bool.false_eq_true,↓reduceIte,nested,read,term,
        Bind.bind,Except.bind,ok,Tm.at?]
      exact ⟨_,rfl⟩
  · have eq : t = .nat := by
      by_cases h : t = .nat
      · exact h
      · exact False.elim (nested (by simp [natNested,nat,h]))
    subst t
    have same : some Ty.int = some σ := layout
    cases same
    rw [ite_eq_right nested,ite_eq_left (by simp)]
    refine ⟨rfl,?_⟩
    obtain ⟨b,ok⟩ := toNatTerm (c.temp "n") a
    rw [trDest]
    cases want : c.wantAtRec c.unit e.sp <;>
      simp only [Option.isSome_none,Option.isSome_some,Bool.false_eq_true,↓reduceIte,nested,
        term,natDest,beq_self_eq_true,Bind.bind,Except.bind,pure,Except.pure,ok,
        Bool.not_true,Tm.at?] <;> exact ⟨_,rfl⟩

end Destination
/-- The actual value visit is two levels below a Nat destination. -/
def rhsFuel (j : Nat) (w : Option Check.Ty) : Nat :=
  if w.any mentionsNat then j-2 else j

theorem rhsChecked (run : (Check.exprAt d e w).run z = .ok (v,u)) (flag : z.record = true)
    (slot : TypeWrite.Survives c u e.sp) (seen : RhsScan (scanCx c) j e w) :
    Scanned 1000 (scanCx c) (rhsFuel j w) (.value e) ∧
    ∃ σ, lay c.st layDepth v.ty = some σ ∧
      ((∃ a, tr (rhsFuel j w) Φ Γ c e = .ok ⟨σ,a⟩) → RhsTerm Φ Γ c j e σ w) := by
  cases w with
  | none =>
    have scan : Scanned 1000 (scanCx c) j (.value e) := seen
    obtain ⟨σ,layout⟩ := checkedLayout run flag slot (scannedSite scan)
    exact ⟨scan,σ,layout,fun value => value⟩
  | some t =>
    cases nat : mentionsNat t with
    | false =>
      unfold RhsScan at seen
      simp only [nat,Bool.false_eq_true,↓reduceIte] at seen
      have scan : Scanned 1000 (scanCx c) j (.value e) := seen
      obtain ⟨σ,layout⟩ := checkedLayout run flag slot (scannedSite scan)
      have ne : t ≠ .nat := by rintro rfl; contradiction
      simp only [rhsFuel,Option.any,nat,RhsTerm,natNested,Bool.and_false,
        beq_eq_false_iff_ne.mpr ne,Bool.false_eq_true,↓reduceIte]
      exact ⟨scan,σ,layout,fun value => value⟩
    | true =>
      obtain ⟨atType,conv⟩ := Destination.requirements nat seen
      obtain ⟨k,rfl,scan⟩ := Destination.valueScan nat run flag slot atType
      obtain ⟨σ,layout⟩ := checkedLayout run flag slot (scannedSite scan)
      obtain ⟨raw,read,_⟩ := TypeWrite.agreement run flag slot
      obtain ⟨_,_,_,_,trace⟩ := BodyExpr.traceExpr run
      simp only [rhsFuel,Option.any,nat,↓reduceIte,Nat.add_sub_cancel]
      have target := trace.expectedLayout.symm.trans layout
      exact ⟨scan,σ,layout,fun value => Destination.finish nat target read
        (fun nested plain => conv nested plain _ read) (Destination.natReady nat target value)⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyStmt
