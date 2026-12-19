import Pipeline.Surface.Tr.Whole.Records.BodyExprCoverage
import Pipeline.Surface.Tr.Whole.Records.BodyRecordScanCases

/-! F0019, #440. Shared translation of flattened value conditionals.
Only the consumer knows how to project a guard and block from the
checker schedule. The scan and the translator keep different contexts. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
open _root_.Surface BodyLimits BodyStmt
variable {c : Cx} {n d : Nat} {s : Span}
open TypedTLA
open BodyLimits.Failure (visit expected charge)
open BodyLayout (valueBudget BranchChild)

namespace IfRows
variable {q : ScanCx} {Φ : FnTyEnv} {Γ : TyEnv} {σ : Ty}

/-- A destination replaces the inherited conversion marker. The
scanner retains its original declaration source in both cases. -/
def after (q : ScanCx) (c : Cx) (s : Span) : Cx :=
  if (q.toCx.wantAtRec q.unit s).isSome then {c with met := some (q.unit,s.lo,s.hi)} else c

abbrev Evidence := Cx → Nat → Nat → SExpr → List (SExpr × _root_.Surface.Block) → List Span → Prop

/-- Translate at the paid budget. An inherited marker can save a
step at this row, but does not give extra fuel to the next row. -/
theorem assemble {test ss x p no}
    (same : q.st = c.st ∧ q.unit = c.unit ∧ q.key = c.key)
    (site : BodyLimits.site q s = .ok ()) (room : charge q s < n)
    (read : NumericRead q.toCx s σ)
    (target : ∀ dst, q.toCx.wantAtRec q.unit s = some dst →
      Front.lay q.st Front.layDepth dst = some σ)
    (guard : ∃ t, trAt (valueBudget q n s) Φ Γ (after q c s) .bool test = .ok t)
    (body : ∃ t, trBlockAt (valueBudget q n s) Φ Γ (after q c s) σ ss x = .ok t)
    (tail : ∃ t, trAt (valueBudget q n s) Φ Γ (after q c s) σ no = .ok t) :
    ∃ t, trAt (n+1) Φ Γ c σ (.mk (.if_ test (.mk ss x p) (some no)) s) = .ok t := by
  have stored : c.tyAtRec c.unit s = q.toCx.tyAtRec q.unit s := by
    simp only [Cx.tyAtRec,same.1,same.2.1,same.2.2]
  have hit : c.wantAtRec c.unit s = q.toCx.wantAtRec q.unit s := by
    simp only [Cx.wantAtRec,same.1,same.2.1,same.2.2]
  have typed : c.tyAt s = .ok σ := by
    apply collectionRead
    unfold RecordedLayout
    rw [stored,← same.1]
    exact read
  obtain ⟨_,guard⟩ := guard
  obtain ⟨_,body⟩ := body
  obtain ⟨_,tail⟩ := tail
  have nonset : ¬ ∃ es, (_root_.Surface.Expr.mk (.if_ test (.mk ss x p) (some no)) s).k =
      .set es := by simp [Expr.k]
  cases want : q.toCx.wantAtRec q.unit s with
  | none =>
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    simp only [after,valueBudget,charge,want,Option.isSome_none,Bool.false_eq_true,
      ↓reduceIte,Nat.sub_zero] at guard body tail
    exact (readyOfValue nonset ⟨_,valueIf p s (hit.trans want) typed guard body tail⟩).2
  | some dst =>
    have cost : charge q s = 1 := by simp [charge,want]
    obtain ⟨j,rfl⟩ : ∃ j, n = j+2 := ⟨n-2,by omega⟩
    let u := {c with met := some (c.unit,s.lo,s.hi)}
    have marker : after q c s = u := by rw [after,want]; simp [u,same.2.1]
    simp only [show valueBudget q (j+2) s = j by rw [valueBudget,cost]; omega,marker] at guard body tail
    have raw : ∃ a, tr (j+1) Φ Γ u (.mk (.if_ test (.mk ss x p) (some no)) s) = .ok ⟨σ,a⟩ := by
      have paid : u.wantAtRec u.unit s = some dst := hit.trans want
      have readAt : u.tyAt s = .ok σ := typed
      rw [tr,paid]
      simp only [show u.met = some (u.unit,s.lo,s.hi) from rfl,bne_self_eq_false,
        Bool.false_eq_true,↓reduceIte,readAt,guard,body,tail,Bind.bind,Except.bind]
      exact ⟨_,rfl⟩
    by_cases marked : c.met = some (c.unit,s.lo,s.hi)
    · have eq : u = c := by simp [u,← marked]
      rw [eq] at raw
      obtain ⟨_,term⟩ := (readyOfValue nonset raw).2
      exact ⟨_,Fuel.atType (by omega) term⟩
    obtain ⟨src,slot,_⟩ := Option.bind_eq_some_iff.mp read
    have layout := target dst want
    rw [same.1] at layout
    have parts : BodyRecords.PartsAt c 64 src dst σ :=
      BodyRecords.PartsAt.ofSite site slot want layout
    exact (readyOfValue nonset
      (parts.convert (stored.trans slot) (hit.trans want) layout (bne_iff_ne.mpr marked) raw)).2

/-- P carries the consumer's remaining checker evidence. Only this
induction descends into the next alternative. Neither a callable owner
nor a particular form of the terminal wrapper is required. -/
theorem translate {root rows sites last} {P : Evidence}
    (chain : IfChain root rows sites last)
    (same : q.st = c.st ∧ q.unit = c.unit ∧ q.key = c.key)
    (scan : expected d q n root = .ok ())
    (start : P c d n root rows.toList sites.toList)
    (row : ∀ {a i j test ss x p no s rest ps},
      IfChain no rest ps last →
      P a (i+1) (j+1) (.mk (.if_ test (.mk ss x p) (some no)) s)
        ((test,.mk ss x p)::rest.toList) (s::ps.toList) →
      visit (i+1) q j (.value (.mk (.if_ test (.mk ss x p) (some no)) s)) = .ok () →
      BodyLimits.site q s = .ok () →
      let k := valueBudget q j s
      let u := after q a s
      expected i q k test = .ok () →
      visit i q (k-1) (.block false (.mk ss x p)) = .ok () →
      expected i q k no = .ok () →
      NumericRead q.toCx s σ ∧
      (∀ dst, q.toCx.wantAtRec q.unit s = some dst → Front.lay q.st Front.layDepth dst = some σ) ∧
      (∃ t, trAt k Φ Γ u .bool test = .ok t) ∧
      (∃ t, trBlockAt k Φ Γ u σ ss x = .ok t) ∧
      P u i k no rest.toList ps.toList)
    (terminal : ∀ {a i j}, FinalElse last → P a i j last [] [] →
      expected i q j last = .ok () → ∃ t, trAt j Φ Γ a σ last = .ok t) :
    ∃ t, trAt n Φ Γ c σ root = .ok t := by
  induction chain generalizing c d n with
  | last stop => exact terminal stop start scan
  | @more test arm no s rest ps last tail ih =>
    obtain ⟨ss,x,p⟩ := arm
    cases n with
    | zero => contradiction
    | succ j =>
      have indirect : Failure.immediate q (.mk (.if_ test (.mk ss x p) (some no)) s) = false := by
        unfold Failure.immediate
        split <;> first | rfl | contradiction
      rw [Failure.expectedSucc,indirect] at scan
      cases d with
      | zero => contradiction
      | succ i =>
        obtain ⟨clean,room⟩ := Failure.valueSite scan
        simp only [Array.toList_append,List.cons_append,List.nil_append] at start
        have pass : expected i q (valueBudget q j s) no = .ok () :=
          BranchChild.passes (d := i) .no scan
        obtain ⟨read,target,guard,body,next⟩ := row tail start scan clean
          (BranchChild.passes (d := i) .test scan) (BranchChild.passes (d := i) .yes scan) pass
        refine assemble same clean room read target guard body (ih ?_ pass next row terminal)
        unfold after
        split <;> exact same

end IfRows
end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
