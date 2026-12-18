import Pipeline.Surface.Tr.Preservation.Actions
import Pipeline.Lowering.SimRange
import Std.Do
import Std.Tactic.Do

/-! Experimental F0019 / #249. A named binder over a finite integer interval.
The source order is increasing, including for a negative lower endpoint.
The syntax and checker premises are independent of translator success. -/

namespace Pipeline.Surface.Tr.Fragment.Preservation.Domains
open _root_.Surface TypedTLA Pipeline.SymEval Std.Do

inductive Endpoint where
  | lit (n : Int) (sp : Span)
  | minus (n : Int) (inner outer : Span)

def Endpoint.num : Endpoint → Int
  | .lit n _ => n
  | .minus n _ _ => -n

/-- A graph may supply an out-of-range operand whose negation would fit. -/
def Endpoint.fits : Endpoint → Bool
  | .lit n _ => inI64b n
  | .minus n _ _ => inI64b n && inI64b (-n)

theorem Endpoint.fits_num {a : Endpoint} (h : a.fits = true) : inI64b a.num = true := by
  cases a with
  | lit => exact h
  | minus => exact (Bool.and_eq_true_iff.mp h).2

def Endpoint.expr : Endpoint → SExpr
  | .lit n sp => .mk (.int n) sp
  | .minus n inner outer => .mk (.unary .neg (.mk (.int n) inner)) outer

structure Interval where
  name : Ident
  pathSpan : Span
  patSpan : Span
  lo : Endpoint
  hi : Endpoint
  inclusive : Bool
  rangeSpan : Span
  binderSpan : Span

def Interval.pat (b : Interval) : _root_.Surface.Pattern :=
  .mk (.path ⟨[b.name], b.pathSpan⟩) b.patSpan

def Interval.domain (b : Interval) : _root_.Surface.Domain :=
  .in_ (.mk (.range b.lo.expr b.hi.expr b.inclusive) b.rangeSpan)

def Interval.binder (b : Interval) : SBinder := ⟨b.pat, b.domain, b.binderSpan⟩

def Interval.last (b : Interval) := if b.inclusive then b.hi.num else b.hi.num - 1

def Interval.values (b : Interval) : List Int :=
  (List.range (b.last - b.lo.num + 1).toNat).map fun (i : Nat) => b.lo.num + (i : Int)

def Interval.push (b : Interval) (ρ : Locals) (i : Int) : Locals :=
  (b.name.text, .scalar (.int i)) :: ρ

def Interval.term (b : Interval) (Δ : TyEnv) : Tm .empty Δ (.set .int) :=
  if b.inclusive then Tm.rangeSet (Tm.intLit b.lo.num) (Tm.intLit b.hi.num)
  else rangeExcl (Tm.intLit b.lo.num) (Tm.intLit b.hi.num)

structure Reads (cx : Cx) (b : Interval) : Prop where
  name : b.name.text ≠ "self"
  target : cx.name b.name.text ≠ "self"
  pattern : cx.patTyRec cx.unit b.patSpan = some .int
  lower : bvAt cx b.lo.expr.sp = none
  upper : bvAt cx b.hi.expr.sp = none
  lo : b.lo.fits = true
  hi : b.hi.fits = true

variable {s : Schema} {id k : Nat} {cx : Cx} {key : String} {b : Interval} {Δ : TyEnv}

theorem okOfWp {α : Type} {p : Except String α} {x : α}
    (h : ⦃⌜True⌝⦄ p ⦃⇓ y => ⌜y = x⌝⦄) : p = .ok x := by
  cases p with
  | ok y =>
    change True → y = x at h
    rw [h trivial]
  | error _ =>
    change True → False at h
    exact False.elim (h trivial)

private theorem endpoint (layout : Layout s id cx key) (a : Endpoint)
    (plain : bvAt cx a.expr.sp = none) (fit : a.fits = true)
    (Q : PostCond (Tm .empty Δ .int) (.except String .pure)) :
    Triple (trAt (k+2) .empty Δ cx .int a.expr) (Q.1 (Tm.intLit a.num)) Q := by
  cases a <;> simp only [Endpoint.expr, Endpoint.fits, _root_.Surface.Expr.sp] at plain fit ⊢ <;>
    rw [trAt.eq_def] <;>
    simp only [tr, layout.target.plain.want, plain, negIntLit, fit, ite_true] <;> exact fun hp => hp

private theorem domain (layout : Layout s id cx key) (r : Reads cx b)
    (Q : PostCond (STm .empty Δ × Front.CTy × Bool) (.except String .pure)) :
    Triple (binderDom (k+4) .empty Δ cx b.pat.sp b.domain)
      (Q.1 (⟨.set .int, b.term Δ⟩, .int, false)) Q := by
  have l := endpoint (Δ := Δ) (k := k) layout b.lo r.lower r.lo
  have h := endpoint (Δ := Δ) (k := k) layout b.hi r.upper r.hi
  rw [binderDom.eq_def]
  simp only [Interval.pat, _root_.Surface.Pattern.sp, r.pattern, Interval.domain,
    tr, layout.target.plain.want]
  mvcgen [l,h] <;> exact fun hp => hp

private theorem evaluated (r : Reads cx b) (η : ValEnv) :
    evalM elabCfg .empty η (b.term Δ).e = .ok (.set (makeRangeSet b.lo.num b.last)) := by
  have lo := IntMode.chk_of elabCfg.ints (inI64b_iff.mp (Endpoint.fits_num r.lo))
  have hi := IntMode.chk_of elabCfg.ints (inI64b_iff.mp (Endpoint.fits_num r.hi))
  unfold Interval.term Interval.last
  split
  · simp only [Tm.rangeSet, Tm.intLit, evalM_rangeSet, evalM_intLit, lo, hi, intR]
  · unfold rangeExcl
    simp only [Tm.intLit, Endpoint.fits_num r.hi, Bool.true_and]
    split
    · next fit =>
      have last := IntMode.chk_of elabCfg.ints (inI64b_iff.mp fit)
      simp only [Tm.rangeSet, evalM_rangeSet, evalM_intLit, lo, last, intR]
    · have hs : canonSet [Val.int b.hi.num] = [Val.int b.hi.num] :=
        IR.canonSet_inc (List.pairwise_singleton _ _)
      simp only [Tm.setDiff, Tm.rangeSet, setLit, Tm.setInsert, Tm.setEmpty,
        evalM, lo, hi, hs, Lowering.makeRangeSet_drop_hi]

theorem ordered (b : Interval) :
    sortVals (makeRangeSet b.lo.num b.last) = b.values.map Val.int := by
  rw [IR.sortVals_inc (IR.canon_rangeSet _ _).2, IR.makeRangeSet_eq]
  unfold Interval.values
  split
  · next lt =>
    have h : (b.last - b.lo.num + 1).toNat = 0 := by omega
    simp [h]
  · simp [IR.ints, List.map_map, Function.comp_def]

/-- Identical input to either consumer. The body sees the same lexical
extension on each visit, even if the old scope already contained this name. -/
structure Derivation (s : Schema) (id : Nat) (key : String) (cx : Cx) (Δ : TyEnv)
    (k : Nat) (b : Interval) : Prop where
  domain : ∀ Q : PostCond (STm .empty Δ × Front.CTy × Bool) (.except String .pure),
    Triple (binderDom (k+4) .empty Δ cx b.pat.sp b.domain)
      (Q.1 (⟨.set .int, b.term Δ⟩, .int, false)) Q
  pattern : bindPat (Φ := .empty) (k+4) cx b.pat .int .int =
    .ok (cx.name b.name.text, [], cx.bind b.name.text)
  layout : Layout s id (cx.bind b.name.text) key
  enumeration : ∀ η, ∃ xs, evalM elabCfg .empty η (b.term Δ).e = .ok (.set xs) ∧
    sortVals xs = b.values.map Val.int
  extend : ∀ {ρ η}, RelatedEnv key cx ρ η → ∀ i,
    RelatedEnv key (cx.bind b.name.text) (b.push ρ i) (η.extend (cx.name b.name.text) (.int i))

theorem derive (layout : Layout s id cx key) (r : Reads cx b) :
    Derivation s id key cx Δ k b where
  domain := domain layout r
  pattern := rfl
  layout := ⟨layout.fields, ⟨layout.target.plain, layout.target.slot⟩, layout.self⟩
  enumeration η := ⟨_, evaluated r η, ordered b⟩
  extend env := env.extend r.name r.target

end Pipeline.Surface.Tr.Fragment.Preservation.Domains
