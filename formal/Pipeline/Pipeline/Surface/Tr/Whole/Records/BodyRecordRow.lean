import Pipeline.Surface.Tr.Whole.Records.BodyPathVisit

/-! F0019, #440. Shorthand resolution belongs to the field identifier.
An explicit field value uses its declared destination. A shorthand
local needs a source type only for a nested Nat conversion. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open BodyLimits (ScanCx Problem Result budget typed resolution resolved conversion splitRun stop missing)
open BodyLimits.Failure (resolutionClash destination)

namespace RecordVisit

def shorthand (c : ScanCx) (n : Nat) (x : Ident) (t : Check.Ty) : Result := do
  match ← resolution c x.span with
  | some (.const k) => stop c x.span .constantShorthand k
  | some (.atom ..) => stop c x.span .atomShorthand x.text
  | some (.local_ _) =>
    if natNested t then
      let some src := typed c x.span | stop c x.span .nestedNatShorthand x.text
      conversion c x.span 64 src t
  | some (.ctor ..) => budget c x.span (n-1) "constructor shorthand"
  | _ => missing c x.span "shorthand resolution"

inductive ShortIssue (c : ScanCx) (n : Nat) (x : Ident) (t : Check.Ty) : BodyLimits.Kind → Prop where
  | conflict (clash : resolutionClash c x.span = true) : ShortIssue c n x t (.limit .siteConflict)
  | constant (hit : resolved c x.span = some (.const key)) : ShortIssue c n x t (.limit .constantShorthand)
  | atom (hit : resolved c x.span = some (.atom i j)) : ShortIssue c n x t (.limit .atomShorthand)
  | constructor (hit : resolved c x.span = some (.ctor u i)) (zero : n-1 = 0) :
      ShortIssue c n x t (.limit .bodyFuel)
  | untyped (hit : resolved c x.span = some (.local_ name)) (nested : natNested t = true)
      (miss : typed c x.span = none) : ShortIssue c n x t (.limit .nestedNatShorthand)
  | comparison (hit : resolved c x.span = some (.local_ name)) (nested : natNested t = true)
      (read : typed c x.span = some src) (why : Comparison 64 src t) :
      ShortIssue c n x t (.limit .natDepth)
  | unresolved (clean : resolutionClash c x.span = false) (miss : resolved c x.span = none) :
      ShortIssue c n x t .missingRecord
  | function (clean : resolutionClash c x.span = false) (hit : resolved c x.span = some (.fn key)) :
      ShortIssue c n x t .missingRecord

variable {c : ScanCx} {d n : Nat} {x : Ident} {t : Check.Ty} {p : Problem}
  {kind : BodyLimits.Kind} {child : Child}

theorem ShortIssue.kinds (why : ShortIssue c n x t kind) :
    kind = .missingRecord ∨ ∃ tag, kind = .limit tag := by
  cases why <;> first | exact .inl rfl | exact .inr ⟨_,rfl⟩

theorem ShortIssue.rejects (why : ShortIssue c n x t kind) : shorthand c n x t ≠ .ok () := by
  intro ok
  rw [shorthand,PathVisit.resolutionRun] at ok
  split at ok
  · contradiction
  rename_i clean
  simp only [Bind.bind,Except.bind] at ok
  cases why with
  | conflict clash => exact clean clash
  | constant hit | atom hit | unresolved _ hit | function _ hit => rw [hit] at ok; contradiction
  | constructor hit zero => rw [hit,zero] at ok; contradiction
  | untyped hit nested miss =>
    simp only [hit,nested,miss,↓reduceIte] at ok
    contradiction
  | comparison hit nested read why =>
    simp only [hit,nested,read,↓reduceIte] at ok
    exact why.rejects ok

theorem shortFailure (bad : shorthand c n x t = .error p) :
    Located c x.span p ∧ ShortIssue c n x t p.kind := by
  rw [shorthand,PathVisit.resolutionRun] at bad
  split at bad
  · cases bad
    exact ⟨⟨rfl,rfl,rfl⟩,.conflict (by assumption)⟩
  simp only [Bind.bind,Except.bind] at bad
  have clean : resolutionClash c x.span = false := Bool.eq_false_iff.mpr (by assumption)
  cases hit : resolved c x.span with
  | none =>
    rw [hit] at bad
    cases bad
    exact ⟨⟨rfl,rfl,rfl⟩,.unresolved clean hit⟩
  | some res =>
    cases res <;> rw [hit] at bad
    case const => cases bad; exact ⟨⟨rfl,rfl,rfl⟩,.constant hit⟩
    case atom => cases bad; exact ⟨⟨rfl,rfl,rfl⟩,.atom hit⟩
    case fn => cases bad; exact ⟨⟨rfl,rfl,rfl⟩,.function clean hit⟩
    case ctor =>
      dsimp only at bad
      unfold budget at bad
      split at bad <;> try contradiction
      cases bad
      exact ⟨⟨rfl,rfl,rfl⟩,.constructor hit (eq_of_beq (by assumption))⟩
    case local_ =>
      dsimp only at bad
      split at bad <;> try contradiction
      rename_i nested
      cases read : typed c x.span with
      | none =>
        rw [read] at bad
        cases bad
        exact ⟨⟨rfl,rfl,rfl⟩,.untyped hit nested read⟩
      | some src =>
        rw [read] at bad
        obtain ⟨loc,eq,why⟩ := conversionFailure (t := src) (w := t) (n := 64) bad
        rw [eq]
        exact ⟨loc,.comparison hit nested read why⟩


abbrev Row := Ident × Option Expr

def row (d : Nat) (c : ScanCx) (n : Nat) (decl : List Check.Field) (r : Row) : Result := do
  let some f := decl.find? (·.name == r.1.text) | missing c r.1.span r.1.text
  match r.2 with
  | some e => destination d c (n-1) f.ty e
  | none => shorthand c n r.1 f.ty

inductive RowIssue (cx : ScanCx) (fuel : Nat) (decl : List Check.Field) :
    Row → BodyLimits.Kind → Prop where
  | absent {name : Ident} (miss : decl.find? (·.name == name.text) = none) :
      RowIssue cx fuel decl (name,v) .missingRecord
  | shorthand {name : Ident} (found : decl.find? (·.name == name.text) = some f)
      (why : ShortIssue cx fuel name f.ty reason) : RowIssue cx fuel decl (name,none) reason

inductive RowEdge (cx : ScanCx) (fuel : Nat) (decl : List Check.Field) : Row → Child → Prop where
  | explicit {name : Ident} (found : decl.find? (·.name == name.text) = some f) :
      RowEdge cx fuel decl (name,some e) (.argument cx (fuel-1) f.ty e)

variable {decl : List Check.Field} {r : Row}

theorem RowIssue.kinds (why : RowIssue c n decl r kind) :
    kind = .missingRecord ∨ ∃ tag, kind = .limit tag := by
  cases why with
  | absent => exact .inl rfl
  | shorthand _ why => exact why.kinds

theorem RowIssue.rejects (why : RowIssue c n decl r kind) : row d c n decl r ≠ .ok () := by
  intro ok
  cases why with
  | absent miss => simp only [row,miss] at ok; contradiction
  | shorthand found why => simp only [row,found] at ok; exact why.rejects ok

theorem RowEdge.passes (edge : RowEdge c n decl r child) (ok : row d c n decl r = .ok ()) :
    child.run d = .ok () := by
  cases edge with
  | explicit found => simp only [row,found] at ok; exact ok

theorem rowFailure (bad : row d c n decl r = .error p) :
    (Located c r.1.span p ∧ RowIssue c n decl r p.kind) ∨
      ∃ child, RowEdge c n decl r child ∧ child.run d = .error p := by
  obtain ⟨name,v⟩ := r
  cases found : decl.find? (·.name == name.text) with
  | none =>
    simp only [row,found] at bad
    cases bad
    exact .inl ⟨⟨rfl,rfl,rfl⟩,.absent found⟩
  | some f =>
    cases v <;> simp only [row,found] at bad
    · obtain ⟨loc,why⟩ := shortFailure bad
      exact .inl ⟨loc,.shorthand found why⟩
    exact .inr ⟨_,.explicit found,bad⟩

end RecordVisit

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
