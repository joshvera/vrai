import Pipeline.Surface.Tr.Whole.Records.BodyRecordExplicit
import Pipeline.Surface.Tr.Whole.Records.BodyRecordScope
import Pipeline.Surface.Tr.Whole.Records.BodyRecordNullary
import Pipeline.Surface.Tr.Whole.Records.BodyRecordBranchScan

/-! F0019, #440. The induction decreases the checker's body depth.
The path identifies an occurrence. The local scan supplies the fuel
actually available to the translator at that occurrence. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
open _root_.Surface TypedTLA
open _root_.Surface.Check (St V)
open BodyLimits (Scanned)
open BodyStmt (scanCx)

variable {st b mid after : St} {rs : BodyLimits.RequestRoots st} {Γ : TyEnv}
  {Φ : FnTyEnv} {c : Cx} {w : Option Check.Ty} {raw result : V} {τ : Ty}
  {depth d n fuel : Nat} {e : SExpr} {s : Span}

/-- These cases have no direct rule below. Recorded conversions have
their own obligation, and guarded matches fail the scan outright. -/
def OtherValue (b : St) (c : Cx) : ExprKind → Prop
  | .path p => ¬ LocalPath b p ∧ PendingPath c p
  | .genericPath .. => False
  | .bool .. | .selfValue | .field .. | .component .. | .tuple .. | .match_ .. | .guardedMatch .. => False
  | _ => True

def SmallerValues (rs : BodyLimits.RequestRoots st) (Φ : FnTyEnv) (Γ : TyEnv) (c : Cx)
    (d : Nat) : Prop :=
  ∀ {i b x w r m v z f τ depth n}, i ≤ d →
    Visit rs i b x w r m v z f Γ c τ → n ≤ f →
    Scanned depth (scanCx c) n (.value x) → BodyExpr.Ready n Φ Γ c x τ

open Families.Records (Entries)
open BodyLimits.Failure (immediate)

variable {p : _root_.Surface.Path} {args : List TypeExpr} {gs : Entries}
  {a m : St} {fs : List Check.Field} {base : Option SExpr} {id : Nat}

/-- The smaller value induction already covers a direct first entry.
Keep the cases that bypass the value scan or need a nested conversion. -/
def ViaFirst (b : St) (c : Cx) (p : _root_.Surface.Path) (args : List TypeExpr)
    (gs : Entries) (f : Check.Field) (e : SExpr) : Prop :=
  FirstEntry b p args gs f e ∧
    (immediate c e || (natNested f.ty && (c.wantAtRec c.unit e.sp).isNone)) = false

def RemainingRow (d depth k id : Nat) (Φ : FnTyEnv) (Γ : TyEnv) (c : Cx) (τ : Ty)
    (b a m mid : St) (p : _root_.Surface.Path) (args : List TypeExpr)
    (fs : List Check.Field) (gs : Entries) : Option SExpr → Prop
  | none => ExplicitChildren d depth k c a m fs gs fun f g σ e =>
      ¬ViaFirst b c p args gs f e → PendingField Φ Γ c depth k f g σ e
  | some e => ExplicitRow d depth k id Φ Γ c τ a m mid fs gs (some e)

theorem closeFirstEntry
    (here : Visit rs (d+2) b (.mk (.struct p args gs base) s) w raw mid result after fuel Γ c τ)
    (plain : c.wantAtRec c.unit s = none) (fits : n ≤ fuel)
    (smaller : SmallerValues rs Φ Γ c (d+1))
    (other : RemainingRow d depth (n-2) id Φ Γ c τ b a m mid p args fs gs base) :
    ExplicitRow d depth (n-2) id Φ Γ c τ a m mid fs gs base := by
  cases base with
  | some => exact other
  | none =>
    intro f g x e σ site layout
    by_cases first : ViaFirst b c p args gs f e
    case neg => exact other site layout first
    intro _
    rw [first.2]
    simp only [Bool.false_eq_true,↓reduceIte]
    intro j cost scan
    obtain ⟨i,r,u,v,z,eq,sub⟩ := here.firstEntry plain first.1 layout (by omega) scan
    exact smaller (by omega) sub (by omega) scan

/-- Open obligations at actual visits. In particular, neither branch
strategy takes a translation of a match or its scrutinee as input. -/
structure ScanCases (rs : BodyLimits.RequestRoots st) (Φ : FnTyEnv) (Γ : TyEnv) (c : Cx) :
    Prop where
  meet : ∀ {d b e w r m v z f τ depth n},
    Visit rs (d+1) b e w r m v z f Γ c τ → n ≤ f →
    Scanned depth (scanCx c) n (.value e) → c.wantAtRec c.unit e.sp ≠ none →
    SmallerValues rs Φ Γ c d → BodyExpr.Ready n Φ Γ c e τ
  other : ∀ {d b e w r m v z f τ depth n},
    Visit rs (d+1) b e w r m v z f Γ c τ → n ≤ f →
    Scanned depth (scanCx c) n (.value e) → c.wantAtRec c.unit e.sp = none →
    OtherValue b c e.k → SmallerValues rs Φ Γ c d → BodyExpr.Ready n Φ Γ c e τ
  derived : ∀ {d b e field s w r m v z f τ depth n id key σ},
    Visit rs (d+1) b (.mk (.field e field) s) w r m v z f Γ c τ → n ≤ f →
    Scanned depth (scanCx c) n (.value (.mk (.field e field) s)) → c.wantAtRec c.unit s = none →
    1 < n → DerivedSite c d b e field r m (depth-1) (n-1) id key σ →
    SmallerValues rs Φ Γ c d → PendingCall Φ Γ c b (n-1) id e field key σ τ
  earlier : ∀ {d b xs s w r m v z f τ depth n},
    Visit rs (d+1) b (.mk (.tuple xs) s) w r m v z f Γ c τ → n ≤ f →
    Scanned depth (scanCx c) n (.value (.mk (.tuple xs) s)) → c.wantAtRec c.unit s = none →
    PreservesTuplePrefix rs Γ c d b xs w f PendingScope
  arms : ∀ {d b e xs s w r m v z f τ depth n},
    Visit rs (d+1) b (.mk (.match_ e xs) s) w r m v z f Γ c τ → n ≤ f →
    Scanned depth (scanCx c) n (.value (.mk (.match_ e xs) s)) → c.wantAtRec c.unit s = none →
    ValuePayloadChildren Φ Γ c st b d e xs w τ depth n (PendingArm Φ τ) ∧
    OrderedValueChildren Φ Γ c st b d e xs w τ depth n (PendingArm Φ τ)

theorem ScanCases.translate (laws : ScanCases rs Φ Γ c)
    (selected : BodyLimits.roots st = .ok rs)
    (here : Visit rs d b e w raw mid result after fuel Γ c τ)
    (fits : n ≤ fuel) (scan : Scanned depth (scanCx c) n (.value e)) :
    BodyExpr.Ready n Φ Γ c e τ := by
  refine bodyInduction selected here.body (fun i a x t p u => ∀ y z f σ depth n,
    Visit rs i a x t p u y z f Γ c σ → n ≤ f →
    Scanned depth (scanCx c) n (.value x) → BodyExpr.Ready n Φ Γ c x σ)
    ?_ result after fuel τ depth n here fits scan
  intro j a kind sp t p u checked _ ih y z f σ h k visit room test
  have go : SmallerValues rs Φ Γ c j := by
    intro i b x w r m v last pathFuel target depth n le sub limit passed
    exact ih i le b x w r m sub.body v last pathFuel target depth n sub limit passed
  by_cases guard : ∃ a xs, kind = .guardedMatch a xs
  · obtain ⟨a,xs,rfl⟩ := guard
    exact False.elim test.notGuarded
  by_cases plain : c.wantAtRec c.unit sp = none
  case neg => exact laws.meet visit room test plain go
  cases kind <;> try exact laws.other visit room test plain trivial go
  case guardedMatch => exact False.elim (guard ⟨_,_,rfl⟩)
  case bool => exact scannedBool visit test plain
  case selfValue => exact scannedSelf visit test plain
  case genericPath => exact scannedGeneric selected visit test plain
  case path =>
    exact scannedPath selected visit test plain fun unseen reads =>
      laws.other visit room test plain ⟨unseen,reads⟩ go
  case field =>
    refine scannedField selected visit room test plain ?_ ?_
    · intro run
      refine scannedDerived selected visit test plain run ?_
      intro id key σ enough site
      exact site.finish selected visit (laws.derived visit room test plain enough site go)
    intro _ i r m v τ eq sub child
    exact go (by omega) sub (by omega) child
  case component =>
    refine scannedComponent selected visit room test plain ?_
    intro _ i r m v τ eq sub child
    exact go (by omega) sub (by omega) child
  case tuple =>
    refine scannedTuple visit room test plain (closePrefix (laws.earlier visit room test plain)) ?_
    intro i b e w r m v last τ k pathFuel _ eq _ fits sub child
    exact (go (by omega) sub fits child).1
  case match_ =>
    obtain ⟨payload,ordered⟩ := laws.arms visit room test plain
    apply BodyExpr.readyOfValue (by rintro ⟨_,bad⟩; contradiction)
    refine scannedValueMatch selected visit room test plain ?_
      (closePayloadArms payload) (closeOrderedArms ordered)
    intro _ i r m v last τ eq sub child
    exact (go (by omega) sub (by omega) child).1

/-- Start at a selected site, without a local scan or fuel equality
from the caller. An annotated let can spend two units before tr. -/
theorem ScanCases.atValue (laws : ScanCases rs Φ Γ c)
    (selected : BodyLimits.roots st = .ok rs)
    (here : Visit rs d b e w raw mid result after fuel Γ c τ)
    (regular : BodyLimits.Failure.immediate c e = false)
    (unbound : BodyLimits.Failure.boundKey c e = none) :
    ∃ depth n, (fuel = n ∨ fuel = n+2) ∧ Scanned depth (scanCx c) n (.value e) ∧
      BodyExpr.Ready n Φ Γ c e τ := by
  obtain ⟨depth,n,cost,scan⟩ := here.path.scanned selected regular unbound
  exact ⟨depth,n,cost,scan,laws.translate selected here (by omega) scan⟩

theorem ScanCases.atMatch {xs : Arms} (laws : ScanCases rs Φ Γ c)
    (selected : BodyLimits.roots st = .ok rs)
    (here : Visit rs d b (.mk (.match_ e xs) s) w raw mid result after fuel Γ c τ) :
    ∃ depth n, (fuel = n ∨ fuel = n+2) ∧
      Scanned depth (scanCx c) n (.value (.mk (.match_ e xs) s)) ∧
      BodyExpr.Ready n Φ Γ c (.mk (.match_ e xs) s) τ := by
  apply laws.atValue selected here _ rfl
  simp only [BodyLimits.Failure.immediate,_root_.Surface.Expr.k]
  split <;> first | contradiction | rfl

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyRecords
