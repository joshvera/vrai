import Pipeline.Surface.Tr.Whole.Records.BodyQuantLiterals
import Pipeline.Surface.Tr.Whole.Records.BodyStmtCost
import Pipeline.Surface.Tr.Whole.Records.BodyMembership

/-! F0019, #440. The statement scanner clears lexical bindings and
the receiver. A literal tree only consults recorded sites. Replay
its scan in the translator's actual context, with the same budgets. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyQuant
open _root_.Surface
open BodyLimits (ScanCx site Scanned AtTypeScan)
open BodyLimits.Failure (visit expected charge valueSite expectedSucc immediate)
open BodyLayout (CollectionLiteral valueBudget)

namespace LiteralScan

variable {g : Graph} {m : String} {c : ScanCx} {sp : Span} {e : SExpr} {d n : Nat}

def cleared (c : ScanCx) : ScanCx := { c with toCx := BodyStmt.scanCx c }

theorem restoreSite (hc : Check.checkModel g m true = .ok c.st)
    (clean : site (cleared c) sp = .ok ()) : site c sp = .ok () := by
  cases h : site c sp with
  | ok => rfl
  | error p =>
    obtain ⟨_,tag,_,limit⟩ := BodyLayout.siteFailure hc h
    suffices lost : BodyLayout.SiteLimit (cleared c) sp 64 tag from (lost.rejects clean).elim
    cases limit with
    | conflict table used clash => exact .conflict table used clash
    | instanceClash clash => exact .instanceClash clash
    | shape read why => exact .shape read why
    | conversion read want other path => exact .conversion read want other path

def Restores (c : ScanCx) (e : SExpr) : Prop :=
  ∀ d n, visit d (cleared c) n (.value e) = .ok () → visit d c n (.value e) = .ok ()

theorem Restores.expectedAt (hc : Check.checkModel g m true = .ok c.st)
    (child : Restores c e) (ok : expected d (cleared c) n e = .ok ()) :
    expected d c n e = .ok () := by
  cases n with
  | zero => contradiction
  | succ n =>
    have same : immediate (cleared c) e = immediate c e := rfl
    rw [expectedSucc,same] at ok
    rw [expectedSucc]
    split at ok
    · rename_i fast
      rw [ite_eq_left fast]
      obtain ⟨_,clean,check⟩ := BodyLimits.splitRun ok
      have restored := restoreSite hc clean
      unfold BodyLimits.immediateCheck
      rw [restored]
      exact check
    · rename_i slow
      rw [ite_eq_right slow]
      exact child _ _ ok

private theorem restoreCollection {a : CollectionLiteral}
    (entries : ∀ {child}, CollectionLiteral.Entry c n a child →
      a.run d (cleared c) sp n = .ok () → child.run d = .ok ())
    (ok : a.run d (cleared c) sp n = .ok ()) : a.run d c sp n = .ok () := by
  cases h : a.run d c sp n with
  | ok => rfl
  | error p =>
    rcases CollectionLiteral.failure h with ⟨_,issue⟩ | ⟨_,edge,bad⟩
    · suffices lost : CollectionLiteral.Issue (cleared c) sp n a p.kind from (lost.excludes ok).elim
      generalize p.kind = kind at issue ⊢
      cases issue with
      | spent short => exact .spent short
      | missingType empty miss => exact .missingType empty miss
      | wrongType empty read wrong => exact .wrongType empty read wrong
    · rw [entries edge ok] at bad
      contradiction

theorem restoreSet {xs : List SExpr} (hc : Check.checkModel g m true = .ok c.st)
    (each : ∀ x ∈ xs, Restores c x)
    (ok : (CollectionLiteral.values .set xs).run d (cleared c) sp n = .ok ()) :
    (CollectionLiteral.values .set xs).run d c sp n = .ok () := by
  refine restoreCollection ?_ ok
  intro child edge pass
  cases edge with
  | item hit =>
    have mem := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hit)
    exact (each _ mem).expectedAt hc (CollectionLiteral.Entry.checked (.item hit) pass)

private theorem restoreMap {xs : List (SExpr × SExpr)} (hc : Check.checkModel g m true = .ok c.st)
    (keys : ∀ p ∈ xs, Restores c p.1) (vals : ∀ p ∈ xs, Restores c p.2)
    (ok : (CollectionLiteral.pairs xs).run d (cleared c) sp n = .ok ()) :
    (CollectionLiteral.pairs xs).run d c sp n = .ok () := by
  refine restoreCollection ?_ ok
  intro child edge pass
  cases edge with
  | key hit =>
    have mem := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hit)
    exact (keys _ mem).expectedAt hc (CollectionLiteral.Entry.checked (.key hit) pass)
  | value hit =>
    have mem := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hit)
    exact (vals _ mem).expectedAt hc (CollectionLiteral.Entry.checked (.value hit) pass)

private theorem collection (a : CollectionLiteral) (hc : Check.checkModel g m true = .ok c.st)
    (rows : ∀ {d n}, a.run d (cleared c) sp n = .ok () → a.run d c sp n = .ok ()) :
    Restores c (.mk a.kind sp) := by
  rintro (_ | d) n ok
  · contradiction
  obtain ⟨clean,room⟩ := valueSite ok
  rw [CollectionLiteral.valueRun (a := a) (s := sp) clean room] at ok
  rw [CollectionLiteral.valueRun (a := a) (s := sp) (restoreSite hc clean) room]
  exact rows ok

private theorem atom {kind : ExprKind} (hc : Check.checkModel g m true = .ok c.st)
    (leaf : BodyLimits.Failure.Leaf kind none) : Restores c (.mk kind sp) := by
  rintro (_ | d) n ok
  · contradiction
  obtain ⟨clean,room⟩ := valueSite ok
  have run (a : ScanCx) (good : site a sp = .ok ()) (paid : charge a sp < n) :
      visit (d+1) a n (.value (.mk kind sp)) = BodyLimits.literalCheck a sp kind :=
    BodyLimits.Failure.leafRun (e := .mk kind sp) leaf good paid
  rw [run _ clean room] at ok
  rw [run _ (restoreSite hc clean) room]
  exact ok

/-- No translation of a literal operand needs the statement scanner's
cleared receiver or local names. The proof tracks both visits of every
indexed pair and the extra check of an empty set. -/
theorem tree {p : Span → Prop} (hc : Check.checkModel g m true = .ok c.st)
    (shape : LiteralTree p e) : Restores c e := by
  induction shape with
  | atom leaf _ =>
    cases leaf with
    | boolean => exact atom hc .boolean
    | integer => exact atom hc .integer
  | @set xs pos _ _ ih =>
    exact collection (.values .set xs) hc (fun ok => restoreSet hc ih ok)
  | @map pairs pos _ _ _ keys vals =>
    exact collection (.pairs pairs) hc (fun ok => restoreMap hc keys vals ok)

end LiteralScan

open LiteralScan in
theorem LiteralTree.scan {g : Graph} {m : String} {p : Span → Prop} {c : Cx} {e : SExpr} {d n : Nat}
    (hc : Check.checkModel g m true = .ok c.st) (shape : LiteralTree p e)
    (ok : Scanned d (BodyStmt.scanCx c) n (.value e)) : Scanned d c n (.value e) := by
  unfold Scanned
  refine tree (g := g) (m := m) ?_ shape d n ?_
  · exact hc
  · exact ok
open LiteralScan in
theorem LiteralTree.expectedScan {g : Graph} {m : String} {p : Span → Prop}
    {c : Cx} {e : SExpr} {d n : Nat}
    (hc : Check.checkModel g m true = .ok c.st) (shape : LiteralTree p e)
    (ok : AtTypeScan d (BodyStmt.scanCx c) n e) : AtTypeScan d c n e := by
  unfold AtTypeScan
  refine Restores.expectedAt (g := g) (m := m) ?_ (tree (g := g) (m := m) ?_ shape) ?_
  · exact hc
  · exact hc
  · exact ok

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyQuant
