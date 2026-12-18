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

open BodyLayout.MemberVisit (right Right)

private theorem restoreRight {p : Span → Prop} {l : SExpr} {xs : List SExpr}
    (hc : Check.checkModel g m true = .ok c.st)
    (shape : LiteralTree p (.mk (.set xs) sp))
    (ok : (right (cleared c) l (.mk (.set xs) sp)).run d (cleared c) n = .ok ()) :
    (right c l (.mk (.set xs) sp)).run d c n = .ok () := by
  have same : right (cleared c) l (.mk (.set xs) sp) = right c l (.mk (.set xs) sp) := rfl
  rw [same] at ok
  simp only [right,_root_.Surface.Expr.k,_root_.Surface.Expr.sp] at ok ⊢
  split
  · rename_i bits
    rw [ite_eq_left bits] at ok
    cases xs with
    | nil => exact (tree hc shape).expectedAt hc ok
    | cons x xs =>
      rw [Right.run] at ok ⊢
      obtain ⟨_,paid,rest⟩ := BodyLimits.splitRun ok
      obtain ⟨_,clean,rows⟩ := BodyLimits.splitRun rest
      have paid' : BodyLimits.budget c sp n "expected type" = .ok () := paid
      rw [paid',restoreSite hc clean]
      cases shape with
      | atom leaf _ => cases leaf
      | set _ each => exact restoreSet hc (fun x mem => tree hc (each x mem)) rows
  · rename_i ordinary
    rw [ite_eq_right ordinary] at ok
    exact tree hc shape _ _ ok

/-- The bitvector shortcut checks the elements of a nonempty set
directly. Empty sets and ordinary operands still use their own scans. -/
theorem member {p : Span → Prop} {l : SExpr} {xs : List SExpr} {s : Span}
    (hc : Check.checkModel g m true = .ok c.st)
    (lhs : LiteralTree p l) (rhs : LiteralTree p (.mk (.set xs) sp)) :
    Restores c (.mk (.binary .in_ l (.mk (.set xs) sp)) s) := by
  rintro (_ | d) n ok
  · contradiction
  obtain ⟨clean,room⟩ := valueSite ok
  rw [BodyLayout.MemberVisit.valueRun (s := s) clean room,BodyLayout.MemberVisit.run] at ok
  rw [BodyLayout.MemberVisit.valueRun (s := s) (restoreSite hc clean) room,BodyLayout.MemberVisit.run]
  obtain ⟨_,left,rest⟩ := BodyLimits.splitRun ok
  have passed := (tree hc lhs).expectedAt hc left
  erw [passed]
  exact restoreRight hc rhs rest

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

open LiteralScan in
/-- Recover the value scan demanded by the membership induction from
the guard's expected-type scan. A binary expression cannot take the
fixed-width literal shortcut at its root. -/
theorem membershipGuardScan {g : Graph} {m : String} {p : Span → Prop}
    {c : Cx} {l : SExpr} {xs : List SExpr} {s sp : Span} {d n : Nat}
    (hc : Check.checkModel g m true = .ok c.st)
    (lhs : LiteralTree p l) (rhs : LiteralTree p (.mk (.set xs) sp))
    (ok : AtTypeScan d (BodyStmt.scanCx c) (n+1) (.mk (.binary .in_ l (.mk (.set xs) sp)) s)) :
    Scanned d c n (.value (.mk (.binary .in_ l (.mk (.set xs) sp)) s)) := by
  have lower {a : ScanCx} {y : SExpr}
      (checked : expected d a (n+1) (.mk (.binary .in_ l y) s) = .ok ()) :
      visit d a n (.value (.mk (.binary .in_ l y) s)) = .ok () := by
    rw [expectedSucc] at checked
    have slow : immediate a (.mk (.binary .in_ l y) s) = false := by
      simp only [immediate,_root_.Surface.Expr.sp,_root_.Surface.Expr.k]
      cases BodyLimits.typed a s with
      | none => rfl
      | some ty => cases ty <;> rfl
    rw [slow,ite_eq_right (by decide)] at checked
    exact checked
  unfold Scanned
  refine member (g := g) (m := m) ?_ lhs rhs d n ?_
  · exact hc
  · exact lower ok

/-- The scanner pays for the membership node, binary dispatch and
the expected left operand even before considering the right side. -/
theorem membershipRoom {c : Cx} {l r : SExpr} {sp : Span} {d n : Nat}
    (ok : Scanned (d+1) c n (.value (.mk (.binary .in_ l r) sp))) : 2 < n := by
  have budget {a : ScanCx}
      (passed : visit (d+1) a n (.value (.mk (.binary .in_ l r) sp)) = .ok ()) : 2 < n := by
    obtain ⟨clean,room⟩ := valueSite passed
    rw [BodyLayout.MemberVisit.valueRun (s := sp) clean room,BodyLayout.MemberVisit.run] at passed
    obtain ⟨_,left,_⟩ := BodyLimits.splitRun passed
    apply Nat.lt_of_not_ge
    intro short
    have spent : valueBudget a n sp - 1 = 0 := by unfold valueBudget; omega
    rw [spent] at left
    contradiction
  exact budget ok

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyQuant
