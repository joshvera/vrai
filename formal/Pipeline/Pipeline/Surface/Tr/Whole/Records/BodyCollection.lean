import Pipeline.Surface.Tr.Whole.Records.BodyValueBranch

/-! F0019, #440. Collection literals check empty syntax before visiting
indexed entries. Each map key and its value share the index budget.
The list terminator still needs one unit after the last entry. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
open _root_.Surface
open BodyLimits (ScanCx Problem Result site typed budget stop missing splitRun eachScan)
open BodyLimits.Failure (visit expected charge valueSite)

inductive ListShape where
  | tuple | seq | set

inductive CollectionLiteral where
  | values (shape : ListShape) (xs : List Expr)
  | pairs (xs : List (Expr × Expr))

namespace CollectionLiteral

def kind : CollectionLiteral → ExprKind
  | .values .tuple xs => .tuple xs
  | .values .seq xs => .seq xs
  | .values .set xs => .set xs
  | .pairs xs => .map xs

def count : CollectionLiteral → Nat
  | .values _ xs => xs.length
  | .pairs xs => xs.length

def requiresType : CollectionLiteral → Option Bool
  | .values .seq [] => some true
  | .values .set [] => some false
  | _ => none

def fits (seq : Bool) (c : ScanCx) (t : Check.Ty) : Bool :=
  match seq, Front.lay c.st Front.layDepth t with
  | true, some (.seq _) | false, some (.set _) | false, some (.map ..) => true
  | _, _ => false

private def checkEmpty (c : ScanCx) (s : Span) (seq : Bool) : Result := do
  let some t := typed c s | missing c s "empty literal"
  match seq, Front.lay c.st Front.layDepth t with
  | true, some (.seq _) | false, some (.set _) | false, some (.map ..) => pure ()
  | _, _ => stop c s .emptyLiteralType (if seq then "[]" else "{}")

def element (c : ScanCx) (n : Nat) (shape : ListShape) (x : Expr) : Child :=
  match shape with
  | .tuple => .job c n (.value x)
  | .seq | .set => .expected c n x

private def checkList (d : Nat) (c : ScanCx) (s : Span) (n : Nat) (shape : ListShape)
    (xs : List Expr) : Result := do
  for (x,i) in xs.zipIdx do (element c (n-1-i) shape x).run d
  budget c s (n-xs.length) "literal list"

private def checkPair (d : Nat) (c : ScanCx) (n : Nat) :
    (Expr × Expr) × Nat → Result
  | ((key,val),i) => do
    expected d c (n-1-i) key
    expected d c (n-1-i) val

private def checkMap (d : Nat) (c : ScanCx) (s : Span) (n : Nat)
    (xs : List (Expr × Expr)) : Result := do
  for ((key,val),i) in xs.zipIdx do
    expected d c (n-1-i) key
    expected d c (n-1-i) val
  budget c s (n-xs.length) "map entries"

def run (d : Nat) (c : ScanCx) (s : Span) (n : Nat) (a : CollectionLiteral) : Result := do
  if let some seq := a.requiresType then checkEmpty c s seq
  match a with
  | .values shape xs => checkList d c s n shape xs
  | .pairs xs => checkMap d c s n xs

variable {d n : Nat} {c : ScanCx} {s : Span} {a : CollectionLiteral} {p : Problem}
  {child : Child} {k : BodyLimits.Kind}

theorem valueRun (clean : site c s = .ok ()) (room : charge c s < n) :
    visit (d+1) c n (.value (.mk a.kind s)) = a.run d c s (valueBudget c n s) := by
  have paid : budget c s (n - charge c s) "expression" = .ok () := by
    simp [budget,Nat.ne_of_gt (Nat.sub_pos_of_lt room),pure,Except.pure]
  have eq : visit (d+1) c n (.value (.mk a.kind s)) = (do
      site c s
      budget c s (n-charge c s) "expression"
      a.run d c s (valueBudget c n s)) := by
    cases a with
    | values shape xs => cases shape <;> cases xs <;> rfl
    | pairs xs => rfl
  rw [eq,clean,paid]
  rfl


private theorem mapRun {xs : List (Expr × Expr)} :
    checkMap d c s n xs = (do
      for row in xs.zipIdx do checkPair d c n row
      budget c s (n-xs.length) "map entries") := by
  unfold checkMap
  congr 2
  funext ⟨⟨key,val⟩,i⟩ _
  simp only [checkPair,bind_assoc]

inductive Issue (c : ScanCx) (s : Span) (n : Nat) (a : CollectionLiteral) :
    BodyLimits.Kind → Prop where
  | spent (short : n ≤ a.count) : Issue c s n a (.limit .bodyFuel)
  | missingType (empty : a.requiresType = some seq) (miss : typed c s = none) :
      Issue c s n a .missingRecord
  | wrongType (empty : a.requiresType = some seq) (read : typed c s = some ty)
      (wrong : fits seq c ty = false) : Issue c s n a (.limit .emptyLiteralType)

inductive Entry (c : ScanCx) (n : Nat) : CollectionLiteral → Child → Prop where
  | item {xs : List Expr} (atIndex : (x,i) ∈ xs.zipIdx) :
      Entry c n (.values shape xs) (element c (n-1-i) shape x)
  | key {xs : List (Expr × Expr)} (atIndex : ((key,val),i) ∈ xs.zipIdx) :
      Entry c n (.pairs xs) (.expected c (n-1-i) key)
  | value {xs : List (Expr × Expr)} (atIndex : ((key,val),i) ∈ xs.zipIdx) :
      Entry c n (.pairs xs) (.expected c (n-1-i) val)

private def header (c : ScanCx) (s : Span) (a : CollectionLiteral) : Result :=
  match a.requiresType with
  | some seq => checkEmpty c s seq
  | none => pure ()

private def rows (d : Nat) (c : ScanCx) (s : Span) (n : Nat) : CollectionLiteral → Result
  | .values shape xs => checkList d c s n shape xs
  | .pairs xs => checkMap d c s n xs

private theorem splitRunLiteral : a.run d c s n = (do header c s a; rows d c s n a) := by
  unfold run header
  cases a.requiresType <;> rfl

private theorem emptyRun {seq : Bool} {ty} (read : typed c s = some ty) :
    checkEmpty c s seq = if fits seq c ty then pure () else
      stop c s .emptyLiteralType (if seq then "[]" else "{}") := by
  unfold checkEmpty fits
  rw [read]
  dsimp only
  cases seq <;> cases Front.lay c.st Front.layDepth ty with
  | none => rfl
  | some layout => cases layout <;> rfl


private theorem headerFailed (bad : header c s a = .error p) :
    Located c s p ∧ Issue c s n a p.kind := by
  unfold header at bad
  cases empty : a.requiresType with
  | none => rw [empty] at bad; contradiction
  | some seq =>
    rw [empty] at bad
    change checkEmpty c s seq = .error p at bad
    cases read : typed c s with
    | none =>
      simp only [checkEmpty,read] at bad
      cases bad
      exact ⟨⟨rfl,rfl,rfl⟩,.missingType empty read⟩
    | some ty =>
      rw [emptyRun read] at bad
      split at bad
      · contradiction
      rename_i wrong
      cases bad
      exact ⟨⟨rfl,rfl,rfl⟩,.wrongType empty read (Bool.eq_false_iff.mpr wrong)⟩

private theorem spent {msg : String} (bad : budget c s (n-a.count) msg = .error p) :
    Located c s p ∧ Issue c s n a p.kind := by
  by_cases short : n ≤ a.count
  · rw [Nat.sub_eq_zero_of_le short] at bad
    cases bad
    exact ⟨⟨rfl,rfl,rfl⟩,.spent short⟩
  simp [budget,Nat.ne_of_gt (Nat.sub_pos_of_lt (Nat.lt_of_not_ge short)),pure,Except.pure] at bad

theorem failure (bad : a.run d c s n = .error p) :
    (Located c s p ∧ Issue c s n a p.kind) ∨
      ∃ child, Entry c n a child ∧ child.run d = .error p := by
  rw [splitRunLiteral] at bad
  rcases failedBind bad with head | ⟨_,_,tail⟩
  · exact .inl (headerFailed head)
  cases a with
  | values shape xs =>
    rw [rows,checkList] at tail
    rcases failedBind tail with loop | ⟨_,_,last⟩
    · obtain ⟨⟨x,i⟩,mem,fail⟩ := failedEach
        (f := fun row : Expr × Nat => (element c (n-1-row.2) shape row.1).run d) loop
      exact .inr ⟨_,.item mem,fail⟩
    exact .inl (spent (msg := "literal list") last)
  | pairs xs =>
    rw [rows,mapRun] at tail
    rcases failedBind tail with loop | ⟨_,_,last⟩
    · obtain ⟨⟨⟨key,val⟩,i⟩,mem,fail⟩ := failedEach (f := checkPair d c n) loop
      rw [checkPair] at fail
      rcases failedBind fail with err | ⟨_,_,err⟩
      · exact .inr ⟨_,.key mem,err⟩
      exact .inr ⟨_,.value mem,err⟩
    exact .inl (spent (msg := "map entries") last)

theorem Issue.kinds (why : Issue c s n a k) : k = .missingRecord ∨ ∃ t, k = .limit t := by
  cases why with
  | missingType => exact .inl rfl
  | _ => exact .inr ⟨_,rfl⟩

theorem Issue.excludes (why : Issue c s n a k) : a.run d c s n ≠ .ok () := by
  intro ok
  rw [splitRunLiteral] at ok
  obtain ⟨_,head,body⟩ := splitRun ok
  cases why with
  | spent short =>
    cases a <;> simp only [rows,checkList,checkMap] at body
    all_goals
      obtain ⟨_,_,last⟩ := splitRun body
      simp only [count] at short
      rw [Nat.sub_eq_zero_of_le short] at last
      contradiction
  | missingType empty miss =>
    simp only [header,empty,checkEmpty,miss] at head
    contradiction
  | wrongType empty read wrong =>
    simp only [header,empty,emptyRun read,wrong,Bool.false_eq_true,↓reduceIte] at head
    contradiction

theorem Issue.rejects (why : Issue c s (valueBudget c n s) a k) :
    visit (d+1) c n (.value (.mk a.kind s)) ≠ .ok () := by
  intro ok
  obtain ⟨clean,room⟩ := valueSite ok
  rw [valueRun (s := s) (a := a) clean room] at ok
  exact why.excludes ok

theorem Entry.checked (edge : Entry c n a child) (ok : a.run d c s n = .ok ()) :
    child.run d = .ok () := by
  rw [splitRunLiteral] at ok
  obtain ⟨_,_,body⟩ := splitRun ok
  cases edge with
  | @item _ _ shape _ mem =>
    rw [rows,checkList] at body
    obtain ⟨_,loop,_⟩ := splitRun body
    exact eachScan (f := fun row : Expr × Nat =>
      (element c (n-1-row.2) shape row.1).run d) loop _ mem
  | key mem | value mem =>
    rw [rows,mapRun] at body
    obtain ⟨_,loop,_⟩ := splitRun body
    have both := eachScan (f := checkPair d c n) loop _ mem
    rw [checkPair] at both
    obtain ⟨_,key,val⟩ := splitRun both
    first | exact key | exact val

theorem Entry.passes (edge : Entry c (valueBudget c n s) a child)
    (ok : visit (d+1) c n (.value (.mk a.kind s)) = .ok ()) : child.run d = .ok () := by
  obtain ⟨clean,room⟩ := valueSite ok
  rw [valueRun (s := s) (a := a) clean room] at ok
  exact edge.checked ok

theorem Entry.state (edge : Entry c n a child) : child.state = c.st := by
  cases edge with
  | @item _ _ shape _ _ => cases shape <;> rfl
  | _ => rfl

end CollectionLiteral

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyLayout
