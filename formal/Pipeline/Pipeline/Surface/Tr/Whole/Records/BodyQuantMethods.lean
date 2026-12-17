import Pipeline.Surface.Tr.Whole.Records.BodyLimits

/-! F0019, #440. Recover the method branch from the actual resolution
site and the paid receiver visit. Only maps have an intrinsic probe. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyQuant
open _root_.Surface BodyLimits

variable {c : Cx} {sp : Span} {r : Expr} {m : Ident} {args : List Arg} {d n : Nat}

/-- The resolution is read at the name, even when the enclosing call
has a different span. An inherited resolution cannot be an intrinsic. -/
private theorem dispatchRead {pos : Span} {res : Option Check.Res} {implicit : Bool}
    (ok : (do
      let x ← resolution c pos
      if x.isSome then
        if implicit then stop c pos .siteConflict "intrinsic or field inherited a resolution"
      return x) = .ok res) :
    resolved c pos = res ∧ (implicit = true → res = none) := by
  obtain ⟨x,read,next⟩ := splitRun ok
  unfold resolution at read
  change (do
      if Failure.resolutionClash c pos then stop c pos .siteConflict "conflicting name resolutions"
      return resolved c pos) = .ok x at read
  split at read <;> try contradiction
  change Except.ok (ε := Problem) (resolved c pos) = .ok x at read
  cases read
  generalize resolved c pos = choice at next ⊢
  cases choice <;> cases implicit <;> cases next <;> simp

private theorem notCast (s : String) (h : s = "contains" ∨ s = "contains_key") :
    (s.startsWith "to_" && (Check.bvType? (s.drop 3).toString).isSome) = false := by
  have skip : s.startsWith "to_" = false := by
    rw [String.startsWith_string_eq_false_iff]
    rcases h with rfl | rfl <;> decide
  rw [skip]; rfl

private theorem notModifier : (Check.bvModifier "contains_key").isSome = false := by
  have wrap : "contains_key".startsWith "wrapping_" = false := by
    rw [String.startsWith_string_eq_false_iff]; decide
  have sat : "contains_key".startsWith "saturating_" = false := by
    rw [String.startsWith_string_eq_false_iff]; decide
  simp [Check.bvModifier,wrap,sat]

private theorem intrinsicProbe
    (name : m.text = "contains" ∨ m.text = "contains_key")
    (hit : Failure.inherited c (.mk (.method r m args) sp) = true) :
    m.text = "contains_key" ∧ (∃ a b, typed c r.sp = some (.map a b)) ∧
      ∃ label key, args = [.mk label key] := by
  unfold Failure.inherited at hit
  dsimp only [Expr.k] at hit
  cases rec : typed c r.sp with
  | none => rw [rec] at hit; contradiction
  | some t =>
    rw [rec] at hit
    have kind : m.text = "contains_key" ∧ (∃ a b, t = .map a b) ∧ args.length = 1 := by
      generalize args.length = arity at hit ⊢
      rcases name with eq | eq <;> rw [eq] at hit ⊢
      all_goals rcases arity with _ | (_ | k) <;> cases t
      all_goals try change false = true at hit; contradiction
      case inr.succ.zero.map => exact ⟨rfl,⟨_,_,rfl⟩,rfl⟩
      case inr.succ.zero.bv => exact False.elim (Bool.false_ne_true (notModifier.symm.trans hit))
      all_goals
        have no := notCast m.text (by first | exact .inl eq | exact .inr eq)
        rw [eq] at no
        exact False.elim (Bool.false_ne_true (no.symm.trans hit))
    obtain ⟨eq,⟨a,b,rfl⟩,length⟩ := kind
    obtain ⟨⟨label,key⟩,rfl⟩ := List.length_eq_one_iff.mp length
    exact ⟨eq,⟨a,b,rfl⟩,label,key,rfl⟩

private theorem receiverPaid (ok : Scanned d c (n-1) (.value r)) : 1 < n := by
  cases d with
  | zero => contradiction
  | succ d =>
    unfold Scanned at ok
    obtain ⟨_,_,more⟩ := splitRun ok
    obtain ⟨_,positive,_⟩ := splitRun more
    have nonzero : n-1 ≠ 0 := by
      intro eq
      rw [eq,Nat.zero_sub] at positive
      contradiction
    omega

/-- The call induction receives the actual recorded declaration.
The builtin branch has no declaration and visits exactly one key. -/
def ProbeDispatch (d : Nat) (c : Cx) (k : Nat) (r : Expr) (m : Ident) (args : List Arg) : Prop :=
  (∃ decl, resolved c m.span = some (.fn decl)) ∨
    (resolved c m.span = none ∧ m.text = "contains_key" ∧
      (∃ a b, typed c r.sp = some (.map a b)) ∧
      ∃ label key, args = [.mk label key] ∧ AtTypeScan d c k key)

theorem containsScan
    (name : m.text = "contains" ∨ m.text = "contains_key")
    (plain : c.wantAtRec c.unit sp = none)
    (scan : Scanned (d+1) c (n+1) (.value (.mk (.method r m args) sp))) :
    1 < n ∧ Scanned d c (n-1) (.value r) ∧ ProbeDispatch d c (n-1) r m args := by
  have skip : (m.text == "len") = false := by
    rcases name with eq | eq <;> rw [eq] <;> decide
  unfold Scanned at scan
  obtain ⟨_,_,more⟩ := splitRun scan
  obtain ⟨_,_,more⟩ := splitRun more
  obtain ⟨res,dispatch,more⟩ := splitRun more
  obtain ⟨read,builtin⟩ := dispatchRead (c := c) (pos := m.span)
    (implicit := Failure.inherited c (.mk (.method r m args) sp)) dispatch
  have paidOff : n+1 - (if (c.wantAtRec c.unit sp).isSome then 1 else 0) - 1 = n := by
    rw [plain]; rfl
  erw [paidOff] at more
  simp only [skip,Bool.false_eq_true,↓reduceIte] at more
  split at more <;> split at more
  all_goals
    obtain ⟨_,visit,tail⟩ := splitRun more
    have recv : Scanned d c (n-1) (.value r) := visit
    refine ⟨receiverPaid recv,recv,?_⟩
    first
    | exact .inl ⟨_,read⟩
    | split at tail
      · rename_i test
        have hit : Failure.inherited c (.mk (.method r m args) sp) = true := by
          exact test
        obtain ⟨eq,ty,label,key,rfl⟩ := intrinsicProbe name hit
        refine .inr ⟨read.trans (builtin hit),eq,ty,label,key,rfl,?_⟩
        obtain ⟨_,loop,_⟩ := splitRun tail
        rw [List.forIn_cons] at loop
        obtain ⟨_,one,_⟩ := splitRun loop
        obtain ⟨_,arg,_⟩ := splitRun one
        exact arg
      · contradiction

/-- The two domains of a plain maps call are values at the same budget.
An inherited resolution at the path would have stopped the scanner. -/
theorem mapsScan {id path call : Span}
    (plain : c.wantAtRec c.unit sp = none)
    (scan : Scanned (d+1) c (n+1) (.value (.mk (.call
      (.mk (.path ⟨[⟨"maps",id⟩],path⟩) call) args) sp))) :
    1 < n ∧ resolved c path = none ∧ ∃ a l b r, args = [.mk a l,.mk b r] ∧
      Scanned d c (n-1) (.value l) ∧ Scanned d c (n-1) (.value r) := by
  unfold Scanned at scan
  obtain ⟨_,_,more⟩ := splitRun scan
  obtain ⟨_,_,more⟩ := splitRun more
  obtain ⟨p,callee,more⟩ := splitRun more
  change Except.ok (ε := Problem) (Path.mk [⟨"maps",id⟩] path) = .ok p at callee
  cases callee
  obtain ⟨res,dispatch,more⟩ := splitRun more
  obtain ⟨read,builtin⟩ := dispatchRead (c := c) (pos := path) (implicit := true) dispatch
  obtain rfl := builtin rfl
  have paidOff : n+1 - (if (c.wantAtRec c.unit sp).isSome then 1 else 0) - 1 = n := by
    rw [plain]; rfl
  erw [paidOff] at more
  rcases args with _ | ⟨⟨a,l⟩, _ | ⟨⟨b,r⟩, _ | ⟨_,_⟩⟩⟩ <;> try contradiction
  obtain ⟨_,left,right⟩ := splitRun more
  exact ⟨receiverPaid (c := c) (d := d) (n := n) (r := l) left,read,a,l,b,r,rfl,left,right⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyQuant
