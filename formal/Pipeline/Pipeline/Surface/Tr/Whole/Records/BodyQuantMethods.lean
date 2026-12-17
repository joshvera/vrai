import Pipeline.Surface.Tr.Whole.Records.BodyLimits
import Pipeline.Surface.Tr.Whole.Records.BodyHistory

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

open _root_.Surface.Check (St V)
open BodyHistory (bindRun)

variable {id path call pos : Span} {before after : St} {want : Option Check.Ty} {raw : V}
  {l key : Expr} {a b label : Option Ident}

/-- The key and value domains are checked in source order. In
particular the second domain runs in the state returned by the first. -/
theorem mapsRun
    (run : (Check.callExprAt (d+1) (.mk (.path ⟨[⟨"maps",id⟩],path⟩) call)
      [.mk a l,.mk b r] want sp).run before = .ok (raw,after)) :
    a = none ∧ b = none ∧ ∃ u mid v x y,
      (Check.exprAt d l none).run before = .ok (u,mid) ∧
      (Check.exprAt d r none).run mid = .ok (v,after) ∧
      u.ty = .set x ∧ v.ty = .set y ∧ raw.ty = .set (.map x y) := by
  rw [Check.callExprAt.eq_def] at run
  simp only [Expr.k] at run
  obtain ⟨_,_,unit,rest⟩ := bindRun run
  cases unit
  obtain ⟨_,q,scalar,rest⟩ := bindRun rest
  have same : q = before := by
    unfold Check.scalarType? at scalar
    obtain ⟨_,_,state,scalar⟩ := bindRun scalar
    cases state
    obtain ⟨_,_,name,scalar⟩ := bindRun scalar
    cases name
    split at scalar <;> cases scalar <;> rfl
  subst q
  obtain ⟨_,s,first,rest⟩ := bindRun rest
  change (Check.positional [.mk a l,.mk b r]).run before = .ok ((),s) at first
  have ok : a = none ∧ b = none ∧ s = before := by
    cases a <;> cases b <;> cases first <;> exact ⟨rfl,rfl,rfl⟩
  obtain ⟨rfl,rfl,same⟩ := ok
  subst s
  obtain ⟨u,mid,left,rest⟩ := bindRun rest
  obtain ⟨v,last,right,done⟩ := bindRun rest
  change (Check.exprAt d l none).run before = .ok (u,mid) at left
  change (Check.exprAt d r none).run mid = .ok (v,last) at right
  cases kl : u.ty <;> rw [kl] at done <;> try contradiction
  cases vl : v.ty <;> rw [vl] at done <;> try contradiction
  · rename_i x y
    cases done
    exact ⟨rfl,rfl,u,mid,v,x,y,left,right,kl,vl,rfl⟩

theorem methodReceiver
    (run : (Check.methodExprAt (d+1) r m args sp).run before = .ok (raw,after)) :
    ∃ v s, (Check.exprAt d r none).run before = .ok (v,s) := by
  rw [Check.methodExprAt.eq_def] at run
  obtain ⟨v,s,recv,_⟩ := bindRun run
  exact ⟨v,s,recv⟩

/-- A checked map receiver rules out the nominal and pure fallback
paths. The builtin calls the argument checker with the key's probe type. -/
theorem mapProbeRun {v : V} {mid : St} {x y : Check.Ty}
    (run : (Check.methodExprAt (d+1) r ⟨"contains_key",pos⟩ [.mk label key] sp).run
      before = .ok (raw,after))
    (recv : (Check.exprAt d r none).run before = .ok (v,mid))
    (shape : v.ty = .map x y) :
    label = none ∧ raw.ty = .bool ∧ ∃ i u, d = i+1 ∧
      (Check.exprAt i key (some (Check.probeTy x))).run mid = .ok (u,after) := by
  cases d with
  | zero => contradiction
  | succ i =>
    rw [Check.methodExprAt.eq_def] at run
    obtain ⟨v',s,first,rest⟩ := bindRun run
    rw [recv] at first
    cases first
    rw [shape] at rest
    obtain ⟨dn,q,read,tail⟩ := bindRun rest
    change Except.ok (ε := Check.Diag) (none,mid) = .ok (dn,q) at read
    cases read
    obtain ⟨_,_,state,tail⟩ := bindRun tail
    cases state
    have actual : (do
      let _ ← Check.callArgsAt (i+1) [.mk label key] [Check.probeTy x] "contains_key" sp
      return { ty := .bool } : Check.M V).run mid = .ok (raw,after) := by
      cases mode : mid.staticOnly <;> simp only [mode,Bool.false_eq_true,↓reduceIte] at tail <;>
        exact tail
    obtain ⟨_,_,args,done⟩ := bindRun actual
    cases done
    rw [Check.callArgsAt.eq_def] at args
    obtain ⟨_,s,positional,rest⟩ := bindRun args
    cases label <;> cases positional
    obtain ⟨u,y,keyRun,last⟩ := bindRun rest
    cases last
    exact ⟨rfl,rfl,i,u,rfl,keyRun⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyQuant
