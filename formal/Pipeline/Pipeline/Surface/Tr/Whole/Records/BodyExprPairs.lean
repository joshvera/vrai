import Pipeline.Surface.Tr.Whole.Records.BodyExprCollection

/-! F0019, #440. Scalar operators and comparisons use pairAt without a chain
or an expected collection type. -/
namespace Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr
open _root_.Surface
open _root_.Surface.Check (St V)
open BodyHistory (bindRun)

variable {s a z : St} {l r x : SExpr} {d : Nat} {v y : V} {sp : Span}

/-- Context inference inspects bindings and constructors before choosing
which operand to check first. It does not change the checker state. -/
private def Reads {α} (m : Check.M α) : Prop :=
  ∀ {b v u}, m.run b = .ok (v,u) → u = b

private theorem readsPure {α} (v : α) : Reads (pure v) := by
  intro b y u h
  cases h
  rfl

private theorem readsBind {α β} {m : Check.M α} {f : α → Check.M β}
    (p : Reads m) (q : ∀ x, Reads (f x)) : Reads (m >>= f) := by
  intro b y u h
  obtain ⟨x,a,h,k⟩ := bindRun h
  exact (q x k).trans (p h)

private theorem readsAll {f : SExpr → Check.M Bool} (p : ∀ x, Reads (f x))
    (xs : List SExpr) : Reads (xs.allM f) := by
  induction xs with
  | nil => exact readsPure _
  | cons x xs ih =>
    rw [List.allM_cons]
    apply readsBind (p x)
    intro test
    split <;> first | assumption | exact readsPure _

private theorem readsCtor (p : _root_.Surface.Path) : Reads (Check.usedCtorPath p) := by
  unfold Check.usedCtorPath
  split
  · intro b v u h
    unfold Check.usedCtor Check.lookup at h
    simp only [StateT.run_bind, StateT.run_get,pure_bind] at h
    cases h; rfl
  · exact readsPure _

private theorem readsContext (n : Nat) (x : SExpr) : Reads (Check.needsContextAt n x) := by
  induction n generalizing x with
  | zero => intro b v u h; rw [Check.needsContextAt] at h; contradiction
  | succ d ih =>
    rw [Check.needsContextAt.eq_def]
    dsimp only
    repeat' first | exact readsPure _
                  | exact readsCtor _
                  | exact ih _
                  | exact readsAll ih _
                  | apply readsBind (ih _); intro flag
                  | apply readsBind (readsCtor _); intro flag
                  | split

theorem contextProbe {flag} (run : (Check.needsContext x).run s = .ok (flag,z)) :
    z = s := readsContext _ _ run

/-- The sibling probe can select a later element. Its tests only inspect
the checker state, so the first expression starts in the original state. -/
def seedIndex (xs : List SExpr) (indices : List Nat) : Check.M (Option Nat) :=
  indices.findM? fun i => do return !(← Check.needsContext xs[i]!)

theorem contextIndexRun (item : Nat → SExpr) {indices : List Nat} {choice}
    (run : (indices.findM? fun i => do return !(← Check.needsContext (item i))).run s = .ok (choice,z)) :
    z = s ∧ ∀ i, choice = some i → i ∈ indices := by
  induction indices with
  | nil =>
    cases run
    exact ⟨rfl,by simp⟩
  | cons i rest ih =>
    rw [List.findM?] at run
    obtain ⟨flag,u,probe,tail⟩ := bindRun run
    obtain ⟨test,_,checked,ret⟩ := bindRun probe
    cases readsContext _ _ checked
    cases ret
    cases test
    · cases tail
      exact ⟨rfl,by intro j hit; cases hit; exact List.mem_cons_self⟩
    · obtain ⟨eq,mem⟩ := ih tail
      exact ⟨eq,fun j hit => List.mem_cons_of_mem _ (mem j hit)⟩

theorem seedIndexRun {xs : List SExpr} {indices : List Nat} {choice}
    (run : (seedIndex xs indices).run s = .ok (choice,z)) :
    z = s ∧ ∀ i, choice = some i → i ∈ indices := by
  exact contextIndexRun (fun i => xs[i]!) run

/-- Expose the unchanged state for consumers of the ordered pair trace. -/
theorem contextState {test} (probe : (Check.needsContext x).run s = .ok (test,z)) : z = s :=
  readsContext _ _ probe

/-- The only nontrivial scalar layout identification is that Nat and
ranges erase to Int. Retain signedness, width and static decimal types. -/
def scalar : Check.Ty → Option Check.Ty
  | .int | .nat | .range .. => some .int
  | .bv s w => some (.bv s w)
  | .rational => some .rational
  | .float w => some (.float w)
  | _ => none

private theorem scalarSibling (t : Check.Ty) : scalar (Check.siblingTy t) = scalar t := by
  cases t <;> simp only [Check.siblingTy,scalar]

private theorem scalarErase (t : Check.Ty) : scalar (Check.erase t) = scalar t := by
  cases t <;> simp only [Check.erase,scalar]

private theorem scalarCoerce (x : V) (t : Check.Ty) (same : scalar x.ty = scalar t) :
    scalar (Check.coerce x t).ty = scalar t := by
  unfold Check.coerce
  split
  · exact same
  split
  · rename_i narrows
    have ht : t = .nat := by
      unfold Check.narrowsToNat at narrows
      exact eq_of_beq (Bool.and_eq_true _ _ |>.mp narrows).2
    subst t
    split <;> repeat' first | rfl | split
  · rename_i no noNat
    unfold Check.coerceTy
    rw [ite_eq_right no,ite_eq_right noNat]
    split <;> first | exact same | rfl

private theorem scalarCompatible {x w : Check.Ty} (ok : Check.compatible x w = true) :
    scalar x = scalar w := by
  rw [Check.compatible.eq_def] at ok
  split at ok
  · rename_i eq; rw [eq_of_beq eq]
  dsimp only at ok
  split at ok
  · rename_i both
    obtain ⟨i,j⟩ := Bool.and_eq_true _ _ |>.mp both
    have int : ∀ a, Check.isInt a = true → scalar a = some .int := by
      intro a h; cases a <;> first | rfl | contradiction
    exact (int x i).trans (int w j).symm
  split at ok <;> first | rfl | contradiction

private theorem compatibleRun {x w} (ok : (Check.expectTy x w sp).run s = .ok ((),z)) :
    Check.compatible x w = true ∧ z = s := by
  unfold Check.expectTy at ok
  split at ok
  · cases ok; exact ⟨by assumption,rfl⟩
  · obtain ⟨_,_,_,rest⟩ := bindRun ok
    obtain ⟨_,_,_,bad⟩ := bindRun rest
    contradiction

private theorem checkedPair {u w} (h : (Check.pairCheckedV v y sp).run s = .ok ((u,w),z)) :
    Check.compatible y.ty (Check.siblingTy v.ty) = true ∧
    scalar v.ty = scalar u.ty ∧ scalar y.ty = scalar u.ty := by
  unfold Check.pairCheckedV at h
  obtain ⟨_,_,ok,done⟩ := bindRun h
  obtain ⟨compat,_⟩ := compatibleRun ok
  have same := (scalarCompatible compat).trans (scalarSibling _)
  split at done
  · cases done
    have coerced := scalarCoerce v _ (scalarErase v.ty).symm
    rw [coerced,scalarErase]
    exact ⟨compat,rfl,same⟩
  · cases done; exact ⟨compat,rfl,same⟩

private theorem neutral {t u : Check.Ty} (kind : scalar t = some u) (y : Check.Ty) :
    (Check.siblingTy t == Check.Ty.nat) = false ∧
    Check.narrowsToNat y (Check.siblingTy t) = false ∧
    Check.needsCoerce y (Check.siblingTy t) = false := by
  cases t <;> try contradiction
  all_goals simp only [Check.siblingTy] <;> cases y <;> refine ⟨rfl,rfl,?_⟩ <;> try rfl
  all_goals rw [Check.needsCoerce.eq_def]; split <;> rfl

private theorem sameExpected {w} (compat : Check.compatible v.ty w = true)
    (plain : (w == Check.Ty.nat) = false ∧ Check.narrowsToNat v.ty w = false ∧
      Check.needsCoerce v.ty w = false) :
    (Check.expectedV x v (some w)).run s = .ok (v,s) := by
  obtain ⟨notNat,narrow,need⟩ := plain
  simp only [Check.expectedV,Check.expectTy,compat,notNat,narrow,need,Check.coerce,
    Bool.not_true,Bool.not_false,Bool.false_and,Bool.false_eq_true,↓reduceIte]
  split <;> simp only [StateT.run_bind,StateT.run_get,pure_bind]
  repeat' first | rfl | split

/-- Reuse the actual inner exit as the full visit exit only when
expectedV cannot change either the result or the recording. -/
theorem siblingExpected {t : Check.Ty}
    (inner : (Check.exprInnerAt (d-1) x (some (Check.siblingTy t))).run s = .ok (v,z))
    (positive : 0 < d)
    (ok : Check.compatible v.ty (Check.siblingTy t) = true)
    (clear : Check.needsCoerce v.ty (Check.siblingTy t) = false) :
    (Check.exprAt d x (some (Check.siblingTy t))).run s = .ok (v,z) := by
  cases d with
  | zero => contradiction
  | succ d =>
    have nat : (Check.siblingTy t == Check.Ty.nat) = false := by
      cases t <;> simp only [Check.siblingTy] <;> rfl
    rw [Check.exprAt.eq_def]
    dsimp only
    rw [show d+1-1 = d from rfl] at inner
    rw [StateT.run_bind,inner,BodyHistory.okBind]
    exact sameExpected ok ⟨nat,by simp [Check.narrowsToNat,nat],clear⟩

theorem pairRhsScalar {p q}
    (run : (Check.pairRhsAt d v x).run s = .ok ((p,q),z)) :
    scalar v.ty = scalar p.ty := by
  cases d with
  | zero => rw [Check.pairRhsAt] at run; contradiction
  | succ d =>
    rw [Check.pairRhsAt.eq_def] at run
    obtain ⟨_,_,_,join⟩ := bindRun run
    exact (checkedPair join).2.1

/-- On a scalar RHS, pairRhsAt checks the inner expression and applies
pairCheckedV. The missing expectedV wrapper is an identity here. -/
theorem scalarRhs {p q t}
    (run : (Check.pairRhsAt d v x).run s = .ok ((p,q),z))
    (numeric : scalar p.ty = some t) :
    scalar v.ty = some t ∧ ∃ y a,
      (Check.exprInnerAt (d-1) x (some (Check.siblingTy v.ty))).run s = .ok (y,a) ∧
      (Check.exprAt d x (some (Check.siblingTy v.ty))).run s = .ok (y,a) ∧
      scalar y.ty = some t := by
  cases d with
  | zero => rw [Check.pairRhsAt] at run; contradiction
  | succ d =>
    rw [Check.pairRhsAt.eq_def] at run
    obtain ⟨y,u,inner,done⟩ := bindRun run
    obtain ⟨compat,left,right⟩ := checkedPair done
    refine ⟨left.trans numeric,y,u,inner,?_,right.trans numeric⟩
    rw [Check.exprAt.eq_def]
    dsimp only
    rw [StateT.run_bind,inner,BodyHistory.okBind]
    exact sameExpected compat (neutral (left.trans numeric) y.ty)

/-- The two context probes determine the evaluation order. The literal
branch uses the checked right width when one is available. -/
def literalFirst (l r : SExpr) (needs : Bool) : Bool :=
  Check.untypedLiteral l && !Check.untypedLiteral r && !needs

def LeftFirst (s : St) (l r : SExpr) : Prop :=
  ∃ x y, (Check.needsContext l).run s = .ok (x,s) ∧
    (Check.needsContext r).run s = .ok (y,s) ∧
    literalFirst l r y ≠ true ∧ (x && !y) ≠ true

inductive RightFirst (s : St) (l r : SExpr) (y : V) : Option Check.Ty → Prop where
  | literal {test w}
      (probe : (Check.needsContext r).run s = .ok (test,s))
      (yes : literalFirst l r test = true)
      (hint : w = if Check.isBv y.ty then some y.ty else none) : RightFirst s l r y w
  | context {a b}
      (lhs : (Check.needsContext l).run s = .ok (a,s))
      (rhs : (Check.needsContext r).run s = .ok (b,s))
      (no : literalFirst l r b ≠ true) (yes : (a && !b) = true) :
      RightFirst s l r y (some y.ty)

/-- Each operand retains its own expected type, input and output.
The right-first cases infer the left context or fix a literal width. -/
inductive CheckedPair (d : Nat) (s : St) (l r : SExpr) (t : Check.Ty) : Prop where
  | left {a v y u} (order : LeftFirst s l r)
      (lhs : (Check.exprAt d l none).run s = .ok (v,a))
      (inner : (Check.exprInnerAt (d-1) r (some (Check.siblingTy v.ty))).run a = .ok (y,u))
      (rhs : (Check.exprAt d r (some (Check.siblingTy v.ty))).run a = .ok (y,u))
      (lt : scalar v.ty = some t) (rt : scalar y.ty = some t)
  | right {a v y u w} (order : RightFirst s l r y w)
      (rhs : (Check.exprAt d r none).run s = .ok (y,a))
      (lhs : (Check.exprAt d l w).run a = .ok (v,u))
      (lt : scalar v.ty = some t) (rt : scalar y.ty = some t)

private theorem rightFirst {t} (order : RightFirst s l r y (some y.ty))
    (rhs : (Check.exprAt d r none).run s = .ok (y,a))
    (lhs : (Check.exprAt d l (some y.ty)).run a = .ok (v,z)) (lt : scalar v.ty = some t) :
    CheckedPair d s l r t := by
  obtain ⟨_,raw,_,_,trace⟩ := traceExpr lhs
  have same := scalarCompatible (trace.accepts _ rfl)
  have out := trace.resultEq
  change v = Check.coerce raw y.ty at out
  exact .right order rhs lhs lt (by rwa [out,scalarCoerce raw y.ty same] at lt)

/-- Preserve the actual checking order before specializing to scalar
operations or equality. Only the left-first branch uses pairRhsAt. -/
inductive PairOrder (d : Nat) (s : St) (l r : SExpr) : V → V → St → Prop where
  | left {a z : St} {v p q : V} (order : LeftFirst s l r)
      (lhs : (Check.exprAt d l none).run s = .ok (v,a))
      (rhs : (Check.pairRhsAt d v r).run a = .ok ((p,q),z)) : PairOrder d s l r p q z
  | inferred {a z : St} {v y : V} (order : RightFirst s l r y (some y.ty))
      (rhs : (Check.exprAt d r none).run s = .ok (y,a))
      (lhs : (Check.exprAt d l (some y.ty)).run a = .ok (v,z)) : PairOrder d s l r v y z
  | literal {a u z : St} {v y p q : V} (order : RightFirst s l r y none)
      (rhs : (Check.exprAt d r none).run s = .ok (y,a))
      (lhs : (Check.exprAt d l none).run a = .ok (v,u))
      (join : (Check.pairCheckedV v y r.sp).run u = .ok ((p,q),z)) : PairOrder d s l r p q z

theorem pairOrder {p q} (run : (Check.pairAt (d+1) l r).run s = .ok ((p,q),z)) :
    PairOrder d s l r p q z := by
  rw [Check.pairAt.eq_def] at run
  dsimp only at run
  obtain ⟨test,b,first,h⟩ := bindRun run
  cases readsContext _ _ first
  split at h
  · rename_i lit
    obtain ⟨y,a,rhs,h⟩ := bindRun h
    split at h
    · rename_i has
      obtain ⟨_,_,lhs,done⟩ := bindRun h
      cases done
      exact .inferred (.literal first lit (by rw [ite_eq_left has])) rhs lhs
    · rename_i no
      obtain ⟨_,_,lhs,done⟩ := bindRun h
      exact .literal (.literal first lit (by rw [ite_eq_right no])) rhs lhs done
  · rename_i other
    obtain ⟨_,_,a,h⟩ := bindRun h
    cases readsContext _ _ a
    obtain ⟨_,_,b,h⟩ := bindRun h
    cases readsContext _ _ b
    rw [first] at b
    cases b
    split at h
    · rename_i ctx
      obtain ⟨_,_,rhs,h⟩ := bindRun h
      obtain ⟨_,_,lhs,done⟩ := bindRun h
      cases done
      exact .inferred (.context a first other ctx) rhs lhs
    · rename_i no
      obtain ⟨_,_,lhs,h⟩ := bindRun h
      exact .left ⟨_,_,a,first,other,no⟩ lhs h

theorem pairRun {p q t} (run : (Check.pairAt (d+1) l r).run s = .ok ((p,q),z))
    (numeric : scalar p.ty = some t) : CheckedPair d s l r t := by
  cases pairOrder run with
  | inferred order rhs lhs => exact rightFirst order rhs lhs numeric
  | literal order rhs lhs done =>
    obtain ⟨_,lt,rt⟩ := checkedPair done
    exact .right order rhs lhs (lt.trans numeric) (rt.trans numeric)
  | left order lhs h =>
    obtain ⟨lt,_,_,inner,rhs,rt⟩ := scalarRhs h numeric
    exact .left order lhs inner rhs lt rt

/-- The Bool index distinguishes comparisons from bitwise operators. -/
inductive ScalarOp : BinaryOp → Bool → Prop where
  | lt : ScalarOp .lt true
  | gt : ScalarOp .gt true
  | ge : ScalarOp .ge true
  | xor : ScalarOp .xor false
  | shl : ScalarOp .shl false
  | shr : ScalarOp .shr false

variable {op : BinaryOp} {cmp : Bool} {p q : V} {w : Option Check.Ty}

theorem Trace.scalarEq (h : Trace d s x w v a y z) : scalar y.ty = scalar v.ty := by
  rw [h.resultEq]
  cases w with
  | none => rfl
  | some w =>
    have same := scalarCompatible (h.accepts w rfl)
    exact (scalarCoerce v w same).trans same.symm

theorem Trace.scalarSource {src : Check.Ty} (h : Trace d s x w v a y z)
    (ok : Check.compatible src y.ty = true) : scalar src = scalar v.ty :=
  (scalarCompatible ok).trans h.scalarEq

theorem Trace.scalarExpected {t : Check.Ty} (h : Trace d s x (some t) v a y z) :
    scalar y.ty = scalar t :=
  h.scalarEq.trans (scalarCompatible (h.accepts _ rfl))

theorem scalarLayout {u t : Check.Ty} (h : scalar u = some t) (st : St) :
    Front.lay st Front.layDepth u = Front.lay st Front.layDepth t := by
  cases u <;> cases h <;> rfl

private theorem firstOk {α β ε} {x : Except ε α} {f : α → Except ε β} {b}
    (ok : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error => contradiction
  | ok => exact ⟨_,rfl,ok⟩

theorem siteLayout {c : Cx} {u : Check.Ty} (site : BodyLimits.site c sp = .ok ())
    (read : c.tyAtRec c.unit sp = some u) :
    ∃ τ, Front.lay c.st Front.layDepth u = some τ := by
  unfold BodyLimits.site at site
  obtain ⟨_,_,rest⟩ := firstOk site
  obtain ⟨_,_,rest⟩ := firstOk rest
  simp only [BodyLimits.typed,read] at rest
  split at rest
  · obtain ⟨_,bad,_⟩ := firstOk rest; contradiction
  obtain ⟨_,layout,_⟩ := firstOk rest
  unfold BodyLimits.layout at layout
  cases h : Front.lay c.st Front.layDepth u with
  | some => exact ⟨_,rfl⟩
  | none =>
    simp only [h,Option.isNone_none,↓reduceIte] at layout
    obtain ⟨_,_,bad⟩ := firstOk layout
    contradiction

def ScalarOutput (cmp : Bool) (t result : Check.Ty) : Prop :=
  if cmp then result = .bool else Check.isBv t = true ∧ result = t

set_option maxHeartbeats 1200000 in
private theorem scalarValues (kind : ScalarOp op cmp)
    (run : (Check.binaryValuesAt (d+1) op p q sp).run s = .ok (v,z)) :
    ∃ t, scalar p.ty = some t ∧ ScalarOutput cmp t v.ty := by
  rw [Check.binaryValuesAt.eq_def] at run
  by_cases bits : Check.isBv p.ty = true
  · simp only [bits,↓reduceIte] at run
    have ty : scalar p.ty = some p.ty := by
      cases eq : p.ty <;> rw [eq] at bits <;> first | rfl | contradiction
    refine ⟨_,ty,?_⟩
    cases kind <;> cases run <;> first | rfl | exact ⟨bits,rfl⟩
  cases kind <;> simp only [bits, Bool.false_eq_true, ↓reduceIte] at run
  all_goals
    repeat' first
      | solve
        | obtain ⟨_,_,fail,_⟩ := bindRun run
          obtain ⟨_,_,_,bad⟩ := bindRun fail
          contradiction
      | solve
        | cases run
          cases eq : p.ty <;> simp_all only [Check.isDecimal, Check.isInt, Bool.false_eq_true]
            <;> exact ⟨_,rfl,rfl⟩
      | split at run

inductive EqualityOp : BinaryOp → Prop where
  | eq : EqualityOp .eq
  | ne : EqualityOp .ne

/-- These comparisons use pairAt in both context orientations. -/
def ComparisonOp (op : BinaryOp) : Prop := EqualityOp op ∨ op = .le

private theorem defaultPair (kind : (∃ cmp, ScalarOp op cmp) ∨ ComparisonOp op)
    (run : (Check.exprBodyAt (d+1) (.mk (.binary op l r) sp) w).run s = .ok (v,z)) :
    ∃ i p q a, d = i+3 ∧ (Check.pairAt (i+1) l r).run s = .ok ((p,q),a) ∧
      (Check.binaryValuesAt (i+1) op p q sp).run a = .ok (v,z) := by
  rw [Check.exprBodyAt.eq_def] at run
  simp only [_root_.Surface.Expr.k] at run
  cases d with
  | zero => rw [Check.binaryAt] at run; contradiction
  | succ d =>
    have defaultRun : (Check.defaultBinaryAt d op l r w sp).run s = .ok (v,z) := by
      rw [Check.binaryAt.eq_def] at run
      rcases kind with ⟨_,kind⟩ | kind | rfl <;> first | exact run | cases kind <;> exact run
    cases d with
    | zero => rw [Check.defaultBinaryAt] at defaultRun; contradiction
    | succ d =>
      rw [Check.defaultBinaryAt.eq_def] at defaultRun
      have both : (Check.pairAt d l r >>= fun pq =>
          Check.binaryValuesAt d op pq.1 pq.2 sp).run s = .ok (v,z) := by
        rcases kind with ⟨_,kind⟩ | kind | rfl <;> first | exact defaultRun | cases kind <;> exact defaultRun
      obtain ⟨⟨p,q⟩,a,pair,next⟩ := bindRun both
      cases d with
      | zero => rw [Check.pairAt] at pair; contradiction
      | succ i => exact ⟨i,p,q,a,rfl,pair,next⟩

theorem scalarRun (kind : ScalarOp op cmp)
    (h : (Check.exprBodyAt (d+1) (.mk (.binary op l r) sp) w).run s = .ok (v,z)) :
    ∃ i t, d = i+3 ∧ ScalarOutput cmp t v.ty ∧ CheckedPair i s l r t := by
  obtain ⟨i,_,_,_,rfl,pair,next⟩ := defaultPair (.inl ⟨_,kind⟩) h
  obtain ⟨t,ty,out⟩ := scalarValues kind next
  exact ⟨i,t,rfl,out,pairRun pair ty⟩

theorem joinedLayout {u} (h : (Check.pairCheckedV v y sp).run s = .ok ((p,q),u)) :
    LayoutEq y.ty v.ty := by
  obtain ⟨ok,_⟩ := checkedPair h
  exact fun _ _ => (compatibleLayout ok).trans siblingLayout

theorem joinedState {u} (h : (Check.pairCheckedV v y sp).run s = .ok ((p,q),u)) : u = s := by
  unfold Check.pairCheckedV at h
  obtain ⟨_,_,ok,done⟩ := bindRun h
  obtain ⟨_,rfl⟩ := compatibleRun ok
  split at done <;> cases done <;> rfl

/-- A Boolean first operand determines the sibling context exactly.
Checking the right operand against Bool adds no conversion or write. -/
theorem booleanRhs (run : (Check.pairRhsAt d v x).run s = .ok ((p,q),z))
    (ty : v.ty = .bool) :
    ∃ u, (Check.exprAt d x (some .bool)).run s = .ok (u,z) := by
  cases d with
  | zero => rw [Check.pairRhsAt] at run; contradiction
  | succ d =>
    rw [Check.pairRhsAt.eq_def] at run
    obtain ⟨y,a,inner,join⟩ := bindRun run
    cases joinedState join
    have ok := (checkedPair join).1
    simp only [ty,Check.siblingTy] at inner ok
    have right : y.ty = .bool := by
      cases h : y.ty <;> rw [h] at ok <;> first | rfl | contradiction
    refine ⟨y,?_⟩
    rw [Check.exprAt.eq_def]
    dsimp only
    rw [StateT.run_bind,inner,BodyHistory.okBind]
    exact sameExpected ok (by rw [right]; exact ⟨rfl,rfl,rfl⟩)

/-- The result pair may use an erased common type. It still has
the layout of the first value supplied to pairCheckedV. -/
theorem joinedLeftLayout {u} (h : (Check.pairCheckedV v y sp).run s = .ok ((p,q),u)) :
    LayoutEq p.ty v.ty := by
  unfold Check.pairCheckedV at h
  obtain ⟨_,_,_,done⟩ := bindRun h
  split at done
  · cases done
    intro st n
    exact (coerceLayout (v := v) (t := Check.erase v.ty) eraseLayout.symm).trans eraseLayout
  · cases done; exact fun _ _ => rfl

private theorem lessValues
    (run : (Check.binaryValuesAt (d+1) .le p q sp).run s = .ok (v,z)) :
    v.ty = .bool ∧ ((∃ t, scalar p.ty = some t) ∨ ∃ t, p.ty = .set t) := by
  rw [Check.binaryValuesAt.eq_def] at run
  cases ty : p.ty <;> rw [ty] at run
  all_goals first
    | solve
      | cases run
        exact ⟨rfl,.inl ⟨_,rfl⟩⟩
      | cases run
        exact ⟨rfl,.inr ⟨_,rfl⟩⟩
    | simp only [Check.isBv,Check.isDecimal,Check.isInt,Bool.false_eq_true,
        Bool.or_self,↓reduceIte] at run
      obtain ⟨_,_,fail,_⟩ := bindRun run
      obtain ⟨_,_,_,bad⟩ := bindRun fail
      contradiction

theorem subsetDomain
    (run : (Check.binaryValuesAt (d+1) .le p q sp).run s = .ok (v,z))
    (other : scalar p.ty = none) : ∃ t, p.ty = .set t :=
  (lessValues run).2.resolve_left fun ⟨_,numeric⟩ => by rw [other] at numeric; contradiction

theorem lessRun
    (run : (Check.exprBodyAt (d+1) (.mk (.binary .le l r) sp) w).run s = .ok (v,z)) :
    v.ty = .bool ∧ ∃ i p q a, d = i+3 ∧ PairOrder i s l r p q a ∧
      ((∃ t, scalar p.ty = some t) ∨ ∃ t, p.ty = .set t) := by
  obtain ⟨i,p,q,a,rfl,pair,next⟩ := defaultPair (.inr (.inr rfl)) run
  obtain ⟨out,shape⟩ := lessValues next
  exact ⟨out,i,p,q,a,rfl,pairOrder pair,shape⟩

private theorem equalityValues (kind : EqualityOp op)
    (run : (Check.binaryValuesAt (d+1) op p q sp).run s = .ok (v,z)) : v.ty = .bool := by
  rw [Check.binaryValuesAt.eq_def] at run
  cases kind <;> simp only [Check.bvBinary] at run
  all_goals
    repeat' first | solve | cases run; rfl
                  | split at run

theorem equalityRun (kind : EqualityOp op)
    (run : (Check.exprBodyAt (d+1) (.mk (.binary op l r) sp) w).run s = .ok (v,z)) :
    v.ty = .bool ∧ ∃ i p q a, d = i+3 ∧ PairOrder i s l r p q a := by
  obtain ⟨i,p,q,a,rfl,pair,next⟩ := defaultPair (.inr (.inl kind)) run
  exact ⟨equalityValues kind next,i,p,q,a,rfl,pairOrder pair⟩

/-- Ordering and equality all check a pair. A Boolean result alone
does not distinguish scalar operands from sets or other values. -/
def NumericComparison (op : BinaryOp) : Prop := ScalarOp op true ∨ ComparisonOp op

theorem NumericComparison.body (kind : NumericComparison op)
    (run : (Check.exprBodyAt (d+1) (.mk (.binary op l r) sp) w).run s = .ok (v,z)) :
    v.ty = .bool ∧ ∃ i p q a, (Check.pairAt (i+1) l r).run s = .ok ((p,q),a) ∧
      (Check.binaryValuesAt (i+1) op p q sp).run a = .ok (v,z) := by
  obtain ⟨_,_,_,_,_,pair,post⟩ := defaultPair (kind.imp_left fun cmp => ⟨_,cmp⟩) run
  refine ⟨?_,_,_,_,_,pair,post⟩
  rcases kind with cmp | equal | rfl
  · obtain ⟨_,_,out⟩ := scalarValues cmp post
    exact out
  · exact equalityValues equal post
  · exact (lessValues post).1

/-- A scalar left operand stays scalar even when pairCheckedV
erases its type. The left operand has an exprAt run in every order. -/
theorem PairOrder.scalarLeft (order : PairOrder d s l r p q z)
    (numeric : ∀ {b w x a}, (Check.exprAt d l w).run b = .ok (x,a) →
      ∃ t, scalar x.ty = some t) : ∃ t, scalar p.ty = some t := by
  cases order with
  | inferred _ _ lhs => exact numeric lhs
  | literal _ _ lhs join =>
    rw [← (checkedPair join).2.1]
    exact numeric lhs
  | left _ lhs rest =>
    rw [← pairRhsScalar rest]
    exact numeric lhs

/-- Only the branch selected by the context probes can supply a path.
The Boolean marks the left operand in source order. The second
position in checker order fixes the state after the first operand. -/
inductive PairPosition (d : Nat) (s : St) (l r : SExpr) :
    Bool → St → SExpr → Option Check.Ty → Prop where
  | lhs (order : LeftFirst s l r) : PairPosition d s l r true s l none
  | sibling {v : V} {a : St} (order : LeftFirst s l r)
      (run : (Check.exprAt d l none).run s = .ok (v,a)) :
      PairPosition d s l r false a r (some (Check.siblingTy v.ty))
  | rhs {y : V} {w : Option Check.Ty} {a : St} (order : RightFirst s l r y w)
      (run : (Check.exprAt d r none).run s = .ok (y,a)) :
      PairPosition d s l r false s r none
  | inferred {y : V} {w : Option Check.Ty} {a : St} (order : RightFirst s l r y w)
      (run : (Check.exprAt d r none).run s = .ok (y,a)) :
      PairPosition d s l r true a l w

/-- Membership checks either the element or the container first.
For an untyped list of literals, only the bit-vector probe stops
after exprInnerAt. The two depth indices account for this extra level. -/
inductive MemberOrder (i : Nat) (s : St) (l r : SExpr) :
    Nat → St → Option Check.Ty → St → Option Check.Ty → Prop where
  | bits {v y : V} {a z : St} (literal : Check.literalSet r = true)
      (lhs : (Check.exprInnerAt i l (some .int)).run s = .ok (v,a))
      (width : Check.isBv v.ty = true)
      (rhs : (Check.exprAt i r (some (.set v.ty))).run a = .ok (y,z)) :
      MemberOrder i s l r (i+1) s (some .int) a (some (.set v.ty))
  | ints {v y : V} {a z : St} (literal : Check.literalSet r = true)
      (lhs : (Check.exprAt (i+1) l (some .int)).run s = .ok (v,a))
      (rhs : (Check.exprAt i r (some (.set .int))).run a = .ok (y,z)) :
      MemberOrder i s l r (i+1) s (some .int) a (some (.set .int))
  | context {v y : V} {a z : St} (other : Check.literalSet r ≠ true)
      (probe : (Check.needsContext r).run s = .ok (true,s))
      (lhs : (Check.exprAt i l none).run s = .ok (v,a))
      (rhs : (Check.exprAt i r (some (.set v.ty))).run a = .ok (y,z)) :
      MemberOrder i s l r i s none a (some (.set v.ty))
  | container {v y : V} {a z : St} {t : Check.Ty} (other : Check.literalSet r ≠ true)
      (probe : (Check.needsContext r).run s = .ok (false,s))
      (rhs : (Check.exprAt i r none).run s = .ok (y,a)) (ty : y.ty = .set t)
      (lhs : (Check.exprAt i l (some (Check.probeTy t))).run a = .ok (v,z)) :
      MemberOrder i s l r i a (some (Check.probeTy t)) s none

theorem memberRun {w : Option Check.Ty}
    (run : (Check.exprBodyAt (d+1) (.mk (.binary .in_ l r) sp) w).run s = .ok (v,z)) :
    v.ty = .bool ∧ ∃ i j a t b u, d = i+1 ∧ MemberOrder i s l r j a t b u := by
  rw [Check.exprBodyAt.eq_def] at run
  simp only [_root_.Surface.Expr.k] at run
  cases d with
  | zero => rw [Check.binaryAt] at run; contradiction
  | succ i =>
    rw [Check.binaryAt.eq_def] at run
    dsimp only at run
    split at run
    · rename_i literal
      obtain ⟨p,b,inner,rest⟩ := bindRun run
      split at rest
      · rename_i width
        simp only [pure_bind] at rest
        obtain ⟨_,_,right,done⟩ := bindRun rest
        cases done
        exact ⟨rfl,i,_,_,_,_,_,rfl,.bits literal inner width right⟩
      · simp only [pure_bind] at rest
        obtain ⟨val,_,meet,rest⟩ := bindRun rest
        obtain ⟨_,_,right,done⟩ := bindRun rest
        cases done
        refine ⟨rfl,i,_,_,_,_,_,rfl,.ints (v := val) literal ?_ right⟩
        rw [Check.exprAt.eq_def]
        dsimp only
        change (Check.exprInnerAt i l (some .int)).run s = _ at inner
        rw [StateT.run_bind,inner,BodyHistory.okBind]
        exact meet
    · rename_i other
      obtain ⟨ctx,_,probe,rest⟩ := bindRun run
      cases readsContext _ _ probe
      cases ctx
      · simp only [Bool.false_eq_true,↓reduceIte] at rest
        obtain ⟨y,a,right,rest⟩ := bindRun rest
        split at rest
        · obtain ⟨_,_,lhs,done⟩ := bindRun rest
          cases done
          exact ⟨rfl,i,_,_,_,_,_,rfl,.container other probe right (by assumption) lhs⟩
        · obtain ⟨_,_,_,bad⟩ := bindRun rest
          contradiction
      · simp only [↓reduceIte] at rest
        obtain ⟨_,_,lhs,rest⟩ := bindRun rest
        obtain ⟨_,_,rhs,done⟩ := bindRun rest
        cases done
        exact ⟨rfl,i,_,_,_,_,_,rfl,.context other probe lhs rhs⟩

end Pipeline.Surface.Tr.Fragment.Whole.Records.BodyExpr

